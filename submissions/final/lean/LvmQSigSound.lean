import PackedBundle0047
import LvmBits
import RecursionFast.Contract.Signature
import Mathlib.Tactic.IntervalCases
import LvmQSigPre
import PackedBundle0121Part1
import PackedBundle0010

section BroadLvmQSigDefs
-- ===== merged from `LvmWotsSel` (GOLF module merge: `LvmWotsSel.lean` is now a stub importing `LvmQSigDefs`) =====
section
-- adapted from rf-k/submissions/flock-recursive/lean/FRWots.lean@8bff272b (the digest-level
-- selections `wots_chain_sound`, `sigRoot_bits`, `wots_sound`, verbatim; namespace renamed);
-- the digit-from-bits and checksum lemmas are new (WP-12).

/-!
# WOTS at the digest level: chains, path, digits, checksum

* From FR (`FRWots`, hash-agnostic, verbatim): **`wots_chain_sound`** (three steps whose inputs
  are selected by `[d < s − 1]` give the contract's chain from the signed value at position `d`),
  **`sigRoot_bits`** (the path walk with the index's bits is `sigRoot`), **`wots_sound`** (chain
  ends, the leaf of those ends and a walk reaching `vk` give `SigOk vk m σ`).
* New: **`msgDigit_bits`**: digit `i < 128` of a digest is bit `2i` plus twice bit `2i + 1` of the
  digest read as 256 little-endian bits; **`checksum_bits`**: if `x^{Σ (3 − dᵢ)}` equals
  `x^{Σ_k 2^k c_k}` for ten Boolean `c_k` (and powers of `x` are injective below `2^10`), the five
  checksum digits of `wotsDigits` are the bit pairs `c_{2t} + 2 c_{2t+1}`.
-/

set_option autoImplicit false

namespace Lvm.Wots
open RecursionFast

/-- **One chain** (§4.2): steps `s = 1, 2, 3` from position `s − 1`; step `s`'s input is the
previous step's output when `d < s − 1`, else the signed value `ots`; the end is step 3's output
when `d < 3`, else `ots`. The end is the contract's chain from `ots` at position `d` to `3`. -/
theorem wots_chain_sound {j i d : ℕ} (hd : d ≤ 3) {ots e : Digest} {a out : ℕ → Digest}
    (hstep : ∀ s, 1 ≤ s → s ≤ 3 → out s = wotsStep j i (s - 1) (a s))
    (hsel : ∀ s, 1 ≤ s → s ≤ 3 → a s = if d + 1 < s then out (s - 1) else ots)
    (hend : e = if d < 3 then out 3 else ots) :
    e = wotsChain j i d (3 - d) ots := by
  have o1 : out 1 = wotsStep j i 0 (a 1) := hstep 1 (Nat.le_refl 1) (by decide)
  have o2 : out 2 = wotsStep j i 1 (a 2) := hstep 2 (by decide) (by decide)
  have o3 : out 3 = wotsStep j i 2 (a 3) := hstep 3 (by decide) (Nat.le_refl 3)
  have a1 : a 1 = if d + 1 < 1 then out 0 else ots := hsel 1 (Nat.le_refl 1) (by decide)
  have a2 : a 2 = if d + 1 < 2 then out 1 else ots := hsel 2 (by decide) (by decide)
  have a3 : a 3 = if d + 1 < 3 then out 2 else ots := hsel 3 (by decide) (Nat.le_refl 3)
  subst hend
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
  · rw [if_pos (by decide), o3, a3, if_pos (by decide), o2, a2, if_pos (by decide), o1, a1, if_neg (by decide)]; rfl
  · rw [if_pos (by decide), o3, a3, if_pos (by decide), o2, a2, if_neg (by decide)]; rfl
  · rw [if_pos (by decide), o3, a3, if_neg (by decide)]; rfl
  · rw [if_neg (by decide)]; rfl

/-- **The path walk** (§4.2): `cur (t + 1) = sigNode l r` with `(l, r)` ordered by bit `t` of the
index is the contract's `sigRoot`. -/
theorem sigRoot_bits (cur : ℕ → Digest) : ∀ (path : List Digest) (j t0 : ℕ),
    (∀ t (ht : t < path.length), cur (t0 + t + 1) =
      if j / 2 ^ t % 2 = 0 then sigNode (cur (t0 + t)) path[t] else sigNode path[t] (cur (t0 + t))) →
    sigRoot j (cur t0) path = cur (t0 + path.length)
  | [], _, _, _ => rfl
  | s :: p, j, t0, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero, List.getElem_cons_zero] at h0
    rw [sigRoot, ← h0, sigRoot_bits cur p (j / 2) (t0 + 1) fun t ht => ?_]
    · simp [Nat.add_assoc, Nat.add_comm 1]
    · have := h (t + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, Nat.pow_succ, ← Nat.div_div_eq_div_mul] at this
      rw [show t0 + 1 + t + 1 = t0 + (t + 1) + 1 by (clear * -; omega), this,
        show t0 + (t + 1) = t0 + 1 + t by (clear * -; omega), Nat.div_div_eq_div_mul, Nat.mul_comm,
        ← Nat.div_div_eq_div_mul]

theorem msgDigits_length (m : Digest) : (msgDigits m).length = 128 := by
  simp [msgDigits, List.length_flatMap]

theorem wotsDigits_length (m : Digest) : (wotsDigits m).length = wotsLen := by
  simp [wotsDigits, msgDigits_length, wotsLen]

/-- **`wots_sound`** (§4.2): chain ends that are the contract's chains from the signed values at
the message's digits, the leaf of those ends, and a walk along the path with the index's bits that
reaches `vk`, give the contract's `SigOk`. -/
theorem wots_sound {vk m : Digest} {σ : Sig} (hidx : σ.idx < 2 ^ sigHeight)
    (hots : σ.ots.length = wotsLen) (hpath : σ.path.length = sigHeight) {ends : List Digest}
    (hlen : ends.length = wotsLen)
    (hends : ∀ i (hi : i < wotsLen), ends[i]'(hlen ▸ hi) =
      wotsChain σ.idx i ((wotsDigits m)[i]'(by rw [wotsDigits_length]; exact hi))
        (3 - (wotsDigits m)[i]'(by rw [wotsDigits_length]; exact hi)) (σ.ots[i]'(hots ▸ hi)))
    {cur : ℕ → Digest} (hleaf : cur 0 = wotsLeaf σ.idx ends)
    (hwalk : ∀ t (ht : t < σ.path.length), cur (t + 1) = if σ.idx / 2 ^ t % 2 = 0
      then sigNode (cur t) σ.path[t] else sigNode σ.path[t] (cur t))
    (hroot : cur sigHeight = vk) : SigOk vk m σ = true := by
  have hE : wotsEnds σ.idx m σ.ots = ends := by
    apply List.ext_getElem (by simp [wotsEnds, wotsDigits_length, hots, hlen])
    intro i h1 h2
    simp only [wotsEnds, List.getElem_mapIdx, List.getElem_zip]
    exact (hends i (hlen ▸ h2)).symm
  have hr := sigRoot_bits cur σ.path σ.idx 0 fun t ht => by simpa using hwalk t ht
  simp only [SigOk, hidx, hots, hpath, decide_true, Bool.true_and, decide_eq_true_eq, hE,
    ← hleaf, hr, Nat.zero_add, hroot]

/-! ## Digits from bits (new) -/

theorem flatMap4_getElem {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 4) :
    ∀ (l : List α) (q r : ℕ) (hq : q < l.length) (hr : r < 4) (h : 4 * q + r < (l.flatMap f).length),
      (l.flatMap f)[4 * q + r] = (f l[q])[r]'(by rw [hf]; exact hr)
  | [], _, _, hq, _, _ => absurd hq (by simp)
  | a :: l, q, r, hq, hr, h => by
    simp only [List.flatMap_cons] at h ⊢
    cases q with
    | zero =>
      rw [List.getElem_append_left (by rw [hf]; (clear * - hr; omega))]; simp
    | succ q =>
      rw [List.getElem_append_right (by rw [hf]; (clear * - hr; omega))]
      have := flatMap4_getElem f hf l q r (by simpa using hq) hr
        (by simp only [List.length_append, hf] at h; (clear * - h; omega))
      simp only [hf, show 4 * (q + 1) + r - 4 = 4 * q + r by (clear * - hr; omega), this, List.getElem_cons_succ]

theorem msgDigits_getElem (m : Digest) {i : ℕ} (hi : i < 128) :
    (msgDigits m)[i]'(by rw [msgDigits_length]; exact hi) = m[i / 4].toNat / 4 ^ (i % 4) % 4 := by
  have h := flatMap4_getElem (fun b : UInt8 => (List.range 4).map fun t => b.toNat / 4 ^ t % 4)
    (by simp) m.toList (i / 4) (i % 4) (by simp; omega) (Nat.mod_lt _ (by norm_num))
    (by rw [show 4 * (i / 4) + i % 4 = i by omega]; simpa [msgDigits_length, msgDigits] using hi)
  simp only [show 4 * (i / 4) + i % 4 = i by omega] at h
  simp only [msgDigits, h, List.getElem_map, List.getElem_range, Vector.getElem_toList]

/-- A base-4 digit of a number is two of its bits. -/
theorem div_four_pow_mod (n u : ℕ) :
    n / 4 ^ u % 4 = (n.testBit (2 * u)).toNat + 2 * (n.testBit (2 * u + 1)).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    show 4 ^ u = 2 ^ (2 * u) by rw [pow_mul]; norm_num, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize n / 2 ^ (2 * u) = q
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;>
  rcases Nat.mod_two_eq_zero_or_one (q / 2) with h' | h' <;> simp [h, h'] <;> omega

theorem testBit_byte (b : UInt8) (j : ℕ) : b.toNat.testBit j = Bits.bbit b j := rfl

/-- **Digit `i` of a message from its bits**: with byte `k` of `m` the byte `k % 8` of lane
`k / 8` of `w`, digit `i < 128` is bit `2i` plus twice bit `2i + 1` of the lanes. -/
theorem msgDigit_bits (m : Digest) (w : ℕ → UInt64)
    (hm : ∀ k (hk : k < 32), m[k] = Bits.byteW (w (k / 8)) (k % 8)) {i : ℕ} (hi : i < 128) :
    (msgDigits m)[i]'(by rw [msgDigits_length]; exact hi) =
      (Bits.ubit (w (i / 32)) (2 * i % 64)).toNat + 2 * (Bits.ubit (w (i / 32)) (2 * i % 64 + 1)).toNat := by
  rw [msgDigits_getElem m hi, hm _ (by omega), div_four_pow_mod, testBit_byte, testBit_byte,
    Bits.bbit_byteW _ (by omega) (by omega), Bits.bbit_byteW _ (by omega) (by omega)]
  rw [show i / 4 / 8 = i / 32 by omega, show 8 * (i / 4 % 8) + 2 * (i % 4) = 2 * i % 64 by omega,
    show 8 * (i / 4 % 8) + (2 * (i % 4) + 1) = 2 * i % 64 + 1 by omega]

/-! ## The checksum (new) -/

/-- `Σ_k 2^k c_k` over the first `n` Boolean `c`. -/
def bitsVal (c : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if c n then 2 ^ n else 0) + bitsVal c n

theorem bitsVal_lt (c : ℕ → Bool) : ∀ n, bitsVal c n < 2 ^ n
  | 0 => by simp [bitsVal]
  | n + 1 => by
    have := bitsVal_lt c n
    rw [bitsVal, pow_succ]; split <;> omega

theorem bitsVal_testBit (c : ℕ → Bool) : ∀ n, ∀ k < n, (bitsVal c n).testBit k = c k
  | 0, k, hk => absurd hk (by omega)
  | n + 1, k, hk => by
    have hlt := bitsVal_lt c n
    rw [bitsVal]
    rcases Nat.lt_or_ge k n with h | h
    · rw [← bitsVal_testBit c n k h]
      split
      · exact Nat.testBit_two_pow_add_gt h _
      · rw [Nat.zero_add]
    · obtain rfl : k = n := by (clear * - hk h; omega)
      split
      · rename_i hc; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, hc]; rfl
      · rename_i hc; rw [Nat.zero_add, Nat.testBit_lt_two_pow hlt]; simpa using hc

/-- **The checksum digits from bits**: if the checksum `C = Σ (3 − dᵢ)` of the message digits
equals `Σ_k 2^k c_k` over ten bits, the checksum digit `t < 5` is `c_{2t} + 2 c_{2t+1}`. -/
theorem checksum_digit (m : Digest) (c : ℕ → Bool)
    (hC : ((msgDigits m).map (3 - ·)).sum = bitsVal c 10) {t : ℕ} (ht : t < 5) :
    (wotsDigits m)[128 + t]'(by rw [wotsDigits_length]; simp [wotsLen]; omega) =
      (c (2 * t)).toNat + 2 * (c (2 * t + 1)).toNat := by
  simp only [wotsDigits]
  rw [List.getElem_append_right (by rw [msgDigits_length]; omega)]
  simp only [msgDigits_length, List.getElem_map, List.getElem_range,
    show 128 + t - 128 = t by omega, hC, div_four_pow_mod]
  rw [bitsVal_testBit c 10 _ (by omega), bitsVal_testBit c 10 _ (by omega)]

theorem msgDigits_le (m : Digest) : ∀ d ∈ msgDigits m, d ≤ 3 := by
  intro d hd
  simp only [msgDigits, List.mem_flatMap, List.mem_map, List.mem_range] at hd
  obtain ⟨b, -, t, -, rfl⟩ := hd
  omega

theorem checksum_le (m : Digest) : ((msgDigits m).map (3 - ·)).sum ≤ 384 := by
  have : ∀ l : List ℕ, ((l.map (3 - ·)).sum ≤ 3 * l.length) := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [List.sum_cons]; omega
  have := this (msgDigits m)
  rw [msgDigits_length] at this; omega

/-- Powers of `x` with exponents `3 − d` multiply to `x^{Σ (3 − d)}`. -/
theorem prod_pow_sum (l : List ℕ) :
    (l.map fun d => FK.x ^ (3 - d)).prod = FK.x ^ (l.map (3 - ·)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.prod_cons, List.sum_cons, ih, pow_add]

/-- **The checksum equation**: from `x^{Σ (3 − dᵢ)} = x^{Σ 2^k c_k}` with exponents below the
injectivity bound. -/
theorem checksum_of_pow (m : Digest) (c : ℕ → Bool)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    (h : FK.x ^ ((msgDigits m).map (3 - ·)).sum = FK.x ^ bitsVal c 10) :
    ((msgDigits m).map (3 - ·)).sum = bitsVal c 10 :=
  hinj _ _ (by have := checksum_le m; omega) (by have := bitsVal_lt c 10; simpa using this) h

end Lvm.Wots
end
-- ===== end of `LvmWotsSel` =====

-- ===== merged from `LvmQSigCheck` (GOLF module merge: `LvmQSigCheck.lean` is now a stub importing `LvmQSigDefs`) =====
section

/-!
# `Q_sig`: the WOTS checksum, multiplicatively

New for lvm (WP-12; FR `FRNodeRows4Wots`'s `sumRows` idea: the checksum as a product of powers of
a generator, no integer arithmetic). `gCheck_spec`: in every memory where `gCheck`'s rows and its
assertion hold (gate `1`), with Boolean digit bits, `x^{Σ_{i<128} (3 − dᵢ)} = x^{Σ_k 2^k c_k}`.
-/

set_option autoImplicit false

namespace Lvm.QSig

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Wots

/-- A product over a range, pairs folded. -/
theorem prod_pairs (A : Nat → FK) : ∀ n,
    ((List.range (2 * n)).map A).prod = ((List.range n).map fun y => A (2 * y) * A (2 * y + 1)).prod
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.prod_append, prod_pairs A n]
    simp [mul_assoc]

theorem bnat_le (b : FK) : bnat b ≤ 1 := by unfold bnat; split <;> omega

/-- **The checksum factor**: `(Z + (x+1)·b₀ + x)·(Z + (x²+1)·b₁ + x²) = x^{3 − d}`. -/
theorem factor_eq {b0 b1 : FK} (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1) :
    (0 + (FK.x + 1) * b0 + FK.x) * (0 + (FK.x ^ 2 + 1) * b1 + FK.x ^ 2) + 0 =
      FK.x ^ (3 - (bnat b0 + 2 * bnat b1)) := by
  have h01 : ¬ ((0 : FK) = 1) := by decide
  have h2 : (2 : FK) = 0 := CharTwo.two_eq_zero
  have h4 : (4 : FK) = 0 := by rw [show (4 : FK) = 2 * 2 by norm_num, h2, zero_mul]
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
    simp [bnat, h01] <;> ring_nf <;> simp [h2, h4]

/-- **A product-tree level**: output `y` is `a[2y]·a[2y+1]`. -/
theorem pt_spec {c : Ctx} {M : Mem} {d src st Zn : Nat} {p : Ptr}
    (h : SegsHold c M p (loop [d] (ptTpl src st Zn) p).2) (hZ : M.k Zn = 0) {y : Nat}
    (hy : y < 2 ^ d) :
    M.k (p.k + y) = M.k (src + 2 * st * y) * M.k (src + st + 2 * st * y) := by
  have r := loopK_mad h (by simpa using hy) (t := 0) (by simp [ptTpl]) rfl rfl rfl rfl
  rw [cell_lin1 _ 0 _ (by simp [loop_apply, ptTpl])
      (fun r hr => by simp [loop_apply, ptTpl] at hr; subst hr; simp),
    ov_oS _ _ rfl hy, ov_oS _ _ rfl hy, ov_oA, hZ, add_zero] at r
  simpa [loop_apply, ptTpl] using r

/-- The ten checksum bits as Booleans. -/
def cbit (M : Mem) (I : SigIn) (k : Nat) : Bool := decide (M.k (I.bc + k) = 1)

/-- `Σ_{j<n} 2^{k+j} c_{k+j}`. -/
def cexp (c : Nat → Bool) (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if c k then 2 ^ k else 0) + cexp c (k + 1) n

theorem bitsVal_cexp (c : Nat → Bool) : ∀ n k, bitsVal c (k + n) = bitsVal c k + cexp c k n
  | 0, k => by simp [cexp]
  | n + 1, k => by
    rw [show k + (n + 1) = (k + 1) + n by omega, bitsVal_cexp c n (k + 1), cexp, bitsVal]
    ring

/-- **The bit factors' product.** -/
theorem cbitsGo_spec {c : Ctx} {M : Mem} {I : SigIn} {Z : Cell} (hZt : Z.ty = .K)
    (hZ : M.k Z.n = 0) (hb : ∀ k < 10, M.k (I.bc + k) = 0 ∨ M.k (I.bc + k) = 1) :
    ∀ n k (acc : Cell) (p : Ptr), acc.ty = .K → k + n ≤ 10 →
      SegsHold c M p (cbitsGo I Z k n acc p).2 →
      (cbitsGo I Z k n acc p).1.ty = .K ∧
        M.k (cbitsGo I Z k n acc p).1.n = M.k acc.n * FK.x ^ cexp (cbit M I) k n
  | 0, k, acc, p, ht, _, _ => by simp [cbitsGo, pure_apply, cexp, ht]
  | n + 1, k, acc, p, ht, hkn, h => by
    unfold cbitsGo at h ⊢
    refine seqH (Q := fun r : Cell => r.ty = .K ∧ M.k r.n = M.k acc.n * FK.x ^ cexp (cbit M I) k (n + 1))
      h fun hg p1 h => ?_
    obtain ⟨Zt, Zn⟩ := Z
    simp only at hZt; subst hZt
    have eg := linK_spec hg
    have tg : (lin .K (FK.x ^ 2 ^ k + 1) 1 ⟨.K, Zn⟩ (kc (I.bc + k)) p).1 = kc p.k := rfl
    rw [tg]
    refine seqH (Q := fun r : Cell => r.ty = .K ∧ M.k r.n = M.k acc.n * FK.x ^ cexp (cbit M I) k (n + 1))
      h fun ha p2 h => ?_
    obtain ⟨At, An⟩ := acc
    simp only at ht; subst ht
    have ea := mulAddK_spec ha
    have ta : (mad ⟨.K, An⟩ (kc p.k) ⟨.K, Zn⟩ p1).1 = kc p1.k := rfl
    rw [ta]
    obtain ⟨t1, e1⟩ := cbitsGo_spec rfl hZ hb n (k + 1) (kc p1.k) p2 rfl (by (clear * - hkn; omega)) h
    refine ⟨t1, ?_⟩
    rw [e1, ea, eg, hZ, add_zero]
    simp only [cexp, pow_add, cbit]
    have h2 : (2 : FK) = 0 := CharTwo.two_eq_zero
    rcases hb k (by (clear * - hkn; omega)) with e | e <;> simp [e, show ¬ ((0 : FK) = 1) from by decide] <;> ring_nf <;>
      simp [h2]

theorem cell_eta {c : Cell} (h : c.ty = .K) : c = kc c.n := by
  cases c; simp only at h; subst h; rfl

/-- A product-tree level's product. -/
theorem prod_level (A B : Nat → FK) (n : Nat) (h : ∀ y < n, B y = A (2 * y) * A (2 * y + 1)) :
    ((List.range n).map B).prod = ((List.range (2 * n)).map A).prod := by
  rw [prod_pairs]
  congr 1
  exact List.map_congr_left fun y hy => h y (List.mem_range.mp hy)

/-- The digits of the message chains, from the digit bit cells. -/
def mdig (M : Mem) (I : SigIn) (i : Nat) : Nat := bnat (M.k (I.bd + 2 * i)) + 2 * bnat (M.k (I.bd + 2 * i + 1))

/-- A product-tree level at `p` with stride 1 from `src`. -/
theorem pt_level {c : Ctx} {M : Mem} {d src Zn : Nat} {p : Ptr}
    (h : SegsHold c M p (loop [d] (ptTpl src 1 Zn) p).2) (hZ : M.k Zn = 0) {e : Nat} (he : e = d + 1)
    (A : Nat → FK) (hA : ∀ i < 2 ^ e, M.k (src + i) = A i) :
    ((List.range (2 ^ d)).map fun y => M.k (p.k + y)).prod = ((List.range (2 ^ e)).map A).prod := by
  subst he
  rw [pow_succ, mul_comm]
  apply prod_level
  intro y hy
  rw [pt_spec h hZ hy, ← hA _ (by (clear * - hy; omega)), ← hA _ (by (clear * - hy; omega))]
  congr 2 <;> ring

/-- **The checksum gadget**: `x^{Σ_{i<128} (3 − dᵢ)} = x^{Σ_k 2^k c_k}`. -/
theorem gCheck_spec {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} {Z O : Cell} (hZt : Z.ty = .K)
    (hOt : O.ty = .K) (h : SegsHold c M p (gCheck I Z O p).2) (hA : SegsAssert M p (gCheck I Z O p).2)
    (hg : M.k I.flag = 1) (hZ : M.k Z.n = 0) (hO : M.k O.n = 1)
    (hbd : ∀ q < 256, M.k (I.bd + q) = 0 ∨ M.k (I.bd + q) = 1)
    (hbc : ∀ k < 10, M.k (I.bc + k) = 0 ∨ M.k (I.bc + k) = 1) :
    FK.x ^ ((List.range 128).map fun i => 3 - mdig M I i).sum = FK.x ^ bitsVal (cbit M I) 10 := by
  obtain ⟨Zt, Zn⟩ := Z
  simp only at hZt hZ; subst hZt
  obtain ⟨Ot, On⟩ := O
  simp only at hOt hO; subst hOt
  let T : Prop := FK.x ^ ((List.range 128).map fun i => 3 - mdig M I i).sum = FK.x ^ bitsVal (cbit M I) 10
  unfold gCheck at h hA
  refine seqHA (Q := fun _ => T) h hA fun hcs _ p1 h hA => ?_
  -- the factors
  have hP : ∀ i < 128, M.k ((loop [7] (csfTpl I Zn) p).1.p.k + 2 + 3 * i) =
      FK.x ^ (3 - mdig M I i) := by
    intro i hi
    have hi' : i < 2 ^ [7].sum := by simpa using hi
    have r0 := loopK_lin hcs hi' (t := 0) (by simp [csfTpl]) rfl rfl rfl
    have r1 := loopK_lin hcs hi' (t := 1) (by simp [csfTpl]) rfl rfl rfl
    have r2 := loopK_mad hcs hi' (t := 2) (by simp [csfTpl]) rfl rfl rfl rfl
    have hc : ∀ t < 3, ((loop [7] (csfTpl I Zn) p).1.cell t i).n = p.k + t + 3 * i := fun t ht =>
      cell_lin1 _ t i (by simpa [loop_apply, csfTpl] using ht)
        (fun r hr => by simp [loop_apply, csfTpl] at hr; rcases hr with rfl | rfl | rfl <;> simp)
    rw [ov_oA, ov_oS _ _ rfl (by simpa using hi), hZ] at r0 r1
    rw [ov_cur _ _ hi' 0 rfl, ov_cur _ _ hi' 1 rfl, ov_oA, hZ, r0, r1] at r2
    rw [hc 2 (by (clear * -; omega))] at r2
    show M.k (p.k + 2 + 3 * i) = _
    have hb1 : M.k (I.bd + 2 * i + 1) = 0 ∨ M.k (I.bd + 2 * i + 1) = 1 := by
      rw [Nat.add_assoc]; exact hbd _ (by (clear * - hi; omega))
    rw [r2, show I.bd + 1 + 2 * i = I.bd + 2 * i + 1 by ring,
      factor_eq (hbd _ (by (clear * - hi; omega))) hb1]
    rfl
  generalize loop [7] (csfTpl I Zn) p = rcs at hP h hA ⊢
  -- the tree
  refine seqHA (Q := fun _ => T) h hA fun h6 _ p2 h hA => ?_
  have q6 : ((List.range (2 ^ 6)).map fun y => M.k ((loop [6] (ptTpl (rcs.1.p.k + 2) 3 Zn) p1).1.p.k + y)).prod
      = ((List.range 128).map fun i => FK.x ^ (3 - mdig M I i)).prod := by
    show ((List.range (2 ^ 6)).map fun y => M.k (p1.k + y)).prod = _
    rw [show (128 : Nat) = 2 * 2 ^ 6 by norm_num]
    apply prod_level
    intro y hy
    rw [pt_spec h6 hZ hy, ← hP _ (by (clear * - hy; omega)), ← hP _ (by (clear * - hy; omega))]
    congr 2 <;> ring
  generalize loop [6] (ptTpl (rcs.1.p.k + 2) 3 Zn) p1 = r6 at q6 h hA ⊢
  refine seqHA (Q := fun _ => T) h hA fun h5 _ p3 h hA => ?_
  have q5 := pt_level h5 hZ (e := 6) rfl _ fun i _ => rfl
  rw [q6] at q5
  replace q5 : ((List.range (2 ^ 5)).map fun y =>
      M.k ((loop [5] (ptTpl r6.1.p.k 1 Zn) p2).1.p.k + y)).prod = _ := q5
  generalize loop [5] (ptTpl r6.1.p.k 1 Zn) p2 = r5 at q5 h hA ⊢
  refine seqHA (Q := fun _ => T) h hA fun h4 _ p4 h hA => ?_
  have q4 := pt_level h4 hZ (e := 5) rfl _ fun i _ => rfl
  rw [q5] at q4
  replace q4 : ((List.range (2 ^ 4)).map fun y =>
      M.k ((loop [4] (ptTpl r5.1.p.k 1 Zn) p3).1.p.k + y)).prod = _ := q4
  generalize loop [4] (ptTpl r5.1.p.k 1 Zn) p3 = r4 at q4 h hA ⊢
  refine seqHA (Q := fun _ => T) h hA fun h3 _ p5 h hA => ?_
  have q3 := pt_level h3 hZ (e := 4) rfl _ fun i _ => rfl
  rw [q4] at q3
  replace q3 : ((List.range (2 ^ 3)).map fun y =>
      M.k ((loop [3] (ptTpl r4.1.p.k 1 Zn) p4).1.p.k + y)).prod = _ := q3
  generalize loop [3] (ptTpl r4.1.p.k 1 Zn) p4 = r3 at q3 h hA ⊢
  refine seqHA (Q := fun _ => T) h hA fun h2 _ p6 h hA => ?_
  have q2 := pt_level h2 hZ (e := 3) rfl _ fun i _ => rfl
  rw [q3] at q2
  replace q2 : ((List.range (2 ^ 2)).map fun y =>
      M.k ((loop [2] (ptTpl r3.1.p.k 1 Zn) p5).1.p.k + y)).prod = _ := q2
  generalize loop [2] (ptTpl r3.1.p.k 1 Zn) p5 = r2 at q2 h hA ⊢
  refine seqHA (Q := fun _ => T) h hA fun h1 _ p7 h hA => ?_
  have q1 := pt_level h1 hZ (e := 2) rfl _ fun i _ => rfl
  rw [q2] at q1
  replace q1 : ((List.range (2 ^ 1)).map fun y =>
      M.k ((loop [1] (ptTpl r2.1.p.k 1 Zn) p6).1.p.k + y)).prod = _ := q1
  generalize loop [1] (ptTpl r2.1.p.k 1 Zn) p6 = r1 at q1 h hA ⊢
  refine seqHA (Q := fun _ => T) h hA fun h0 _ p8 h hA => ?_
  have q0 := pt_level h0 hZ (e := 1) rfl _ fun i _ => rfl
  rw [q1] at q0
  have c0 : (loop [0] (ptTpl r1.1.p.k 1 Zn) p7).1.cell 0 0 = kc p7.k := by
    simp [loop_apply, LoopOut.cell, ptTpl, lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at]
  rw [c0] at h hA
  generalize loop [0] (ptTpl r1.1.p.k 1 Zn) p7 = r0 at q0 h hA ⊢
  -- the bit side
  refine seqHA (Q := fun _ => T) h hA fun hq _ p9 h hA => ?_
  obtain ⟨tq, eq⟩ := cbitsGo_spec (Z := ⟨.K, Zn⟩) rfl hZ hbc 10 0 ⟨.K, On⟩ p8 rfl (by (clear * -; omega)) hq
  have ecq : (cbits I ⟨.K, Zn⟩ ⟨.K, On⟩ p8).1 = kc (cbits I ⟨.K, Zn⟩ ⟨.K, On⟩ p8).1.n :=
    cell_eta tq
  have eq' : M.k (cbits I ⟨.K, Zn⟩ ⟨.K, On⟩ p8).1.n = FK.x ^ bitsVal (cbit M I) 10 := by
    show M.k (cbitsGo I ⟨.K, Zn⟩ 0 10 ⟨.K, On⟩ p8).1.n = _
    rw [eq, hO, one_mul, show bitsVal (cbit M I) 10 = bitsVal (cbit M I) (0 + 10) from rfl,
      bitsVal_cexp]
    simp [bitsVal]
  beta_reduce at h hA
  rw [ecq] at h hA
  rw [hold_bind] at h
  rw [assert_bind] at hA
  have heq := assertEqKK_spec h.1 hA.1 hg
  rw [eq'] at heq
  simp only [pow_zero, pow_one, List.range_one, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Nat.add_zero] at q0
  show FK.x ^ ((List.range 128).map fun i => 3 - mdig M I i).sum = _
  rw [← heq, q0]
  have := prod_pow_sum ((List.range 128).map (mdig M I))
  simp only [List.map_map] at this
  exact this.symm

end Lvm.QSig
end
-- ===== end of `LvmQSigCheck` =====

-- ===== merged from `LvmQSigMsg` (GOLF module merge: `LvmQSigMsg.lean` is now a stub importing `LvmQSigDefs`) =====
section

/-!
# `Q_sig`: the message lanes as words

New for lvm (WP-12). For each message template of `LvmQSig`, in every memory where its rows hold
(and the zero cell is `0`), the lanes' words (`(M.k _).val`) are the `XOR`s of the operand words
and constants that `LvmWotsMsg`'s layout lemmas take as hypotheses.
-/

set_option autoImplicit false

namespace Lvm.QSig

open Lvm Lvm.Loop Lvm.Loop.Build

/-- The word of a cell. -/
abbrev V (M : Mem) (a : Nat) : UInt64 := (M.k a).val

/-- The word of an operand at an iteration. -/
abbrev OV (M : Mem) (o : LoopOut) (jf : Nat) (x : Opd) : UInt64 := (ov M o jf x).val

section lanes

variable {c : Ctx} {M : Mem} {dims : List Nat} {tpl : List LRow} {p : Ptr} {jf t : Nat}

theorem lane1 (h : SegsHold c M p (loop dims tpl p).2) (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) {k' : FK} {a b : Opd} (hr : tpl.getD t default = lr 1 k' a b)
    (ha : OpdK (loop dims tpl p).1 a) (hb : OpdK (loop dims tpl p).1 b) {x y z : UInt64}
    (hx : OV M (loop dims tpl p).1 jf a = x) (hy : OV M (loop dims tpl p).1 jf b = y)
    (hz : k'.val = z) : V M ((loop dims tpl p).1.cell t jf).n = x ^^^ y ^^^ z := by
  show (M.k ((loop dims tpl p).1.cell t jf).n).val = _
  rw [loopK_lin h hjf ht hr ha hb, one_mul, ← hx, ← hy, ← hz]; rfl

theorem lane1z (h : SegsHold c M p (loop dims tpl p).2) (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) {a b : Opd} (hr : tpl.getD t default = lr 1 0 a b)
    (ha : OpdK (loop dims tpl p).1 a) (hb : OpdK (loop dims tpl p).1 b) {x y : UInt64}
    (hx : OV M (loop dims tpl p).1 jf a = x) (hy : OV M (loop dims tpl p).1 jf b = y) :
    V M ((loop dims tpl p).1.cell t jf).n = x ^^^ y := by
  show (M.k ((loop dims tpl p).1.cell t jf).n).val = _
  rw [loopK_lin h hjf ht hr ha hb, one_mul, add_zero, ← hx, ← hy]; rfl

theorem lane0 (h : SegsHold c M p (loop dims tpl p).2) (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) {k' : FK} {a b : Opd} (hr : tpl.getD t default = lr 0 k' a b)
    (ha : OpdK (loop dims tpl p).1 a) (hb : OpdK (loop dims tpl p).1 b) {x z : UInt64}
    (hx : OV M (loop dims tpl p).1 jf a = x) (hz : k'.val = z) :
    V M ((loop dims tpl p).1.cell t jf).n = x ^^^ z := by
  show (M.k ((loop dims tpl p).1.cell t jf).n).val = _
  rw [loopK_lin h hjf ht hr ha hb, zero_mul, add_zero, ← hx, ← hz]; rfl

theorem lane00 (h : SegsHold c M p (loop dims tpl p).2) (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) {a b : Opd} (hr : tpl.getD t default = lr 0 0 a b)
    (ha : OpdK (loop dims tpl p).1 a) (hb : OpdK (loop dims tpl p).1 b) {x : UInt64}
    (hx : OV M (loop dims tpl p).1 jf a = x) : V M ((loop dims tpl p).1.cell t jf).n = x := by
  show (M.k ((loop dims tpl p).1.cell t jf).n).val = _
  rw [loopK_lin h hjf ht hr ha hb, zero_mul, add_zero, add_zero, ← hx]

theorem laneZ {Zn : Nat} (h : SegsHold c M p (loop dims tpl p).2) (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) (hr : tpl.getD t default = lr 0 0 (oA Zn) (oA Zn)) (hZ : M.k Zn = 0) :
    V M ((loop dims tpl p).1.cell t jf).n = 0 := by
  show (M.k ((loop dims tpl p).1.cell t jf).n).val = _
  rw [loopK_lin h hjf ht hr rfl rfl, ov_oA, hZ, zero_mul, add_zero, add_zero]; rfl

theorem lanePad {Zn : Nat} (h : SegsHold c M p (loop dims tpl p).2) (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) (hr : tpl.getD t default = padLane Zn) (hZ : M.k Zn = 0) :
    V M ((loop dims tpl p).1.cell t jf).n = 0x8000000000000000 := by
  show (M.k ((loop dims tpl p).1.cell t jf).n).val = _
  rw [loopK_lin h hjf ht hr rfl rfl, ov_oA, hZ, zero_mul, add_zero, zero_add]

end lanes

theorem ovS_V {M : Mem} {o : LoopOut} {d jf n s n2 : Nat} (hd : o.dims = [d]) (hjf : jf < 2 ^ d)
    (h : n + s * jf = n2) : OV M o jf (oS n s) = V M n2 := by
  subst h; simp only [OV, V, ov_oS M o hd hjf]

/-- **A chain step's lanes** (template `stepsTpl`, step `s < 3`, lanes `17 s + l`). -/
theorem steps_spec {c : Ctx} {M : Mem} {dims : List Nat} {p : Ptr} {I : SigIn} {Zn : Nat} {T : Opd}
    {c1 : Nat → UInt64} {xb st : Nat}
    (h : SegsHold c M p (loop dims (stepsTpl I Zn T c1 xb st) p).2) {jf : Nat}
    (hjf : jf < 2 ^ dims.sum) (hT : OpdK (loop dims (stepsTpl I Zn T c1 xb st) p).1 T)
    (hZ : M.k Zn = 0) {s : Nat} (hs : s < 3) :
    let o := (loop dims (stepsTpl I Zn T c1 xb st) p).1
    let L := fun l => V M (o.cell (17 * s + l) jf).n
    let X := fun k => OV M o jf (oS (xb + 8 * s + k) st)
    L 0 = V M I.bi ^^^ 0x57 ∧ L 1 = (OV M o jf T ^^^ X 0) ^^^ c1 s ∧
      (∀ k, 1 ≤ k → k < 4 → L (k + 1) = X (2 * k - 1) ^^^ X (2 * k)) ∧
      L 5 = X 7 ^^^ 0x1000000 ∧ (∀ l, 6 ≤ l → l < 16 → L l = 0) ∧ L 16 = 0x8000000000000000 := by
  dsimp only
  have hlen : (stepsTpl I Zn T c1 xb st).length = 51 := by simp [stepsTpl, stepLanes, zeroLanes]
  refine ⟨?_, ?_, fun k hk1 hk2 => ?_, ?_, fun l hl1 hl2 => ?_, ?_⟩
  · interval_cases s <;> apply lane0 h hjf <;>
      first | (rw [hlen]; (clear * -; omega)) | rfl
  · interval_cases s <;> apply lane1 h hjf <;>
      first | (rw [hlen]; (clear * -; omega)) | rfl | assumption
  · interval_cases s <;> interval_cases k <;> apply lane1z h hjf <;>
      first | (rw [hlen]; (clear * -; omega)) | rfl
  · interval_cases s <;> apply lane0 h hjf <;>
      first | (rw [hlen]; (clear * -; omega)) | rfl
  · interval_cases s <;> interval_cases l <;> apply laneZ h hjf (hZ := hZ) <;>
      first | (rw [hlen]; (clear * -; omega)) | rfl
  · interval_cases s <;> apply lanePad h hjf (hZ := hZ) <;> first | (rw [hlen]; (clear * -; omega)) | rfl

/-- **Two digests after a tag** (template `twoLanes`). -/
theorem two_spec {c : Ctx} {M : Mem} {dims : List Nat} {p : Ptr} {Zn : Nat} {tag : UInt64}
    {aB bB st : Nat} (h : SegsHold c M p (loop dims (twoLanes Zn tag aB bB st) p).2) {jf : Nat}
    (hjf : jf < 2 ^ dims.sum) (hZ : M.k Zn = 0) :
    let o := (loop dims (twoLanes Zn tag aB bB st) p).1
    let L := fun l => V M (o.cell l jf).n
    let A := fun k => OV M o jf (oS (aB + k) st)
    let B := fun k => OV M o jf (oS (bB + k) st)
    L 0 = A 0 ^^^ tag ∧ (∀ k, 1 ≤ k → k < 4 → L k = A (2 * k - 1) ^^^ A (2 * k)) ∧
      L 4 = A 7 ^^^ B 0 ∧ (∀ k, 1 ≤ k → k < 4 → L (4 + k) = B (2 * k - 1) ^^^ B (2 * k)) ∧
      L 8 = B 7 ^^^ 0x100 ∧ (∀ l, 9 ≤ l → l < 16 → L l = 0) ∧ L 16 = 0x8000000000000000 := by
  dsimp only
  have hlen : (twoLanes Zn tag aB bB st).length = 17 := by simp [twoLanes, zeroLanes]
  refine ⟨?_, fun k hk1 hk2 => ?_, ?_, fun k hk1 hk2 => ?_, ?_, fun l hl1 hl2 => ?_, ?_⟩
  · apply lane0 h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · interval_cases k <;> apply lane1z h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · apply lane1z h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · interval_cases k <;> apply lane1z h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · apply lane0 h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · interval_cases l <;> apply laneZ h hjf (hZ := hZ) <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · apply lanePad h hjf (hZ := hZ) <;> first | (rw [hlen]; (clear * -; omega)) | rfl

/-- **`leafStmt`'s lanes** (template `leafStmtLanes`). -/
theorem leafStmt_spec {c : Ctx} {M : Mem} {dims : List Nat} {p : Ptr} {I : SigIn} {Zn : Nat}
    (h : SegsHold c M p (loop dims (leafStmtLanes I Zn) p).2) {jf : Nat} (hjf : jf < 2 ^ dims.sum)
    (hZ : M.k Zn = 0) :
    let o := (loop dims (leafStmtLanes I Zn) p).1
    let L := fun l => V M (o.cell l jf).n
    L 0 = V M I.bh ^^^ 0x4C ∧ (∀ k, 1 ≤ k → k < 4 → L k = V M (I.bh + 2 * k - 1) ^^^ V M (I.bh + 2 * k)) ∧
      L 4 = V M (I.bh + 7) ^^^ V M I.bn ∧ L 5 = V M (I.bn + 1) ^^^ 0x100 ∧
      (∀ l, 6 ≤ l → l < 16 → L l = 0) ∧ L 16 = 0x8000000000000000 := by
  dsimp only
  have hlen : (leafStmtLanes I Zn).length = 17 := by simp [leafStmtLanes, zeroLanes]
  refine ⟨?_, fun k hk1 hk2 => ?_, ?_, ?_, fun l hl1 hl2 => ?_, ?_⟩
  · apply lane0 h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · interval_cases k <;> apply lane1z h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · apply lane1z h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · apply lane0 h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · interval_cases l <;> apply laneZ h hjf (hZ := hZ) <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · apply lanePad h hjf (hZ := hZ) <;> first | (rw [hlen]; (clear * -; omega)) | rfl

/-- **The key leaf's lanes 0, 1** (template `leafA`). -/
theorem leafA_spec {c : Ctx} {M : Mem} {dims : List Nat} {p : Ptr} {I : SigIn}
    (h : SegsHold c M p (loop dims (leafA I) p).2) {jf : Nat} (hjf : jf < 2 ^ dims.sum) :
    V M ((loop dims (leafA I) p).1.cell 0 jf).n = V M I.bi ^^^ 0x4B ∧
      V M ((loop dims (leafA I) p).1.cell 1 jf).n = V M I.be := by
  have hlen : (leafA I).length = 2 := rfl
  constructor
  · apply lane0 h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · apply lane00 h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl

/-- **The key leaf's lanes `2 + m`** (template `leafB`, loop over `m < 512`). -/
theorem leafB_spec {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn}
    (h : SegsHold c M p (loop [9] (leafB I) p).2) {m : Nat} (hm : m < 2 ^ 9) :
    V M ((loop [9] (leafB I) p).1.cell 0 m).n = V M (I.be + 2 * m + 1) ^^^ V M (I.be + 2 * (m + 1)) := by
  have hm' : m < 2 ^ [9].sum := by simpa using hm
  apply lane1z h hm' (by simp [leafB]) rfl
  · rfl
  · rfl
  · exact ovS_V rfl hm (by (clear * -; omega))
  · exact ovS_V rfl hm (by (clear * -; omega))

/-- **The key leaf's lanes 514 … 543** (template `leafC`, row `k` = lane `514 + k`). -/
theorem leafC_spec {c : Ctx} {M : Mem} {dims : List Nat} {p : Ptr} {I : SigIn} {Zn : Nat}
    (h : SegsHold c M p (loop dims (leafC I Zn) p).2) {jf : Nat} (hjf : jf < 2 ^ dims.sum)
    (hZ : M.k Zn = 0) :
    let L := fun k => V M ((loop dims (leafC I Zn) p).1.cell k jf).n
    (∀ k < 19, L k = V M (I.be + 2 * (512 + k) + 1) ^^^ V M (I.be + 2 * (513 + k))) ∧
      L 19 = V M (I.be + 2 * 531 + 1) ^^^ 0x100 ∧ (∀ k, 20 ≤ k → k < 29 → L k = 0) ∧
      L 29 = 0x8000000000000000 := by
  dsimp only
  have hlen : (leafC I Zn).length = 30 := by simp [leafC, zeroLanes]
  refine ⟨fun k hk => ?_, ?_, fun k hk1 hk2 => ?_, ?_⟩
  · interval_cases k <;> apply lane1z h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · apply lane0 h hjf <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · interval_cases k <;> apply laneZ h hjf (hZ := hZ) <;> first | (rw [hlen]; (clear * -; omega)) | rfl
  · apply lanePad h hjf (hZ := hZ) <;> first | (rw [hlen]; (clear * -; omega)) | rfl

end Lvm.QSig
end
-- ===== end of `LvmQSigMsg` =====

-- ===== merged from `LvmQSigParts` (GOLF module merge: `LvmQSigParts.lean` is now a stub importing `LvmQSigDefs`) =====
section

/-!
# `Q_sig`: its parts

New for lvm (WP-12). `qsig_parts`, `gMsg_parts`: where `Q_sig`'s rows and assertions hold, every
part's rows and assertions hold at some pointer, and its output is the field of `Q_sig`'s output
that names it (the frame property of QL's builder: specs are pointer-generic).
-/

set_option autoImplicit false

namespace Lvm.QSig

open Lvm Lvm.Loop Lvm.Loop.Build

theorem ok_bind' {c : Ctx} {M : Mem} {α β : Type} {m : BM α} {f : α → BM β} {p : Ptr}
    (h : Ok c M (m >>= f) p) :
    Ok c M m p ∧ Ok c M (f (m p).1) (p.adv (m p).2) ∧
      ((m >>= f) p).1 = (f (m p).1 (p.adv (m p).2)).1 := by
  obtain ⟨h1, h2⟩ := h
  rw [hold_bind] at h1; rw [assert_bind] at h2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩, rfl⟩

/-- A default loop output (for `getD`). -/
def dLoop : LoopOut := ⟨⟨0, 0⟩, [], []⟩

theorem ok_seqAll_get {c : Ctx} {M : Mem} :
    ∀ (ms : List (BM LoopOut)) (p : Ptr), Ok c M (seqAll ms) p →
      ∀ u < ms.length, ∃ q, Ok c M (ms.getD u (pure dLoop)) q ∧
        (seqAll ms p).1.getD u dLoop = ((ms.getD u (pure dLoop)) q).1
  | [], _, _, u, hu => absurd hu (by simp)
  | m :: ms, p, h, u, hu => by
    obtain ⟨h1, h2⟩ := h
    rw [seqAll_cons_apply, segsHold_append, segsHold_append] at h1
    rw [seqAll_cons_apply, segsAssert_append, segsAssert_append] at h2
    cases u with
    | zero => exact ⟨p, ⟨h1.1, h2.1⟩, by simp [seqAll_cons_apply]⟩
    | succ u =>
      obtain ⟨q, hq, e⟩ := ok_seqAll_get ms _ ⟨h1.2.1, h2.2.1⟩ u (by simpa using hu)
      refine ⟨q, by simpa using hq, ?_⟩
      simp only [seqAll_cons_apply, List.getD_cons_succ]
      exact e

theorem ok_forN_get {c : Ctx} {M : Mem} {n : Nat} {f : Nat → BM LoopOut} {p : Ptr}
    (h : Ok c M (forN n f) p) : ∀ u < n, ∃ q, Ok c M (f u) q ∧ (forN n f p).1.getD u dLoop = (f u q).1 := by
  intro u hu
  obtain ⟨q, hq, e⟩ := ok_seqAll_get _ p h u (by simpa using hu)
  have hg : ((List.range n).map f).getD u (pure dLoop) = f u := by
    rw [List.getD_eq_getElem _ _ (by simpa using hu)]; simp
  rw [hg] at hq e
  exact ⟨q, hq, e⟩

set_option maxRecDepth 100000 in
/-- **The parts of `Q_sig`.** -/
theorem qsig_parts {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : Ok c M (qsig I) p) :
    let o := (qsig I p).1
    (∃ q, Ok c M (gPre I) q ∧ (gPre I q).1 = o.pre) ∧
    (∃ q, Ok c M (loop [7] (chainM I o.pre.1.n o.pre.2.1.n)) q ∧
      (loop [7] (chainM I o.pre.1.n o.pre.2.1.n) q).1 = o.cm) ∧
    (∀ u < 5, ∃ q, Ok c M (loop [] (chainC I o.pre.1.n o.pre.2.1.n u)) q ∧
      (loop [] (chainC I o.pre.1.n o.pre.2.1.n u) q).1 = o.cc.getD u dLoop) ∧
    (∃ q, Ok c M (gCheck I o.pre.1 o.pre.2.1) q) ∧
    (∃ q, Ok c M (loop [4] (pathTpl I)) q ∧ (loop [4] (pathTpl I) q).1 = o.pa) ∧
    (∃ q, Ok c M (header I o.pre.1 o.pre.2.1) q) ∧
    (∃ q, Ok c M (assert0 (kc (I.bi + 17)) (kc I.flag)) q) ∧
    (∃ q, Ok c M (gSl I) q) ∧
    (∃ q, Ok c M (gMsg I o.pre.1.n (Tbase o.pre)) q ∧ (gMsg I o.pre.1.n (Tbase o.pre) q).1 = o.msg) := by
  unfold qsig at h ⊢
  intro o
  obtain ⟨o1, h, e1⟩ := ok_bind' h
  obtain ⟨o2, h, e2⟩ := ok_bind' h
  obtain ⟨o3, h, e3⟩ := ok_bind' h
  obtain ⟨o4, h, e4⟩ := ok_bind' h
  obtain ⟨o5, h, e5⟩ := ok_bind' h
  obtain ⟨o6, h, e6⟩ := ok_bind' h
  obtain ⟨o7, h, e7⟩ := ok_bind' h
  obtain ⟨o8, h, e8⟩ := ok_bind' h
  obtain ⟨o9, h, e9⟩ := ok_bind' h
  obtain ⟨o10, h, e10⟩ := ok_bind' h
  refine ⟨⟨_, o1, rfl⟩, ⟨_, o2, rfl⟩, fun u hu => ?_, ⟨_, o4⟩, ⟨_, o5, rfl⟩, ⟨_, o6⟩, ⟨_, o7⟩,
    ⟨_, o8⟩, ⟨_, o10, ?_⟩⟩
  · obtain ⟨q, hq, e⟩ := ok_forN_get o3 u hu
    exact ⟨q, hq, e.symm⟩
  -- `o.msg` through the bind equations (a bare `rfl` makes the kernel unfold the whole builder: 16 s).
  have E := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10))))))))
  rw [show o.pre = (gPre I p).1 from congrArg SigOut.pre E]
  exact (congrArg SigOut.msg E).symm

/-- **The parts of the message gadget.** -/
theorem gMsg_parts {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} {Zn Tb : Nat}
    (h : Ok c M (gMsg I Zn Tb) p) :
    let o := (gMsg I Zn Tb p).1
    (∃ q, Ok c M (loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24)) q ∧
      (loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) q).1 = o.xm) ∧
    (∀ u < 5, ∃ q, Ok c M (loop [] (stepsTpl I Zn (oA Zn)
      (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
      (I.bx + 24 * (128 + u)) 0)) q ∧
      (loop [] (stepsTpl I Zn (oA Zn)
      (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
      (I.bx + 24 * (128 + u)) 0) q).1 = o.xc.getD u dLoop) ∧
    (∃ q, Ok c M (loop [] (leafA I)) q ∧ (loop [] (leafA I) q).1 = o.la) ∧
    (∃ q, Ok c M (loop [9] (leafB I)) q ∧ (loop [9] (leafB I) q).1 = o.lb) ∧
    (∃ q, Ok c M (loop [] (leafC I Zn)) q ∧ (loop [] (leafC I Zn) q).1 = o.lc) ∧
    (∃ q, Ok c M (loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)) q ∧
      (loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16) q).1 = o.xp) ∧
    (∃ q, Ok c M (loop [] (leafStmtLanes I Zn)) q ∧ (loop [] (leafStmtLanes I Zn) q).1 = o.xls) ∧
    (∃ q, Ok c M (loop [] (twoLanes Zn 0x4E I.bcl I.bls 0)) q ∧
      (loop [] (twoLanes Zn 0x4E I.bcl I.bls 0) q).1 = o.xns) := by
  unfold gMsg at h ⊢
  intro o
  obtain ⟨o1, h, e1⟩ := ok_bind' h
  obtain ⟨o2, h, e2⟩ := ok_bind' h
  obtain ⟨o3, h, e3⟩ := ok_bind' h
  obtain ⟨o4, h, e4⟩ := ok_bind' h
  obtain ⟨o5, h, e5⟩ := ok_bind' h
  obtain ⟨o6, h, e6⟩ := ok_bind' h
  obtain ⟨o7, h, e7⟩ := ok_bind' h
  obtain ⟨o8, h, e8⟩ := ok_bind' h
  refine ⟨⟨_, o1, rfl⟩, fun u hu => ?_, ⟨_, o3, rfl⟩, ⟨_, o4, rfl⟩, ⟨_, o5, rfl⟩, ⟨_, o6, rfl⟩,
    ⟨_, o7, rfl⟩, ⟨_, o8, rfl⟩⟩
  obtain ⟨q, hq, e⟩ := ok_forN_get o2 u hu
  exact ⟨q, hq, e.symm⟩

end Lvm.QSig
end
-- ===== end of `LvmQSigParts` =====

-- ===== merged from `LvmWotsMsg` (GOLF module merge: `LvmWotsMsg.lean` is now a stub importing `LvmQSigDefs`) =====
section

/-!
# The message lanes of the signature hashes (byte layouts of the unaligned prefixes)

New for lvm (WP-12). The circuit writes each Keccak message as 17 lanes per block (`K` words); the
sponge reads byte `q` of a message as byte `q mod 8` of lane `q / 8` (`laneByte`). This module
proves, per hash kind, that lanes built from byte-shifted parts (the `BITS` outputs `shl`/`shr`)
and constants carry exactly the contract's bytes, in the form the K2-LS block lemmas
(`LvmKSpongeDigests`: `wotsStep_block`, `two_block`, `leafStmt_block`, `wotsLeaf_bytes`) take.

* `byte_shift`, `lane_shift_byte`: a lane `(A >>> (64 − 8r)) ^^^ (B <<< 8r)` holds the byte stream of
  the words `…, A, B, …` moved up by `r` bytes.
* `wotsStep_lanes` (43 B, `0x57 ‖ enc64 j ‖ i ‖ s ‖ x`: an 11-byte prefix, `x` moved by 3 bytes),
  `two_lanes` (65 B, `tag ‖ a ‖ b`: `sigNode`, `nodeStmt`), `leafStmt_lanes` (41 B,
  `0x4C ‖ h ‖ enc64 n`), `wotsLeaf_lanes` (4,265 B over 32 blocks, `0x4B ‖ enc64 j ‖ ends`).
-/

set_option autoImplicit false

namespace Lvm.Wots

open RecursionFast RecursionFast.Keccak Lvm.Bits Lvm.KSponge

/-- Byte `q` of a lane sequence. -/
def laneByte (lane : ℕ → UInt64) (q : ℕ) : UInt8 := byteW (lane (q / 8)) (q % 8)

/-- The digest whose byte `k` is byte `k mod 8` of word `k / 8`. -/
def digOfW (w : ℕ → UInt64) : Digest := Vector.ofFn fun k : Fin 32 => byteW (w (k / 8)) (k % 8)

theorem digOfW_get (w : ℕ → UInt64) {k : ℕ} (hk : k < 32) :
    (digOfW w)[k] = byteW (w (k / 8)) (k % 8) := by
  simp [digOfW]

/-- Byte `k` of a word is the `k`-th little-endian byte of its number. -/
theorem byteW_toNat (w : UInt64) {k : ℕ} (hk : k < 8) : byteW w k = (w.toNat / 256 ^ k).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have h64 : 8 * k % 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
  have h8 : (8 * k) % 2 ^ 64 = 8 * k := Nat.mod_eq_of_lt (by (clear * - hk; omega))
  simp [byteW, Nat.shiftRight_eq_div_pow, h64, pow_mul]

/-- **A byte-shifted lane** (`0 < r < 8`): byte `t` of `(A >>> (64 − 8r)) ^^^ (B <<< 8r)` is byte
`t + 8 − r` of `A` below `r`, else byte `t − r` of `B`. -/
theorem byte_shift {r : ℕ} (hr0 : 0 < r) (hr : r < 8) (A B : UInt64) {t : ℕ} (ht : t < 8) :
    byteW ((A >>> (64 - 8 * r).toUInt64) ^^^ (B <<< (8 * r).toUInt64)) t =
      if t < r then byteW A (t + 8 - r) else byteW B (t - r) := by
  rw [byteW_xor _ _ ht, show 64 - 8 * r = 8 * (8 - r) by (clear * - hr0 hr; omega), byteW_shr8 _ (by (clear * - hr0 hr; omega)) ht,
    byteW_shl8 _ hr ht]
  split_ifs <;> first | (exfalso; omega) | simp only [UInt8.xor_zero, UInt8.zero_xor]
  congr 1; omega

/-- Byte `t` of lane `l`. -/
theorem laneByte_8 (lane : ℕ → UInt64) (l : ℕ) {t : ℕ} (ht : t < 8) :
    laneByte lane (8 * l + t) = byteW (lane l) t := by
  unfold laneByte; rw [show (8 * l + t) / 8 = l by omega, show (8 * l + t) % 8 = t by omega]

/-- **The stream form**: a lane `l ≥ 1` of the shifted words `X` holds the bytes of `X` at offset
`8l + t − r`. -/
theorem lane_shift_byte {r : ℕ} (hr0 : 0 < r) (hr : r < 8) (X lane : ℕ → UInt64) {l : ℕ} (hl : 1 ≤ l)
    (h : lane l = (X (l - 1) >>> (64 - 8 * r).toUInt64) ^^^ (X l <<< (8 * r).toUInt64)) {t : ℕ}
    (ht : t < 8) : laneByte lane (8 * l + t) = laneByte X (8 * l + t - r) := by
  rw [laneByte_8 _ _ ht, h, byte_shift hr0 hr _ _ ht]
  by_cases h : t < r
  · simp only [h, ↓reduceIte]
    rw [show 8 * l + t - r = 8 * (l - 1) + (t + 8 - r) by omega,
      laneByte_8 _ _ (by (clear * - h; omega))]
  · simp only [h, ↓reduceIte]
    rw [show 8 * l + t - r = 8 * l + (t - r) by (clear * - hl h; omega),
      laneByte_8 _ _ (by (clear * - hr0 hr ht h; omega))]

/-! ## Helpers for the message layouts -/

/-- Dropping the first lane. -/
theorem laneByte_add8 (lane : ℕ → UInt64) (q : ℕ) :
    laneByte lane (8 + q) = laneByte (fun l => lane (l + 1)) q := by
  unfold laneByte; rw [show (8 + q) / 8 = q / 8 + 1 by omega, show (8 + q) % 8 = q % 8 by omega]

theorem byteW_one {t : ℕ} (ht : t < 8) : byteW 1 t = if t = 0 then 1 else 0 := by
  interval_cases t <;> decide

theorem byteW_top {t : ℕ} (ht : t < 8) :
    byteW 0x8000000000000000 t = if t = 7 then 0x80 else 0 := by
  interval_cases t <;> decide

/-- High bytes of a small word vanish. -/
theorem byteW_small (w : UInt64) {n k : ℕ} (hk : k < 8) (hw : w.toNat < 256 ^ n) (hnk : n ≤ k) :
    byteW w k = 0 := by
  rw [byteW_toNat w hk, Nat.div_eq_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) hnk))]
  rfl

theorem padAt_self {L : ℕ} (h : L % 136 ≠ 135) : padAt L L = 1 := by
  unfold padAt; simp [Keccak.rate, h]

theorem padAt_mid {L q : ℕ} (h1 : q ≠ L) (h2 : q % 136 ≠ 135) : padAt L q = 0 := by
  unfold padAt; simp [Keccak.rate, h1, h2]

theorem padAt_end {L q : ℕ} (h1 : q ≠ L) (h2 : q % 136 = 135) : padAt L q = 0x80 := by
  unfold padAt; simp [Keccak.rate, h1, h2]

/-- **A byte stream moved up by `r` bytes**: lane 0 is a constant `c` (bytes below `r`) and
`W 0 <<< 8r`, lanes `1 … n` the shifted words. -/
theorem stream_byte {r : ℕ} (hr0 : 0 < r) (hr : r < 8) (W lane : ℕ → UInt64) (c : UInt64) (n : ℕ)
    (h0 : lane 0 = c ^^^ (W 0 <<< (8 * r).toUInt64)) (hc : ∀ t, r ≤ t → t < 8 → byteW c t = 0)
    (hl : ∀ l, 1 ≤ l → l ≤ n →
      lane l = (W (l - 1) >>> (64 - 8 * r).toUInt64) ^^^ (W l <<< (8 * r).toUInt64))
    {k : ℕ} (hk : r + k < 8 * (n + 1)) : laneByte lane (r + k) = laneByte W k := by
  obtain ⟨l, t, ht, hq⟩ : ∃ l t, t < 8 ∧ r + k = 8 * l + t :=
    ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ _).symm⟩
  rw [hq]
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · rw [laneByte_8 _ _ ht, h0, byteW_xor _ _ ht, hc _ (by (clear * - hq; omega)) ht, byteW_shl8 _ hr ht]
    simp only [show r ≤ t by (clear * - hq; omega), ↓reduceIte, UInt8.zero_xor]
    rw [show k = 8 * 0 + k by (clear * -; omega), laneByte_8 _ _ (by (clear * - hr0 hr ht hq; omega))]
    congr 1; (clear * - hr0 hr ht hq; omega)
  · rw [lane_shift_byte hr0 hr W lane hl1 (hl _ hl1 (by (clear * - hk ht hq; omega))) ht]; congr 1; (clear * - hq; omega)

/-- **The padded tail of a block**: the stream's terminator `1` at `L`, zero lanes `l0 … l1 − 1`,
the top bit in lane `l1`, all in the block ending at lane `l1`. -/
theorem pad_all (lane : ℕ → UInt64) {L l0 l1 : ℕ} (hL : L < 8 * l0) (hl01 : l0 ≤ l1)
    (hblk : (8 * l1 + 8) % 136 = 0) (hL0 : 8 * l1 + 8 ≤ L + 136)
    (hfirst : ∀ q, L ≤ q → q < 8 * l0 → laneByte lane q = if q = L then 1 else 0)
    (hz : ∀ l, l0 ≤ l → l < l1 → lane l = 0) (htop : lane l1 = 0x8000000000000000) :
    ∀ q, L ≤ q → q < 8 * l1 + 8 → laneByte lane q = padAt L q := by
  intro q h1 h2
  by_cases hq : q < 8 * l0
  · rw [hfirst q h1 hq]
    split_ifs with he
    · subst he; exact (padAt_self (by (clear * - hl01 hblk h2 hq hL0; omega))).symm
    · exact (padAt_mid he (by (clear * - hL hl01 hblk hL0 h1 hq; omega))).symm
  · unfold laneByte
    by_cases hl : q / 8 < l1
    · rw [hz _ (by (clear * - hq; omega)) hl, byteW_zero, padAt_mid (by (clear * - hL hq; omega)) (by (clear * - hL hl01 hblk hL0 hq hl; omega))]
    · rw [show q / 8 = l1 by (clear * - hL hl01 hblk hL0 h1 h2 hq hl; omega), htop, byteW_top (Nat.mod_lt _ (by norm_num))]
      split_ifs with h7
      · exact (padAt_end (by (clear * - hL hblk h2 hq hl h7; omega)) (by (clear * - hblk h2 hl h7; omega))).symm
      · exact (padAt_mid (by (clear * - hL hq; omega)) (by (clear * - h7; omega))).symm

/-- **`wotsStep`'s lanes** (`tagWots ‖ enc64 j ‖ i ‖ s ‖ x ‖ pad`, 43 bytes): the index `j < 2^16`
moved by one byte, the constants `i`, `s` at bytes 9 and 10, the four lanes of `x` moved by three
bytes, the padding. Conclusions: exactly the hypotheses of `wotsStep_block`. -/
theorem wotsStep_lanes (jw : UInt64) (hj : jw.toNat < 2 ^ 16) (i s : ℕ) (hi : i < 256)
    (hs : s < 256) (x lane : ℕ → UInt64)
    (h0 : lane 0 = (jw <<< (8 : ℕ).toUInt64) ^^^ 0x57)
    (h1 : lane 1 = ((i.toUInt64 <<< (8 : ℕ).toUInt64) ^^^ (s.toUInt64 <<< (16 : ℕ).toUInt64)) ^^^
      (x 0 <<< (24 : ℕ).toUInt64))
    (hx : ∀ k, 1 ≤ k → k < 4 → lane (k + 1) = (x (k - 1) >>> (40 : ℕ).toUInt64) ^^^ (x k <<< (24 : ℕ).toUInt64))
    (h5 : lane 5 = (x 3 >>> (40 : ℕ).toUInt64) ^^^ 0x1000000)
    (hz : ∀ l, 6 ≤ l → l < 16 → lane l = 0) (h16 : lane 16 = 0x8000000000000000) :
    laneByte lane 0 = tagWots ∧ (∀ k < 8, laneByte lane (1 + k) = (jw.toNat / 256 ^ k).toUInt8) ∧
      laneByte lane 9 = i.toUInt8 ∧ laneByte lane 10 = s.toUInt8 ∧
      (∀ k (hk : k < 32), laneByte lane (11 + k) = (digOfW x)[k]) ∧
      (∀ q, 43 ≤ q → q < rate → laneByte lane q = padAt 43 q) := by
  have hrate : rate = 136 := rfl
  obtain ⟨W, hWx, hW4⟩ : ∃ W : ℕ → UInt64, (∀ j < 4, W j = x j) ∧ W 4 = 1 :=
    ⟨fun j => if j < 4 then x j else 1, fun j hj => by simp [hj], rfl⟩
  have hiN : i.toUInt64.toNat = i := by simp; (clear * - hi; omega)
  have hsN : s.toUInt64.toNat = s := by simp; (clear * - hs; omega)
  have hi0 : ∀ t, 1 ≤ t → t < 8 → byteW i.toUInt64 t = 0 := fun t h1 h2 =>
    byteW_small _ (n := 1) h2 (by (clear * - hi hiN; omega)) h1
  have hs0 : ∀ t, 1 ≤ t → t < 8 → byteW s.toUInt64 t = 0 := fun t h1 h2 =>
    byteW_small _ (n := 1) h2 (by (clear * - hs hsN; omega)) h1
  have hc : ∀ t < 8, byteW ((i.toUInt64 <<< (8 : ℕ).toUInt64) ^^^ (s.toUInt64 <<< (16 : ℕ).toUInt64)) t
      = (if 1 ≤ t then byteW i.toUInt64 (t - 1) else 0) ^^^
        (if 2 ≤ t then byteW s.toUInt64 (t - 2) else 0) := fun t ht => by
    rw [byteW_xor _ _ ht]
    exact congrArg₂ _ (byteW_shl8 _ (s := 1) (by norm_num) ht) (byteW_shl8 _ (s := 2) (by norm_num) ht)
  have hb0 : ∀ t < 8, byteW (lane 0) t =
      (if 1 ≤ t then byteW jw (t - 1) else 0) ^^^ byteW (0x57 : UInt64) t := fun t ht => by
    rw [h0, byteW_xor _ _ ht]
    exact congrArg (· ^^^ _) (byteW_shl8 _ (s := 1) (by norm_num) ht)
  have hb1 : ∀ t < 8, byteW (lane 1) t =
      ((if 1 ≤ t then byteW i.toUInt64 (t - 1) else 0) ^^^
        (if 2 ≤ t then byteW s.toUInt64 (t - 2) else 0)) ^^^
        (if 3 ≤ t then byteW (x 0) (t - 3) else 0) := fun t ht => by
    rw [h1, byteW_xor _ _ ht, hc t ht]
    exact congrArg (_ ^^^ ·) (byteW_shl8 _ (s := 3) (by norm_num) ht)
  have hS : ∀ k, 3 + k < 40 → laneByte lane (8 + (3 + k)) = laneByte W k := fun k hk => by
    rw [laneByte_add8]
    refine stream_byte (by norm_num) (by norm_num) W (fun l => lane (l + 1))
      ((i.toUInt64 <<< (8 : ℕ).toUInt64) ^^^ (s.toUInt64 <<< (16 : ℕ).toUInt64)) 4
      (by show lane 1 = _; rw [h1, hWx 0 (by norm_num)]) (fun t h1 h2 => ?_) (fun l h1 h2 => ?_) hk
    · rw [hc t h2]
      simp only [show 1 ≤ t by (clear * - h1 h2; omega), show 2 ≤ t by (clear * - h1 h2; omega), ↓reduceIte, hi0 (t - 1) (by (clear * - h1 h2; omega)) (by (clear * - h1 h2; omega)),
        hs0 (t - 2) (by (clear * - h1 h2; omega)) (by (clear * - h1 h2; omega)), UInt8.xor_zero]
    · show lane (l + 1) = _
      rcases Nat.lt_or_ge l 4 with h4 | h4
      · rw [hx l h1 h4, hWx _ (by (clear * - h1 h2 h4; omega)), hWx _ h4]
      · obtain rfl : l = 4 := by (clear * - h1 h2 h4; omega)
        rw [show (4 : ℕ) - 1 = 3 from rfl, h5, hWx 3 (by norm_num), hW4]; rfl
  refine ⟨?_, fun k hk => ?_, ?_, ?_, fun k hk => ?_, fun q hq1 hq2 => ?_⟩
  · show byteW (lane 0) 0 = _
    rw [hb0 0 (by norm_num)]; simp [tagWots]; decide
  · rcases Nat.lt_or_ge k 7 with h7 | h7
    · rw [show 1 + k = 8 * 0 + (1 + k) by (clear * -; omega), laneByte_8 _ _ (by (clear * - hk h7; omega)), hb0 _ (by (clear * - hk h7; omega)),
        byteW_small (0x57 : UInt64) (n := 1) (by (clear * - hk h7; omega)) (by decide) (by (clear * - hk h7; omega))]
      simp only [show 1 ≤ 1 + k by (clear * - hk h7; omega), ↓reduceIte, UInt8.xor_zero, Nat.add_sub_cancel_left]
      exact byteW_toNat _ (by omega)
    · obtain rfl : k = 7 := by (clear * - hk h7; omega)
      rw [Nat.div_eq_of_lt (by (clear * - hj; omega))]
      show byteW (lane 1) 0 = _
      rw [hb1 0 (by norm_num)]; simp
  · show byteW (lane 1) 1 = _
    rw [hb1 1 (by norm_num), byteW_toNat i.toUInt64 (k := 1 - 1) (by norm_num), hiN]
    simp
  · show byteW (lane 1) 2 = _
    rw [hb1 2 (by norm_num), hi0 (2 - 1) (by norm_num) (by norm_num),
      byteW_toNat s.toUInt64 (k := 2 - 2) (by norm_num), hsN]
    simp
  · rw [show 11 + k = 8 + (3 + k) by (clear * -; omega), hS k (by (clear * - hk; omega)), digOfW_get x hk]
    unfold laneByte; rw [hWx _ (by (clear * - hk; omega))]
  · refine pad_all lane (l0 := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun q h1 h2 => ?_) hz h16 q hq1 (by (clear * - hrate hq1 hq2; omega))
    rw [show q = 8 + (3 + (q - 11)) by (clear * - h1 h2; omega), hS _ (by (clear * - h1 h2; omega))]
    unfold laneByte
    rw [show (q - 11) / 8 = 4 by (clear * - h1 h2; omega), hW4, byteW_one (Nat.mod_lt _ (by norm_num))]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **Two digests after a tag** (65 bytes: `sigNode`, `nodeStmt`): conclusions are the hypotheses
of `two_block`. -/
theorem two_lanes (tag : UInt8) (a b lane : ℕ → UInt64)
    (h0 : lane 0 = (a 0 <<< (8 : ℕ).toUInt64) ^^^ tag.toUInt64)
    (ha : ∀ k, 1 ≤ k → k < 4 → lane k = (a (k - 1) >>> (56 : ℕ).toUInt64) ^^^ (a k <<< (8 : ℕ).toUInt64))
    (h4 : lane 4 = (a 3 >>> (56 : ℕ).toUInt64) ^^^ (b 0 <<< (8 : ℕ).toUInt64))
    (hb : ∀ k, 1 ≤ k → k < 4 →
      lane (4 + k) = (b (k - 1) >>> (56 : ℕ).toUInt64) ^^^ (b k <<< (8 : ℕ).toUInt64))
    (h8 : lane 8 = (b 3 >>> (56 : ℕ).toUInt64) ^^^ 0x100)
    (hz : ∀ l, 9 ≤ l → l < 16 → lane l = 0) (h16 : lane 16 = 0x8000000000000000) :
    laneByte lane 0 = tag ∧ (∀ k (hk : k < 32), laneByte lane (1 + k) = (digOfW a)[k]) ∧
      (∀ k (hk : k < 32), laneByte lane (33 + k) = (digOfW b)[k]) ∧
      (∀ q, 65 ≤ q → q < rate → laneByte lane q = padAt 65 q) := by
  have hrate : rate = 136 := rfl
  obtain ⟨W, hWa, hWb, hW8⟩ : ∃ W : ℕ → UInt64, (∀ j < 4, W j = a j) ∧
      (∀ j, 4 ≤ j → j < 8 → W j = b (j - 4)) ∧ W 8 = 1 :=
    ⟨fun j => if j < 4 then a j else if j < 8 then b (j - 4) else 1,
      fun j hj => by simp [hj], fun j h1 h2 => by simp [h2, show ¬ j < 4 by (clear * - h1 h2; omega)], rfl⟩
  have hc : ∀ t, 1 ≤ t → t < 8 → byteW tag.toUInt64 t = 0 := fun t h1 h2 =>
    byteW_small _ (n := 1) h2 (by have := tag.toNat_lt; simp; omega) h1
  have hS : ∀ k, 1 + k < 72 → laneByte lane (1 + k) = laneByte W k := fun k hk => by
    refine stream_byte (by norm_num) (by norm_num) W lane tag.toUInt64 8
      (by rw [h0, hWa 0 (by norm_num), UInt64.xor_comm]) hc (fun l h1 h2 => ?_) hk
    rcases (show l < 4 ∨ l = 4 ∨ (4 < l ∧ l < 8) ∨ l = 8 by (clear * - h1 h2; omega)) with h | h | h | h
    · rw [ha l h1 h, hWa _ (by (clear * - h1 h2 h; omega)), hWa _ h]
    · subst h
      rw [show (4 : ℕ) - 1 = 3 from rfl, h4, hWa 3 (by norm_num), hWb 4 (by norm_num) (by norm_num)]
    · have := hb (l - 4) (by (clear * - h1 h2 h; omega)) (by (clear * - h1 h2 h; omega))
      rw [show 4 + (l - 4) = l by (clear * - h1 h2 h; omega)] at this
      rw [this, hWb _ (by (clear * - h1 h2 h; omega)) (by (clear * - h1 h2 h; omega)), hWb _ (by (clear * - h1 h2 h; omega)) (by (clear * - h1 h2 h; omega)),
        show l - 1 - 4 = l - 4 - 1 by (clear * - h1 h2 h; omega)]
    · subst h
      rw [show (8 : ℕ) - 1 = 7 from rfl, h8, hWb 7 (by norm_num) (by norm_num), hW8]; rfl
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, fun q hq1 hq2 => ?_⟩
  · show byteW (lane 0) 0 = _
    rw [h0, byteW_xor _ _ (by norm_num), show (8 : ℕ) = 8 * 1 from rfl,
      byteW_shl8 _ (by norm_num) (by norm_num), byteW_toNat tag.toUInt64 (k := 0) (by norm_num)]
    simp
  · rw [hS k (by (clear * - hk; omega)), digOfW_get a hk]
    unfold laneByte; rw [hWa _ (by (clear * - hk; omega))]
  · rw [show 33 + k = 1 + (32 + k) by (clear * -; omega), hS _ (by (clear * - hk; omega)), digOfW_get b hk]
    unfold laneByte
    rw [hWb _ (by (clear * - hk; omega)) (by (clear * - hk; omega)), show (32 + k) / 8 - 4 = k / 8 by (clear * - hk; omega),
      show (32 + k) % 8 = k % 8 by (clear * -; omega)]
  · refine pad_all lane (l0 := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun q h1 h2 => ?_) hz h16 q hq1 (by (clear * - hrate hq1 hq2; omega))
    rw [show q = 1 + (q - 1) by (clear * - h1 h2; omega), hS _ (by (clear * - h1 h2; omega))]
    unfold laneByte
    rw [show (q - 1) / 8 = 8 by (clear * - h1 h2; omega), hW8, byteW_one (Nat.mod_lt _ (by norm_num))]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **`leafStmt`'s lanes** (`tagLeaf ‖ h ‖ enc64 n ‖ pad`, 41 bytes): conclusions are the
hypotheses of `leafStmt_block`. -/
theorem leafStmt_lanes (h : ℕ → UInt64) (nw : UInt64) (lane : ℕ → UInt64)
    (h0 : lane 0 = (h 0 <<< (8 : ℕ).toUInt64) ^^^ 0x4C)
    (hh : ∀ k, 1 ≤ k → k < 4 → lane k = (h (k - 1) >>> (56 : ℕ).toUInt64) ^^^ (h k <<< (8 : ℕ).toUInt64))
    (h4 : lane 4 = (h 3 >>> (56 : ℕ).toUInt64) ^^^ (nw <<< (8 : ℕ).toUInt64))
    (h5 : lane 5 = (nw >>> (56 : ℕ).toUInt64) ^^^ 0x100)
    (hz : ∀ l, 6 ≤ l → l < 16 → lane l = 0) (h16 : lane 16 = 0x8000000000000000) :
    laneByte lane 0 = tagLeaf ∧ (∀ k (hk : k < 32), laneByte lane (1 + k) = (digOfW h)[k]) ∧
      (∀ k < 8, laneByte lane (33 + k) = (nw.toNat / 256 ^ k).toUInt8) ∧
      (∀ q, 41 ≤ q → q < rate → laneByte lane q = padAt 41 q) := by
  have hrate : rate = 136 := rfl
  obtain ⟨W, hWh, hW4, hW5⟩ : ∃ W : ℕ → UInt64, (∀ j < 4, W j = h j) ∧ W 4 = nw ∧ W 5 = 1 :=
    ⟨fun j => if j < 4 then h j else if j = 4 then nw else 1, fun j hj => by simp [hj], rfl, rfl⟩
  have hc : ∀ t, 1 ≤ t → t < 8 → byteW (0x4C : UInt64) t = 0 := fun t h1 h2 =>
    byteW_small _ (n := 1) h2 (by decide) h1
  have hS : ∀ k, 1 + k < 48 → laneByte lane (1 + k) = laneByte W k := fun k hk => by
    refine stream_byte (by norm_num) (by norm_num) W lane 0x4C 5
      (by rw [h0, hWh 0 (by norm_num), UInt64.xor_comm]) hc (fun l h1 h2 => ?_) hk
    rcases (show l < 4 ∨ l = 4 ∨ l = 5 by (clear * - h1 h2; omega)) with hl | hl | hl
    · rw [hh l h1 hl, hWh _ (by (clear * - h1 h2 hl; omega)), hWh _ hl]
    · subst hl
      rw [show (4 : ℕ) - 1 = 3 from rfl, h4, hWh 3 (by norm_num), hW4]
    · subst hl
      rw [show (5 : ℕ) - 1 = 4 from rfl, h5, hW4, hW5]; rfl
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, fun q hq1 hq2 => ?_⟩
  · show byteW (lane 0) 0 = _
    rw [h0, byteW_xor _ _ (by norm_num), show (8 : ℕ) = 8 * 1 from rfl,
      byteW_shl8 _ (by norm_num) (by norm_num)]
    simp [tagLeaf]; decide
  · rw [hS k (by (clear * - hk; omega)), digOfW_get h hk]
    unfold laneByte; rw [hWh _ (by (clear * - hk; omega))]
  · rw [show 33 + k = 1 + (32 + k) by (clear * -; omega), hS _ (by (clear * - hk; omega))]
    unfold laneByte
    rw [show (32 + k) / 8 = 4 by (clear * - hk; omega), hW4, show (32 + k) % 8 = k by (clear * - hk; omega), byteW_toNat _ hk]
  · refine pad_all lane (l0 := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun q h1 h2 => ?_) hz h16 q hq1 (by (clear * - hrate hq1 hq2; omega))
    rw [show q = 1 + (q - 1) by (clear * - h1 h2; omega), hS _ (by (clear * - h1 h2; omega))]
    unfold laneByte
    rw [show (q - 1) / 8 = 5 by (clear * - h1 h2; omega), hW5, byteW_one (Nat.mod_lt _ (by norm_num))]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **The WOTS key leaf's lanes** (`tagWotsLeaf ‖ enc64 j ‖ end₀ ‖ … ‖ end₁₃₂ ‖ pad`, 4,265 bytes,
544 lanes = 32 blocks): the index `j < 2^16` and the 532 end lanes `E` moved by one byte. The
blocked byte map `m u q = laneByte lane (136 u + q)` meets the hypotheses of `wotsLeaf_bytes` and
`PadOk`. -/
theorem wotsLeaf_lanes (jw : UInt64) (hj : jw.toNat < 2 ^ 16) (E lane : ℕ → UInt64)
    (h0 : lane 0 = (jw <<< (8 : ℕ).toUInt64) ^^^ 0x4B) (h1 : lane 1 = E 0 <<< (8 : ℕ).toUInt64)
    (hE : ∀ m, 2 ≤ m → m ≤ 532 →
      lane m = (E (m - 2) >>> (56 : ℕ).toUInt64) ^^^ (E (m - 1) <<< (8 : ℕ).toUInt64))
    (h533 : lane 533 = (E 531 >>> (56 : ℕ).toUInt64) ^^^ 0x100)
    (hz : ∀ l, 534 ≤ l → l < 543 → lane l = 0) (h543 : lane 543 = 0x8000000000000000) :
    let mb : ℕ → ℕ → UInt8 := fun u q => laneByte lane (rate * u + q)
    mb 0 0 = tagWotsLeaf ∧
      (∀ k < 8, mb ((1 + k) / rate) ((1 + k) % rate) = (jw.toNat / 256 ^ k).toUInt8) ∧
      (∀ i < 133, ∀ k < 32, mb ((9 + 32 * i + k) / rate) ((9 + 32 * i + k) % rate) =
        byteW (E (4 * i + k / 8)) (k % 8)) ∧
      PadOk mb 4265 := by
  have hrate : rate = 136 := rfl
  intro mb
  have hmb : ∀ p, mb (p / rate) (p % rate) = laneByte lane p := fun p => by
    show laneByte lane (rate * (p / rate) + p % rate) = _
    rw [Nat.div_add_mod]
  obtain ⟨W, hW0, hWE, hW533⟩ : ∃ W : ℕ → UInt64, W 0 = jw ∧
      (∀ j, 1 ≤ j → j ≤ 532 → W j = E (j - 1)) ∧ W 533 = 1 :=
    ⟨fun j => if j = 0 then jw else if j ≤ 532 then E (j - 1) else 1, rfl,
      fun j h1 h2 => by simp [h2, show j ≠ 0 by (clear * - h1 h2; omega)], rfl⟩
  have hjs : jw >>> (56 : ℕ).toUInt64 = 0 := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.toNat_zero]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hj (by simp))
  have hc : ∀ t, 1 ≤ t → t < 8 → byteW (0x4B : UInt64) t = 0 := fun t h1 h2 =>
    byteW_small _ (n := 1) h2 (by decide) h1
  have hS : ∀ k, 1 + k < 8 * 534 → laneByte lane (1 + k) = laneByte W k := fun k hk => by
    refine stream_byte (by norm_num) (by norm_num) W lane 0x4B 533
      (by rw [h0, hW0, UInt64.xor_comm]) hc (fun l hl1 hl2 => ?_) hk
    rcases (show l = 1 ∨ (2 ≤ l ∧ l ≤ 532) ∨ l = 533 by (clear * - hl1 hl2; omega)) with hl | hl | hl
    · subst hl
      rw [show (1 : ℕ) - 1 = 0 from rfl, h1, hW0, hWE 1 (by norm_num) (by norm_num)]
      show _ = (jw >>> (56 : ℕ).toUInt64) ^^^ _
      rw [hjs, UInt64.zero_xor]
    · rw [hE l hl.1 hl.2, hWE _ (by (clear * - hl1 hl2 hl; omega)) (by (clear * - hl1 hl2 hl; omega)), hWE _ (by omega) (by (clear * - hl1 hl2 hl; omega)),
        show l - 1 - 1 = l - 2 by (clear * - hl1 hl2 hl; omega)]
    · subst hl
      rw [show (533 : ℕ) - 1 = 532 from rfl, h533, hWE 532 (by norm_num) (by norm_num), hW533]; rfl
  refine ⟨?_, fun k hk => ?_, fun i hi k hk => ?_, fun p hp1 hp2 => ?_⟩
  · show laneByte lane (rate * 0 + 0) = _
    show byteW (lane 0) 0 = _
    rw [h0, byteW_xor _ _ (by norm_num), show (8 : ℕ) = 8 * 1 from rfl,
      byteW_shl8 _ (by norm_num) (by norm_num)]
    simp [tagWotsLeaf]; decide
  · rw [hmb, hS k (by (clear * - hk; omega))]
    unfold laneByte
    rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, hW0, byteW_toNat _ hk]
  · rw [hmb, show 9 + 32 * i + k = 1 + (8 + 32 * i + k) by (clear * -; omega), hS _ (by (clear * - hi hk; omega))]
    unfold laneByte
    rw [hWE _ (by (clear * - hi hk; omega)) (by (clear * - hi hk; omega)), show (8 + 32 * i + k) / 8 - 1 = 4 * i + k / 8 by (clear * - hi hk; omega),
      show (8 + 32 * i + k) % 8 = k % 8 by (clear * -; omega)]
  · have hn : rate * nBlk 4265 = 4352 := by decide
    rw [hmb]
    refine pad_all lane (l0 := 534) (l1 := 543) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun q h1 h2 => ?_) hz h543 p hp1 (by (clear * - hp2 hn; omega))
    rw [show q = 1 + (q - 1) by (clear * - h1 h2; omega), hS _ (by (clear * - h1 h2; omega))]
    unfold laneByte
    rw [show (q - 1) / 8 = 533 by (clear * - h1 h2; omega), hW533, byteW_one (Nat.mod_lt _ (by norm_num))]
    split_ifs <;> first | rfl | (exfalso; omega)

end Lvm.Wots
end
-- ===== end of `LvmWotsMsg` =====

/-!
# `Q_sig`'s soundness: the hypotheses and conclusions (BLUEPRINT §4.6, §11 A2, A3)

New for lvm (WP-12). The theorem WP-14 consumes:

**`qsig_sound`**: in every memory `M` where `Q_sig`'s rows and assertions hold with the node flag
`1`, given
* `SigKS` — the `KS` rows of the signature schedule: each hash's message lanes are `Q_sig`'s cells
  `xcell o r l` (row `r`, lane `l`; the sponge's byte `q` is byte `q mod 8` of lane `q / 8`), its
  block is a `BlockPerm` from the zero state (the key leaf: 32 linked blocks), and its digest
  cells (`ys`, `yc`, `yls`, `yns`) are the output's first 32 bytes. This is the per-row form of
  WP-8's sponge table (`LvmKSponge`, K2-LS); WP-8's `LvmSpongeTable` turns the KS table relation
  into it;
* `SigBits` — the `BITS` outputs: each output cell is its `BOut` word function of the cell the row
  reads (`LvmBits.row_sound` gives this from a `BITS` row's constraints, the bus gives the read);
* powers of `x` injective below `2^10` (from `GInj`, which `loopir_sound` assumes anyway),

the child's signature `σ'` (`sigAt' M.k I.sg`) on the message digest `m` (`digAt M.k I.md`, which is
`traceDigest tr'` by the KS trace rows) passes the contract's `SigOk` under `vk`, and the child's
header (stream lanes from `I.hd`) passes the executable checks of `V_S`'s parse step (`ChildOk`):
`b' ∈ {0,1}`, `vk' = vk`, `1 ≤ n' ≤ 2^20`, `b' = 0 ⇒ c_L' = 0 ∧ σ_leaf' = 0`,
`b' = 1 ⇒ σ_leaf' = σ_leaf` (A2), and `c_L = leafStmt h' n'` (`b' = 0`) or
`nodeStmt c_L' (leafStmt h' n')` (`b' = 1`).
-/

set_option autoImplicit false

namespace Lvm.QSig

open RecursionFast RecursionFast.Keccak Lvm Lvm.Loop Lvm.Loop.Build Lvm.Bits Lvm.KSponge Lvm.Wots

/-! ## Reading digests, signatures and cells -/

/-- The digest whose four lanes are the `K` cells `a … a + 3`. -/
def digAt (v : Nat → FK) (a : Nat) : Digest := digOfW fun l => (v (a + l)).val

/-- The signature whose lanes are the `K` cells from `a`: `idx`, 133 chain values, 16 siblings
(BLUEPRINT §2.1's `σ` layout). -/
def sigAt' (v : Nat → FK) (a : Nat) : Sig :=
  ⟨(v a).val.toNat, (List.range wotsLen).map fun i => digAt v (a + 1 + 4 * i),
    (List.range sigHeight).map fun t => digAt v (a + 533 + 4 * t)⟩

/-- Chain `i`'s template row `t` (message chains `i < 128`, checksum chains `128 … 132`). -/
def chainCell (o : SigOut) (i t : Nat) : Nat :=
  if i < 128 then (o.cm.cell t i).n else ((o.cc.getD (i - 128) dLoop).cell t 0).n

/-- The input of chain `i`'s step `s + 1`, lane `l`: the signed value, then the muxed cells. -/
def xin (I : SigIn) (o : SigOut) (i s l : Nat) : Nat :=
  if s = 0 then I.sg + 1 + 4 * i + l else chainCell o i (8 * s + l)

/-- Chain `i`'s end, lane `l`. -/
def endc (o : SigOut) (i l : Nat) : Nat := chainCell o i (24 + l)

/-- Lane `m < 544` of the key leaf's message. -/
def leafLane (o : SigOut) (m : Nat) : Nat :=
  if m < 2 then (o.msg.la.cell m 0).n
  else if m < 514 then (o.msg.lb.cell 0 (m - 2)).n else (o.msg.lc.cell (m - 514) 0).n

/-- **Lane `l` of `KS` row `r`'s message** (`r < 449`: 399 chain steps, 32 leaf blocks, 16 path
nodes, `leafStmt`, `nodeStmt`). -/
def xcell (o : SigOut) (r l : Nat) : Nat :=
  if r < 384 then (o.msg.xm.cell (17 * (r % 3) + l) (r / 3)).n
  else if r < 399 then ((o.msg.xc.getD ((r - 384) / 3) dLoop).cell (17 * ((r - 384) % 3) + l) 0).n
  else if r < 431 then leafLane o (17 * (r - 399) + l)
  else if r < 447 then (o.msg.xp.cell l (r - 431)).n
  else if r = 447 then (o.msg.xls.cell l 0).n else (o.msg.xns.cell l 0).n

/-- The words of the cells `f l`. -/
def lanesW (v : Nat → FK) (f : Nat → Nat) : Nat → UInt64 := fun l => (v (f l)).val

/-! ## The hypotheses -/

/-- A one-block hash row: its message lanes `x`, its digest cells `y`. -/
def OneHash (v : Nat → FK) (x : Nat → Nat) (y : Nat) : Prop :=
  ∃ s, BlockPerm (xorMsg zeroSt (laneByte (lanesW v x))) s ∧ digAt v y = stDigest s

/-- **The `KS` rows of the signature schedule** (WP-8's sponge table, per row). -/
structure SigKS (I : SigIn) (o : SigOut) (v : Nat → FK) : Prop where
  step : ∀ r < 399, OneHash v (xcell o r) (I.ys + 4 * r)
  leaf : ∃ sIn sOut : Nat → State, sIn 0 = zeroSt ∧
    (∀ u < 32, BlockPerm (xorMsg (sIn u) (laneByte (lanesW v (xcell o (399 + u))))) (sOut u)) ∧
    (∀ u, u + 1 < 32 → sIn (u + 1) = sOut u) ∧ digAt v I.yc = stDigest (sOut 31)
  path : ∀ t < 16, OneHash v (xcell o (431 + t)) (I.yc + 4 * (t + 1))
  ls : OneHash v (xcell o 447) I.yls
  ns : OneHash v (xcell o 448) I.yns

/-- A `BITS` output: cell `c` is the word function `b` of cell `w`. -/
def Out1 (v : Nat → FK) (w : Nat) (b : BOut) (c : Nat) : Prop := v c = w64 (b.word (v w).val)

/-- **The `BITS` outputs `Q_sig` reads** (rows: `σ'.idx`; the message digest's 256 bits; the ten
checksum bits of a free word; every chain step input (`shl 24`/`shr 40`); every chain end, path
node half, `h'`, `c_L'`, `leafStmt` lane (`shl 8`/`shr 56`); `n'`'s parts, bits and range fields). -/
structure SigBits (I : SigIn) (o : SigOut) (v : Nat → FK) : Prop where
  idx_lo : Out1 v I.sg (.shl 8) I.bi
  idx_bit : ∀ z < 16, Out1 v I.sg (.bit z) (I.bi + 1 + z)
  idx_hi : Out1 v I.sg (.shr 16) (I.bi + 17)
  md : ∀ q < 256, Out1 v (I.md + q / 64) (.bit (q % 64)) (I.bd + q)
  cs : ∃ w : UInt64, ∀ k < 10, v (I.bc + k) = w64 ((BOut.bit k).word w)
  x : ∀ i < 133, ∀ s < 3, ∀ l < 4,
    Out1 v (xin I o i s l) (.shl 24) (I.bx + 2 * (4 * (3 * i + s) + l)) ∧
      Out1 v (xin I o i s l) (.shr 40) (I.bx + 2 * (4 * (3 * i + s) + l) + 1)
  e : ∀ i < 133, ∀ l < 4, Out1 v (endc o i l) (.shl 8) (I.be + 2 * (4 * i + l)) ∧
    Out1 v (endc o i l) (.shr 56) (I.be + 2 * (4 * i + l) + 1)
  p : ∀ t < 16, ∀ u < 2, ∀ l < 4,
    Out1 v (o.pa.cell (4 + 4 * u + l) t).n (.shl 8) (I.bp + 2 * (8 * t + 4 * u + l)) ∧
      Out1 v (o.pa.cell (4 + 4 * u + l) t).n (.shr 56) (I.bp + 2 * (8 * t + 4 * u + l) + 1)
  h : ∀ l < 4, Out1 v (I.hd + 14 + l) (.shl 8) (I.bh + 2 * l) ∧
    Out1 v (I.hd + 14 + l) (.shr 56) (I.bh + 2 * l + 1)
  n_lo : Out1 v (I.hd + 13) (.shl 8) I.bn
  n_hi : Out1 v (I.hd + 13) (.shr 56) (I.bn + 1)
  n_bit : ∀ z ≤ I.ln, Out1 v (I.hd + 13) (.bit z) (I.bn + 2 + z)
  n_top : Out1 v (I.hd + 13) (.shr (I.ln + 1)) (I.bn + 2 + I.ln + 1)
  n_low : Out1 v (I.hd + 13) (.shl (64 - I.ln)) (I.bn + 2 + I.ln + 2)
  cl : ∀ l < 4, Out1 v (I.hd + 5 + l) (.shl 8) (I.bcl + 2 * l) ∧
    Out1 v (I.hd + 5 + l) (.shr 56) (I.bcl + 2 * l + 1)
  ls : ∀ l < 4, Out1 v (I.yls + l) (.shl 8) (I.bls + 2 * l) ∧
    Out1 v (I.yls + l) (.shr 56) (I.bls + 2 * l + 1)

/-- The all-zero digest. -/
def zeroDig : Digest := Vector.replicate 32 0

/-- **The child's header passes `V_S`'s executable checks** (BLUEPRINT §11 A2, A3; WP-11a `parseOk`):
the stream lanes from `I.hd` are `b'`, `vk'` (4), `c_L'` (4), `s'` (4), `n'`, `h'` (4), `σ_leaf'`
(597); `I.vk`, `I.cL`, `I.sl` are the current proof's `vk`, `c_L`, `σ_leaf`. -/
def ChildOk (I : SigIn) (v : Nat → FK) : Prop :=
  let b := (v I.hd).val.toNat
  let n := (v (I.hd + 13)).val.toNat
  (b = 0 ∨ b = 1) ∧ digAt v (I.hd + 1) = digAt v I.vk ∧ 1 ≤ n ∧ n ≤ 2 ^ I.ln ∧
    (b = 0 → digAt v (I.hd + 5) = zeroDig ∧ ∀ k < 597, v (I.hd + 18 + k) = 0) ∧
    (b = 1 → ∀ k < 597, v (I.hd + 18 + k) = v (I.sl + k)) ∧
    digAt v I.cL = (if b = 0 then leafStmt (digAt v (I.hd + 14)) n
      else nodeStmt (digAt v (I.hd + 5)) (leafStmt (digAt v (I.hd + 14)) n))

end Lvm.QSig
end BroadLvmQSigDefs

section BroadLvmQSigSound
-- ===== merged from `LvmQSigChild` (GOLF module merge: `LvmQSigChild.lean` is now a stub importing `LvmQSigSound`) =====
section

/-!
# `Q_sig`: the child's header checks (`ChildOk`)

New for lvm (WP-12). See `LvmQSigDefs` for the hypotheses.
-/

set_option autoImplicit false

namespace Lvm.QSig

open RecursionFast RecursionFast.Keccak Lvm Lvm.Loop Lvm.Loop.Build Lvm.Bits Lvm.KSponge Lvm.Wots

/-! ## Helpers -/

theorem out1_val {v : Nat → FK} {w : Nat} {b : BOut} {c : Nat} (h : Out1 v w b c) :
    (v c).val = b.word (v w).val := by rw [h]

theorem digAt_congr {v : Nat → FK} {a b : Nat} (h : ∀ l < 4, v (a + l) = v (b + l)) :
    digAt v a = digAt v b := by
  unfold digAt digOfW
  congr 1; funext k
  dsimp only
  rw [h (k.val / 8) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - k; omega)))]

theorem digAt_zero {v : Nat → FK} {a : Nat} (h : ∀ l < 4, v (a + l) = 0) : digAt v a = zeroDig := by
  apply Vector.ext; intro k hk
  rw [digAt, digOfW_get _ hk, h _ (by (clear * - hk; omega))]
  simp only [zeroDig, Vector.getElem_replicate]
  exact byteW_zero _

theorem ov_oS_nil (M : Mem) (o : LoopOut) (hd : o.dims = []) (n s : Nat) :
    ov M o 0 (oS n s) = M.k n := by
  simp [ov, Opd.resolve, Addr.at, dot, hd, unflat]

theorem w64_inj {a b : UInt64} (h : w64 a = w64 b) : a = b := congrArg FK.val h

/-- `n'`'s range from its `BITS` fields (WP-11b-QL: for any bound `2^ln`, `1 ≤ ln ≤ 62`). -/
theorem n_range (w : UInt64) (ln : Nat) (hln : 1 ≤ ln ∧ ln ≤ 62) (htop : w >>> (ln + 1 : Nat).toUInt64 = 0)
    (hmul : w64 ((w >>> (ln : Nat).toUInt64) &&& 1) * w64 (w <<< (64 - ln : Nat).toUInt64) = 0)
    (hz : ∃ z ≤ ln, (w >>> z.toUInt64) &&& 1 = 1) : 1 ≤ w.toNat ∧ w.toNat ≤ 2 ^ ln := by
  have hs : ∀ n, n < 64 → (n.toUInt64).toNat % 64 = n := fun n hn => by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; (clear * - hz hn; omega)
  have t1 := congrArg UInt64.toNat htop
  rw [UInt64.toNat_shiftRight, hs _ (by (clear * - hln hz; omega)), Nat.shiftRight_eq_div_pow] at t1
  have hlt : w.toNat < 2 ^ (ln + 1) := by
    rw [UInt64.toNat_zero, Nat.div_eq_zero_iff] at t1
    rcases t1 with h | h
    · exact absurd h (Nat.two_pow_pos _).ne'
    · exact h
  obtain ⟨z, hzl, hz⟩ := hz
  have t2 := congrArg UInt64.toNat hz
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hs _ (by (clear * - hln hzl; omega)), Nat.shiftRight_eq_div_pow] at t2
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos w.toNat with h0 | h0
    · rw [h0, Nat.zero_div] at t2; simp at t2
    · exact h0
  have hp : 2 ^ (ln + 1) = 2 * 2 ^ ln := by rw [Nat.pow_succ, Nat.mul_comm]
  rcases mul_eq_zero.mp hmul with h | h
  · have t3 := congrArg UInt64.toNat (w64_inj (b := 0) h)
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hs _ (by (clear * - hln; omega)), Nat.shiftRight_eq_div_pow] at t3
    have t3' : (w.toNat / 2 ^ ln) % 2 = 0 := by simpa [Nat.and_one_is_mod] using t3
    have h2 : w.toNat / 2 ^ ln < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; (clear * - hlt; omega)
    have : w.toNat / 2 ^ ln = 0 := by
      generalize w.toNat / 2 ^ ln = d at t3' h2 ⊢; (clear * - t3' h2; omega)
    rw [Nat.div_eq_zero_iff] at this
    rcases this with h | h
    · exact absurd h (Nat.two_pow_pos _).ne'
    · (clear * - h; omega)
  · have t3 := congrArg UInt64.toNat (w64_inj (b := 0) h)
    rw [UInt64.toNat_shiftLeft, hs _ (by (clear * - hln; omega)), Nat.shiftLeft_eq, UInt64.toNat_zero] at t3
    have hd : 2 ^ ln * 2 ^ (64 - ln) ∣ w.toNat * 2 ^ (64 - ln) := by
      rw [← Nat.pow_add, show ln + (64 - ln) = 64 by (clear * - hln; omega)]
      exact Nat.dvd_of_mod_eq_zero (by simpa using t3)
    obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos _) hd
    have : c < 2 := by
      by_contra hc2
      have : 2 ^ ln * 2 ≤ 2 ^ ln * c := Nat.mul_le_mul_left _ (by (clear * - hc2; omega))
      (clear * - hlt hc this; omega)
    rcases (show c = 0 ∨ c = 1 by (clear * - this; omega)) with rfl | rfl <;> simp at hc <;> (clear * - hlt hc; omega)

/-- **The child's header checks** (A3). -/
theorem qsig_child {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (hln : 1 ≤ I.ln ∧ I.ln ≤ 62) (h : Ok c M (qsig I) p)
    (hg : M.k I.flag = 1) (hks : SigKS I (qsig I p).1 M.k) (hbits : SigBits I (qsig I p).1 M.k) :
    ChildOk I M.k := by
  obtain ⟨⟨qP, hP, eP⟩, -, -, -, -, ⟨qH, hH⟩, -, ⟨qS, hS⟩, ⟨qM, hM, eM⟩⟩ := qsig_parts h
  have pre := gPre_spec hP.1
  rw [eP] at pre
  obtain ⟨tZ, tO, eZ, eO, -⟩ := pre
  obtain ⟨hvk, -, hbb, hb0, htop, hmul, hprod, hsel⟩ := header_spec tZ tO hH.1 hH.2 hg eZ eO
  have hsl := gSl_spec hS.1 hS.2 hg
  obtain ⟨-, -, -, -, -, -, ⟨qls, hls, els⟩, ⟨qns, hns, ens⟩⟩ := gMsg_parts hM
  rw [eM] at els ens
  set o := (qsig I p).1 with ho
  -- the leaf statement
  have hLS : digAt M.k I.yls = leafStmt (digAt M.k (I.hd + 14)) (M.k (I.hd + 13)).val.toNat := by
    obtain ⟨s, hperm, hdig⟩ := hks.ls
    obtain ⟨L0, Lk, L4, L5, Lz, L16⟩ := leafStmt_spec hls.1 (jf := 0) (by simp) eZ
    beta_reduce at L0 Lk L4 L5 Lz L16
    have e : ∀ l, lanesW M.k (xcell o 447) l = V M ((loop [] (leafStmtLanes I o.pre.1.n) qls).1.cell l 0).n :=
      fun l => by rw [els]; simp [lanesW, xcell]
    have B := leafStmt_lanes (fun l => (M.k (I.hd + 14 + l)).val) (M.k (I.hd + 13)).val
      (lanesW M.k (xcell o 447)) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hdig]
      exact leafStmt_block _ _ _ s B.1 B.2.1 B.2.2.1 B.2.2.2 hperm
    · rw [e, L0]
      have := out1_val (hbits.h 0 (by decide)).1
      simp only [Nat.mul_zero, Nat.add_zero] at this
      exact congrArg (· ^^^ _) this
    · intro k hk1 hk2
      rw [e, Lk k hk1 hk2, show I.bh + 2 * k - 1 = I.bh + 2 * (k - 1) + 1 by (clear * - hk1 hk2; omega)]
      exact congrArg₂ (· ^^^ ·) (out1_val (hbits.h (k - 1) (by (clear * - hk1 hk2; omega))).2)
        (out1_val (hbits.h k hk2).1)
    · rw [e, L4]
      exact congrArg₂ (· ^^^ ·) (out1_val (hbits.h 3 (by decide)).2) (out1_val hbits.n_lo)
    · rw [e, L5]
      exact congrArg (· ^^^ _) (out1_val hbits.n_hi)
    · intro l hl1 hl2; rw [e, Lz l hl1 hl2]
    · rw [e, L16]
  -- the node statement
  have hNS : digAt M.k I.yns = nodeStmt (digAt M.k (I.hd + 5)) (digAt M.k I.yls) := by
    obtain ⟨s, hperm, hdig⟩ := hks.ns
    obtain ⟨L0, La, L4, Lb, L8, Lz, L16⟩ := two_spec hns.1 (jf := 0) (by simp) eZ
    beta_reduce at L0 La L4 Lb L8 Lz L16
    have e : ∀ l, lanesW M.k (xcell o 448) l = V M ((loop [] (twoLanes o.pre.1.n 0x4E I.bcl I.bls 0) qns).1.cell l 0).n :=
      fun l => by rw [ens]; simp [lanesW, xcell]
    have hA : ∀ n, OV M (loop [] (twoLanes o.pre.1.n 0x4E I.bcl I.bls 0) qns).1 0 (oS n 0) = V M n :=
      fun n => congrArg FK.val (ov_oS_nil M _ rfl n 0)
    simp only [hA] at L0 La L4 Lb L8
    have B := two_lanes tagNode (fun l => (M.k (I.hd + 5 + l)).val) (fun l => (M.k (I.yls + l)).val)
      (lanesW M.k (xcell o 448)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hdig]
      exact nodeStmt_block _ _ _ s B.1 B.2.1 B.2.2.1 B.2.2.2 hperm
    · rw [e, L0]
      have := out1_val (hbits.cl 0 (by decide)).1
      simp only [Nat.mul_zero, Nat.add_zero] at this
      exact congrArg₂ (· ^^^ ·) this rfl
    · intro k hk1 hk2
      rw [e, La k hk1 hk2, show I.bcl + (2 * k - 1) = I.bcl + 2 * (k - 1) + 1 by (clear * - hk1 hk2; omega)]
      exact congrArg₂ (· ^^^ ·) (out1_val (hbits.cl (k - 1) (by (clear * - hk1 hk2; omega))).2)
        (out1_val (hbits.cl k hk2).1)
    · rw [e, L4]
      have := out1_val (hbits.ls 0 (by decide)).1
      simp only [Nat.mul_zero, Nat.add_zero] at this
      exact congrArg₂ (· ^^^ ·) (out1_val (hbits.cl 3 (by decide)).2) this
    · intro k hk1 hk2
      rw [e, Lb k hk1 hk2, show I.bls + (2 * k - 1) = I.bls + 2 * (k - 1) + 1 by (clear * - hk1 hk2; omega)]
      exact congrArg₂ (· ^^^ ·) (out1_val (hbits.ls (k - 1) (by (clear * - hk1 hk2; omega))).2)
        (out1_val (hbits.ls k hk2).1)
    · rw [e, L8]
      exact congrArg (· ^^^ _) (out1_val (hbits.ls 3 (by decide)).2)
    · intro l hl1 hl2; rw [e, Lz l hl1 hl2]
    · rw [e, L16]
  -- `n'`
  have hn : 1 ≤ (M.k (I.hd + 13)).val.toNat ∧ (M.k (I.hd + 13)).val.toNat ≤ 2 ^ I.ln := by
    refine n_range _ I.ln hln ?_ ?_ ?_
    · have := out1_val hbits.n_top
      rw [htop] at this
      exact this.symm
    · rw [hbits.n_bit I.ln le_rfl, hbits.n_low] at hmul
      exact hmul
    · obtain ⟨z, hz, h0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hprod)
      have hzl : z ≤ I.ln := by simp at hz; (clear * - hz; omega)
      refine ⟨z, hzl, ?_⟩
      have := FK.eq_neg_of_add h0
      rw [hbits.n_bit z hzl] at this
      exact w64_inj this
  have z0 : (0 : FK).val.toNat = 0 := rfl
  have z1 : (1 : FK).val.toNat = 1 := rfl
  dsimp only [ChildOk]
  rcases bool_of_idem hbb with hb | hb
  · have hcl : digAt M.k I.cL = digAt M.k I.yls := digAt_congr fun l hl => by
      have := hsel l hl; rw [hb, zero_mul, zero_add] at this; exact this.symm
    rw [hb, z0, ite_eq_left rfl, hcl, hLS]
    refine ⟨Or.inl rfl, digAt_congr hvk, hn.1, hn.2, fun _ => ⟨digAt_zero (hb0 hb), fun k hk => ?_⟩,
      fun h => absurd h (by decide), rfl⟩
    have := hsl k hk; rwa [hb, zero_mul, zero_add] at this
  · have hcl : digAt M.k I.cL = digAt M.k I.yns := digAt_congr fun l hl => by
      have := hsel l hl
      rw [hb, one_mul, add_assoc, FK.add_self, add_zero] at this; exact this.symm
    rw [hb, z1, ite_eq_right (by decide), hcl, hNS, hLS]
    refine ⟨Or.inr rfl, digAt_congr hvk, hn.1, hn.2, fun h => absurd h (by decide),
      fun _ k hk => ?_, rfl⟩
    have := hsl k hk; rw [hb, one_mul] at this
    exact (FK.eq_neg_of_add this).symm

end Lvm.QSig
end
-- ===== end of `LvmQSigChild` =====

-- ===== merged from `LvmQSigSigAux` (GOLF module merge: `LvmQSigSigAux.lean` is now a stub importing `LvmQSigSound`) =====
section

/-!
# `Q_sig`'s signature: helpers (words, digests, one hash per kind, one chain)

New for lvm (WP-12). Helpers of `qsig_sigOk` (`LvmQSigSig`).
-/

set_option autoImplicit false

namespace Lvm.QSig.SigH

open Lvm.QSig RecursionFast RecursionFast.Keccak Lvm Lvm.Loop Lvm.Loop.Build Lvm.Bits Lvm.KSponge Lvm.Wots

/-! ## Words and bits -/

theorem sOut1_val {v : Nat → FK} {w : Nat} {b : BOut} {c : Nat} (h : Out1 v w b c) :
    (v c).val = b.word (v w).val := by rw [h]

theorem bit_word (w : UInt64) {z : Nat} (hz : z < 64) :
    (BOut.bit z).word w = if ubit w z then 1 else 0 := by
  apply u64_ext
  intro i hi
  simp only [BOut.word, ubit_and, ubit_shr _ hz, ubit_one]
  by_cases h : ubit w z <;> by_cases h0 : i = 0 <;> simp_all [ubit_one, ubit_zero]

theorem w64_bit (w : UInt64) {z : Nat} (hz : z < 64) :
    w64 ((BOut.bit z).word w) = if ubit w z then 1 else 0 := by
  rw [bit_word w hz]; split <;> rfl

theorem bit_bool (w : UInt64) {z : Nat} (hz : z < 64) :
    w64 ((BOut.bit z).word w) = 0 ∨ w64 ((BOut.bit z).word w) = 1 := by
  rw [w64_bit w hz]; split <;> simp

theorem bnat_bit (w : UInt64) {z : Nat} (hz : z < 64) :
    bnat (w64 ((BOut.bit z).word w)) = (ubit w z).toNat := by
  rw [w64_bit w hz]
  have h01 : ¬ ((0 : FK) = 1) := by decide
  split <;> simp_all [bnat]

theorem ubit_testBit (w : UInt64) (z : Nat) : ubit w z = w.toNat.testBit z := rfl

/-! ## Digests -/

theorem digOfW_congr {w w' : Nat → UInt64} (h : ∀ l < 4, w l = w' l) : digOfW w = digOfW w' := by
  apply Vector.ext
  intro k hk
  simp only [digOfW, Vector.getElem_ofFn]
  rw [h _ (by (clear * - hk; omega))]

theorem digOfW_ite {v : Nat → FK} {w : Nat → UInt64} {c : Prop} [Decidable c] {A B : Nat}
    (h : ∀ l < 4, w l = if c then (v (A + l)).val else (v (B + l)).val) :
    digOfW w = if c then digAt v A else digAt v B := by
  unfold digAt
  split_ifs with hc
  · exact digOfW_congr fun l hl => by simp only [h l hl, hc, ↓reduceIte]
  · exact digOfW_congr fun l hl => by simp only [h l hl, hc, ↓reduceIte]

/-! ## One hash per kind -/

/-- A chain step from its lanes (`steps_spec`'s form). -/
theorem step_of_lanes {lane X xw : Nat → UInt64} {jw T c : UInt64} {i s : Nat}
    (hj : jw.toNat < 2 ^ 16) (hi : i < 256) (hs : s < 256)
    (hTc : T ^^^ c = (i.toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
    (hX : ∀ l < 4, X (2 * l) = xw l <<< (24 : Nat).toUInt64 ∧ X (2 * l + 1) = xw l >>> (40 : Nat).toUInt64)
    (L0 : lane 0 = (jw <<< (8 : Nat).toUInt64) ^^^ 0x57) (L1 : lane 1 = (T ^^^ X 0) ^^^ c)
    (Lk : ∀ k, 1 ≤ k → k < 4 → lane (k + 1) = X (2 * k - 1) ^^^ X (2 * k))
    (L5 : lane 5 = X 7 ^^^ 0x1000000) (Lz : ∀ l, 6 ≤ l → l < 16 → lane l = 0)
    (L16 : lane 16 = 0x8000000000000000) {st : State}
    (hperm : BlockPerm (xorMsg zeroSt (laneByte lane)) st) :
    stDigest st = wotsStep jw.toNat i s (digOfW xw) := by
  have h1 : lane 1 = ((i.toUInt64 <<< (8 : ℕ).toUInt64) ^^^ (s.toUInt64 <<< (16 : ℕ).toUInt64)) ^^^
      (xw 0 <<< (24 : ℕ).toUInt64) := by
    rw [L1, UInt64.xor_assoc, UInt64.xor_comm (X 0), ← UInt64.xor_assoc, hTc, ← (hX 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))).1]
  have hx : ∀ k, 1 ≤ k → k < 4 →
      lane (k + 1) = (xw (k - 1) >>> (40 : ℕ).toUInt64) ^^^ (xw k <<< (24 : ℕ).toUInt64) := by
    intro k h1 h2
    rw [Lk k h1 h2, show 2 * k - 1 = 2 * (k - 1) + 1 by (clear * - h1 h2; omega), (hX (k - 1) (by (clear * - h1 h2; omega))).2,
      (hX k h2).1]
  have h5 : lane 5 = (xw 3 >>> (40 : ℕ).toUInt64) ^^^ 0x1000000 := by
    rw [L5, ← (hX 3 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))).2]
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := wotsStep_lanes jw hj i s hi hs xw lane L0 h1 hx h5 Lz L16
  exact wotsStep_block _ _ _ _ _ _ b0 b1 b2 b3 b4 b5 hperm

/-- A path node from its lanes (`two_spec`'s form, tag `0x4D`). -/
theorem node_of_lanes {lane A B a b : Nat → UInt64}
    (hA : ∀ l < 4, A (2 * l) = a l <<< (8 : Nat).toUInt64 ∧ A (2 * l + 1) = a l >>> (56 : Nat).toUInt64)
    (hB : ∀ l < 4, B (2 * l) = b l <<< (8 : Nat).toUInt64 ∧ B (2 * l + 1) = b l >>> (56 : Nat).toUInt64)
    (L0 : lane 0 = A 0 ^^^ 0x4D) (Lk : ∀ k, 1 ≤ k → k < 4 → lane k = A (2 * k - 1) ^^^ A (2 * k))
    (L4 : lane 4 = A 7 ^^^ B 0)
    (Lb : ∀ k, 1 ≤ k → k < 4 → lane (4 + k) = B (2 * k - 1) ^^^ B (2 * k))
    (L8 : lane 8 = B 7 ^^^ 0x100) (Lz : ∀ l, 9 ≤ l → l < 16 → lane l = 0)
    (L16 : lane 16 = 0x8000000000000000) {st : State}
    (hperm : BlockPerm (xorMsg zeroSt (laneByte lane)) st) :
    stDigest st = sigNode (digOfW a) (digOfW b) := by
  have h0 : lane 0 = (a 0 <<< (8 : ℕ).toUInt64) ^^^ tagSigNode.toUInt64 := by
    rw [L0, ← (hA 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))).1]; rfl
  have ha : ∀ k, 1 ≤ k → k < 4 →
      lane k = (a (k - 1) >>> (56 : ℕ).toUInt64) ^^^ (a k <<< (8 : ℕ).toUInt64) := by
    intro k h1 h2
    rw [Lk k h1 h2, show 2 * k - 1 = 2 * (k - 1) + 1 by (clear * - h1 h2; omega), (hA (k - 1) (by (clear * - h1 h2; omega))).2,
      (hA k h2).1]
  have h4 : lane 4 = (a 3 >>> (56 : ℕ).toUInt64) ^^^ (b 0 <<< (8 : ℕ).toUInt64) := by
    rw [L4, ← (hA 3 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))).2, ← (hB 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))).1]
  have hb : ∀ k, 1 ≤ k → k < 4 →
      lane (4 + k) = (b (k - 1) >>> (56 : ℕ).toUInt64) ^^^ (b k <<< (8 : ℕ).toUInt64) := by
    intro k h1 h2
    rw [Lb k h1 h2, show 2 * k - 1 = 2 * (k - 1) + 1 by (clear * - h1 h2; omega), (hB (k - 1) (by (clear * - h1 h2; omega))).2,
      (hB k h2).1]
  have h8 : lane 8 = (b 3 >>> (56 : ℕ).toUInt64) ^^^ 0x100 := by
    rw [L8, ← (hB 3 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))).2]
  obtain ⟨b0, b1, b2, b3⟩ := two_lanes tagSigNode a b lane h0 ha h4 hb h8 Lz L16
  exact sigNode_block _ _ _ _ b0 b1 b2 b3 hperm

/-- The WOTS key leaf from its 544 lanes (`lane`), read by blocks of 17. -/
theorem leaf_of_lanes {lane E : Nat → UInt64} {jw : UInt64} (hj : jw.toNat < 2 ^ 16)
    (h0 : lane 0 = (jw <<< (8 : ℕ).toUInt64) ^^^ 0x4B) (h1 : lane 1 = E 0 <<< (8 : ℕ).toUInt64)
    (hE : ∀ m, 2 ≤ m → m ≤ 532 →
      lane m = (E (m - 2) >>> (56 : ℕ).toUInt64) ^^^ (E (m - 1) <<< (8 : ℕ).toUInt64))
    (h533 : lane 533 = (E 531 >>> (56 : ℕ).toUInt64) ^^^ 0x100)
    (hz : ∀ l, 534 ≤ l → l < 543 → lane l = 0) (h543 : lane 543 = 0x8000000000000000)
    {ends : List Digest} (hlen : ends.length = wotsLen)
    (hends : ∀ i (hi : i < wotsLen), ∀ k (hk : k < 32),
      (ends[i]'(hlen ▸ hi))[k] = byteW (E (4 * i + k / 8)) (k % 8))
    {sIn sOut : Nat → State} (hstart : sIn 0 = zeroSt)
    (hperm : ∀ u < 32, BlockPerm (xorMsg (sIn u) (laneByte fun l => lane (17 * u + l))) (sOut u))
    (hlink : ∀ u, u + 1 < 32 → sIn (u + 1) = sOut u) :
    stDigest (sOut 31) = wotsLeaf jw.toNat ends := by
  have hrate : rate = 136 := rfl
  obtain ⟨b0, b1, b2, b3⟩ := wotsLeaf_lanes jw hj E lane h0 h1 hE h533 hz h543
  have hm : ∀ p, laneByte (fun l => lane (17 * (p / rate) + l)) (p % rate) = laneByte lane p := by
    intro p
    simp only [laneByte, hrate]
    rw [show 17 * (p / 136) + p % 136 / 8 = p / 8 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - p; omega)), show p % 136 % 8 = p % 8 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - p; omega))]
  have hb : ∀ p, laneByte lane (rate * (p / rate) + p % rate) = laneByte lane p := fun p => by
    rw [Nat.div_add_mod]
  beta_reduce at b0 b1 b2 b3
  refine wotsLeaf_stream jw.toNat ends _ sIn sOut hstart hperm hlink (fun p hp1 hp2 => ?_) ?_
  · rw [hm, ← hb]; exact b3 p hp1 hp2
  · apply wotsLeaf_bytes jw.toNat ends hlen
    · have := hm 0
      simp only [Nat.zero_div, Nat.zero_mod, Nat.mul_zero] at this b0
      rw [this]; exact b0
    · intro k hk; rw [hm, ← hb]; exact b1 k hk
    · intro i hi k hk; rw [hm, ← hb, hends i hi k hk]; exact b2 i hi k hk

/-! ## One chain -/

/-- **One chain's end** from its three steps and the selections (`chain_spec`'s form). -/
theorem chain_end {v : Nat → FK} {o : SigOut} {I : SigIn} {i d : Nat} {j : Nat} (hd : d ≤ 3)
    (hstep : ∀ s < 3, digAt v (I.ys + 4 * (3 * i + s)) = wotsStep j i s (digOfW (lanesW v (xin I o i s))))
    (hm : ∀ s, 1 ≤ s → s < 3 → ∀ l < 4, (v (xin I o i s l)).val =
      if d < s then (v (I.ys + 4 * (3 * i + (s - 1)) + l)).val else (v (I.sg + 1 + 4 * i + l)).val)
    (he : ∀ l < 4, (v (endc o i l)).val =
      if d < 3 then (v (I.ys + 4 * (3 * i + 2) + l)).val else (v (I.sg + 1 + 4 * i + l)).val) :
    digOfW (lanesW v (endc o i)) = wotsChain j i d (3 - d) (digAt v (I.sg + 1 + 4 * i)) := by
  refine wots_chain_sound hd (a := fun s => digOfW (lanesW v (xin I o i (s - 1))))
    (out := fun s => digAt v (I.ys + 4 * (3 * i + (s - 1)))) (fun s h1 h3 => hstep _ (by (clear * - h1 h3; omega)))
    (fun s h1 h3 => ?_) (digOfW_ite he)
  rcases (show s = 1 ∨ s = 2 ∨ s = 3 by (clear * - h1 h3; omega)) with rfl | rfl | rfl
  · simp only [show ¬ d + 1 < 1 by (clear * - hd; omega), ↓reduceIte]
    unfold digAt
    exact digOfW_congr fun l _ => by simp [lanesW, xin]
  · show digOfW (lanesW v (xin I o i 1)) = _
    rw [digOfW_ite (w := lanesW v (xin I o i 1)) (hm 1 le_rfl (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))),
      show (2 : Nat) - 1 - 1 = 1 - 1 from rfl]
    split_ifs <;> first | (exfalso; omega) | rfl
  · show digOfW (lanesW v (xin I o i 2)) = _
    rw [digOfW_ite (w := lanesW v (xin I o i 2)) (hm 2 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))),
      show (3 : Nat) - 1 - 1 = 2 - 1 from rfl]
    split_ifs <;> first | (exfalso; omega) | rfl


/-! ## The gadget's cells -/

theorem xcell_m {o : SigOut} {i s : Nat} (hi : i < 128) (hs : s < 3) (l : Nat) :
    xcell o (3 * i + s) l = (o.msg.xm.cell (17 * s + l) i).n := by
  simp only [xcell, show 3 * i + s < 384 by (clear * - i s hi hs; omega), ↓reduceIte, show (3 * i + s) % 3 = s by (clear * - hs; omega),
    show (3 * i + s) / 3 = i by (clear * - hs; omega)]

theorem xcell_c {o : SigOut} {u s : Nat} (hu : u < 5) (hs : s < 3) (l : Nat) :
    xcell o (3 * (128 + u) + s) l = ((o.msg.xc.getD u dLoop).cell (17 * s + l) 0).n := by
  simp only [xcell, show ¬ 3 * (128 + u) + s < 384 by (clear * - u s hu hs; omega), show 3 * (128 + u) + s < 399 by (clear * - u s hu hs; omega),
    ↓reduceIte, show (3 * (128 + u) + s - 384) % 3 = s by (clear * - u s hu hs; omega),
    show (3 * (128 + u) + s - 384) / 3 = u by (clear * - u s hu hs; omega)]

theorem xcell_leaf (v : Nat → FK) (o : SigOut) {u : Nat} (hu : u < 32) :
    lanesW v (xcell o (399 + u)) = fun l => (v (leafLane o (17 * u + l))).val := by
  funext l
  simp only [lanesW, xcell, show ¬ 399 + u < 384 by (clear * - u hu; omega), show ¬ 399 + u < 399 by (clear * - u hu; omega),
    show 399 + u < 431 by (clear * - u hu; omega), ↓reduceIte, show 399 + u - 399 = u by (clear * - u hu; omega)]

theorem xcell_path (v : Nat → FK) (o : SigOut) {t : Nat} (ht : t < 16) :
    lanesW v (xcell o (431 + t)) = fun l => (v (o.msg.xp.cell l t).n).val := by
  funext l
  simp only [lanesW, xcell, show ¬ 431 + t < 384 by (clear * - t ht; omega), show ¬ 431 + t < 399 by (clear * - t ht; omega),
    show ¬ 431 + t < 431 by (clear * - t ht; omega), show 431 + t < 447 by (clear * - t ht; omega), ↓reduceIte,
    show 431 + t - 431 = t by (clear * - t ht; omega)]

theorem ov_nil (M : Mem) (o : LoopOut) (hd : o.dims = []) (n s : Nat) :
    ov M o 0 (oS n s) = M.k n := by
  simp [ov, Opd.resolve, Addr.at, dot, hd, unflat]

theorem bnat_dec (b : FK) : bnat b = (decide (b = 1)).toNat := by
  unfold bnat; split <;> simp_all

/-! ## The path mux -/

theorem path_spec {c : Ctx} {M : Mem} {q : Ptr} {I : SigIn}
    (h : SegsHold c M q (loop [4] (pathTpl I) q).2) {t l : Nat} (ht : t < 16) (hl : l < 4)
    (hb : M.k (I.bi + 1 + t) = 0 ∨ M.k (I.bi + 1 + t) = 1) :
    M.k ((loop [4] (pathTpl I) q).1.cell (4 + l) t).n =
        (if M.k (I.bi + 1 + t) = 1 then M.k (I.sg + 533 + l + 4 * t) else M.k (I.yc + l + 4 * t)) ∧
      M.k ((loop [4] (pathTpl I) q).1.cell (8 + l) t).n =
        (if M.k (I.bi + 1 + t) = 1 then M.k (I.yc + l + 4 * t) else M.k (I.sg + 533 + l + 4 * t)) := by
  have hjf : t < 2 ^ ([4] : List Nat).sum := by simpa using ht
  have ht' : t < 2 ^ 4 := by simpa using ht
  have hd : (loop [4] (pathTpl I) q).1.dims = [4] := rfl
  have hlen : (pathTpl I).length = 12 := by simp [pathTpl]
  have g0 : (pathTpl I).getD l default = lr 1 0 (oS (I.yc + l) 4) (oS (I.sg + 533 + l) 4) := by
    interval_cases l <;> rfl
  have g4 : (pathTpl I).getD (4 + l) default = mr (oS (I.bi + 1) 1) (.cur l) (oS (I.yc + l) 4) := by
    interval_cases l <;> rfl
  have g8 : (pathTpl I).getD (8 + l) default =
      mr (oS (I.bi + 1) 1) (.cur l) (oS (I.sg + 533 + l) 4) := by
    interval_cases l <;> rfl
  have hK : ((loop [4] (pathTpl I) q).1.tpl.getD l default).ty = .K := by
    show ((pathTpl I).getD l default).ty = .K; rw [g0]
  have r0 := loopK_lin h hjf (by (clear * - hl hlen; omega)) g0 rfl rfl
  have r4 := loopK_mad h hjf (by (clear * - hl hlen; omega)) g4 rfl hK rfl
  have r8 := loopK_mad h hjf (by (clear * - hl hlen; omega)) g8 rfl hK rfl
  rw [ov_cur M _ hjf l hK, r0] at r4 r8
  simp only [ov_oS M _ hd ht', one_mul, add_zero] at r4 r8
  rw [r4, r8, add_comm (M.k (I.yc + l + 4 * t)) (M.k (I.sg + 533 + l + 4 * t)),
    mux_eq hb]
  rw [add_comm (M.k (I.sg + 533 + l + 4 * t)) (M.k (I.yc + l + 4 * t)), mux_eq hb]
  exact ⟨rfl, rfl⟩

/-! ## Chain steps -/

/-- **A message chain's step** `s` (row `3i + s`). -/
theorem step_m {c : Ctx} {M : Mem} {I : SigIn} {o : SigOut} {r : Ptr} {Zn Tb : Nat}
    (hks : SigKS I o M.k) (hbits : SigBits I o M.k) (hZ : M.k Zn = 0)
    (hT : ∀ i < 128, M.k (Tb + i) = w64 (i.toUInt64 <<< (8 : Nat).toUInt64))
    (hj : (M.k I.sg).val.toNat < 2 ^ 16)
    (h : SegsHold c M r (loop [7] (stepsTpl I Zn (oS Tb 1)
      (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) r).2)
    (e : (loop [7] (stepsTpl I Zn (oS Tb 1)
      (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) r).1 = o.msg.xm)
    {i s : Nat} (hi : i < 128) (hs : s < 3) :
    digAt M.k (I.ys + 4 * (3 * i + s)) =
      wotsStep (M.k I.sg).val.toNat i s (digOfW (lanesW M.k (xin I o i s))) := by
  obtain ⟨st, hp, hd⟩ := hks.step (3 * i + s) (by (clear * - hi hs; omega))
  rw [hd]
  have hjf : i < 2 ^ ([7] : List Nat).sum := by simpa using hi
  have hi7 : i < 2 ^ 7 := by simpa using hi
  have hd7 : (loop [7] (stepsTpl I Zn (oS Tb 1)
      (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) r).1.dims = [7] := rfl
  obtain ⟨L0, L1, Lk, L5, Lz, L16⟩ := steps_spec h hjf rfl hZ hs
  beta_reduce at L0 L1 Lk L5 Lz L16
  have hlane : ∀ l, lanesW M.k (xcell o (3 * i + s)) l = V M ((loop [7] (stepsTpl I Zn (oS Tb 1)
      (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) r).1.cell (17 * s + l) i).n := by
    intro l; rw [e]; simp only [lanesW, xcell_m hi hs]
  have hbi : V M I.bi = (M.k I.sg).val <<< (8 : Nat).toUInt64 := by
    show (M.k I.bi).val = _; rw [hbits.idx_lo]; rfl
  refine step_of_lanes (lane := lanesW M.k (xcell o (3 * i + s)))
    (X := fun k => OV M (loop [7] (stepsTpl I Zn (oS Tb 1)
      (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) r).1 i (oS (I.bx + 8 * s + k) 24)) hj (by (clear * - hi; omega)) (by (clear * - hs; omega))
    ?_ (fun l hl => ⟨?_, ?_⟩) (by rw [hlane, L0, hbi]) (by rw [hlane]; exact L1)
    (fun k h1 h2 => by rw [hlane]; exact Lk k h1 h2) (by rw [hlane]; exact L5)
    (fun l h1 h2 => by rw [hlane]; exact Lz l h1 h2) (by rw [hlane]; exact L16) hp
  · rw [ovS_V hd7 hi7 (show Tb + 1 * i = Tb + i by ring)]
    show (M.k (Tb + i)).val ^^^ _ = _
    rw [hT i hi]
  · rw [ovS_V hd7 hi7 (show I.bx + 8 * s + 2 * l + 24 * i = I.bx + 2 * (4 * (3 * i + s) + l) by ring)]
    dsimp only [V]; rw [sOut1_val (hbits.x i (by (clear * - hi; omega)) s hs l hl).1]; rfl
  · rw [ovS_V hd7 hi7
      (show I.bx + 8 * s + (2 * l + 1) + 24 * i = I.bx + 2 * (4 * (3 * i + s) + l) + 1 by ring)]
    dsimp only [V]; rw [sOut1_val (hbits.x i (by (clear * - hi; omega)) s hs l hl).2]; rfl

/-- **A checksum chain's step** `s` (chain `128 + u`, row `3(128 + u) + s`). -/
theorem step_c {c : Ctx} {M : Mem} {I : SigIn} {o : SigOut} {r : Ptr} {Zn u : Nat}
    (hks : SigKS I o M.k) (hbits : SigBits I o M.k) (hZ : M.k Zn = 0)
    (hj : (M.k I.sg).val.toNat < 2 ^ 16) (hu : u < 5)
    (h : SegsHold c M r (loop [] (stepsTpl I Zn (oA Zn)
      (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
      (I.bx + 24 * (128 + u)) 0) r).2)
    (e : (loop [] (stepsTpl I Zn (oA Zn)
      (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
      (I.bx + 24 * (128 + u)) 0) r).1 = o.msg.xc.getD u dLoop)
    {s : Nat} (hs : s < 3) :
    digAt M.k (I.ys + 4 * (3 * (128 + u) + s)) =
      wotsStep (M.k I.sg).val.toNat (128 + u) s (digOfW (lanesW M.k (xin I o (128 + u) s))) := by
  obtain ⟨st, hp, hd⟩ := hks.step (3 * (128 + u) + s) (by (clear * - hu hs; omega))
  rw [hd]
  have hjf : 0 < 2 ^ ([] : List Nat).sum := by simp
  have hd0 : (loop [] (stepsTpl I Zn (oA Zn)
      (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
      (I.bx + 24 * (128 + u)) 0) r).1.dims = [] := rfl
  obtain ⟨L0, L1, Lk, L5, Lz, L16⟩ := steps_spec h hjf rfl hZ hs
  beta_reduce at L0 L1 Lk L5 Lz L16
  have hlane : ∀ l, lanesW M.k (xcell o (3 * (128 + u) + s)) l = V M ((loop [] (stepsTpl I Zn (oA Zn)
      (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
      (I.bx + 24 * (128 + u)) 0) r).1.cell (17 * s + l) 0).n := by
    intro l; rw [e]; simp only [lanesW, xcell_c hu hs]
  have hbi : V M I.bi = (M.k I.sg).val <<< (8 : Nat).toUInt64 := by
    show (M.k I.bi).val = _; rw [hbits.idx_lo]; rfl
  refine step_of_lanes (lane := lanesW M.k (xcell o (3 * (128 + u) + s)))
    (X := fun k => OV M (loop [] (stepsTpl I Zn (oA Zn)
      (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
      (I.bx + 24 * (128 + u)) 0) r).1 0 (oS (I.bx + 24 * (128 + u) + 8 * s + k) 0)) hj (by (clear * - hu; omega)) (by (clear * - hs; omega))
    ?_ (fun l hl => ⟨?_, ?_⟩) (by rw [hlane, L0, hbi]) (by rw [hlane]; exact L1)
    (fun k h1 h2 => by rw [hlane]; exact Lk k h1 h2) (by rw [hlane]; exact L5)
    (fun l h1 h2 => by rw [hlane]; exact Lz l h1 h2) (by rw [hlane]; exact L16) hp
  · show (ov M _ 0 (oA Zn)).val ^^^ _ = _
    rw [ov_oA, hZ]; exact UInt64.zero_xor
  · show (ov M _ 0 (oS _ 0)).val = _
    rw [ov_nil M _ hd0, show I.bx + 24 * (128 + u) + 8 * s + 2 * l =
      I.bx + 2 * (4 * (3 * (128 + u) + s) + l) by ring]
    rw [sOut1_val (hbits.x (128 + u) (by (clear * - hu; omega)) s hs l hl).1]; rfl
  · show (ov M _ 0 (oS _ 0)).val = _
    rw [ov_nil M _ hd0, show I.bx + 24 * (128 + u) + 8 * s + (2 * l + 1) =
      I.bx + 2 * (4 * (3 * (128 + u) + s) + l) + 1 by ring]
    rw [sOut1_val (hbits.x (128 + u) (by (clear * - hu; omega)) s hs l hl).2]; rfl

/-! ## Chain selections -/

theorem loop_dims_eq (dims : List Nat) (tpl : List LRow) (q : Ptr) : (loop dims tpl q).1.dims = dims :=
  rfl

theorem kval_congr (M : Mem) {a b : Nat} (h : a = b) : (M.k a).val = (M.k b).val := by rw [h]

/-- **A message chain's selections** (iteration `i` of the `cm` loop). -/
theorem sel_m {c : Ctx} {M : Mem} {I : SigIn} {o : SigOut} {q : Ptr} {Zn On : Nat}
    (h : SegsHold c M q (loop [7] (chainM I Zn On) q).2)
    (e : (loop [7] (chainM I Zn On) q).1 = o.cm) (hZ : M.k Zn = 0) (hO : M.k On = 1)
    (hbd : ∀ q < 256, M.k (I.bd + q) = 0 ∨ M.k (I.bd + q) = 1) {i : Nat} (hi : i < 128) :
    (∀ s, 1 ≤ s → s < 3 → ∀ l < 4, (M.k (xin I o i s l)).val =
      if mdig M I i < s then (M.k (I.ys + 4 * (3 * i + (s - 1)) + l)).val
        else (M.k (I.sg + 1 + 4 * i + l)).val) ∧
    (∀ l < 4, (M.k (endc o i l)).val =
      if mdig M I i < 3 then (M.k (I.ys + 4 * (3 * i + 2) + l)).val
        else (M.k (I.sg + 1 + 4 * i + l)).val) := by
  unfold chainM at h e
  have hjf : i < 2 ^ ([7] : List Nat).sum := by simpa using hi
  have hi7 : i < 2 ^ 7 := by simpa using hi
  have hd7 := loop_dims_eq [7] (chainTpl (oS I.bd 2) (oS (I.bd + 1) 2) (oA Zn) (oA On)
    (fun l => oS (I.sg + 1 + l) 4) (fun l => oS (I.ys + l) 12) (fun l => oS (I.ys + 4 + l) 12)
    (fun l => oS (I.ys + 8 + l) 12)) q
  have C := fun l (hl : l < 4) => chain_spec (d0 := oS I.bd 2) (d1 := oS (I.bd + 1) 2)
    (Z := oA Zn) (O := oA On) (ots := fun l => oS (I.sg + 1 + l) 4)
    (o1 := fun l => oS (I.ys + l) 12) (o2 := fun l => oS (I.ys + 4 + l) 12)
    (o3 := fun l => oS (I.ys + 8 + l) 12) h hjf
    (fun x hx => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                    rcases hx with rfl | rfl | rfl | rfl <;> rfl)
    (fun l _ x hx => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                        rcases hx with rfl | rfl | rfl | rfl <;> rfl)
    (by rw [ov_oA, hZ]) (by rw [ov_oA, hO]) (b0 := M.k (I.bd + 2 * i))
    (b1 := M.k (I.bd + 2 * i + 1)) (by rw [ov_oS _ _ hd7 hi7])
    (by rw [ov_oS _ _ hd7 hi7, show I.bd + 1 + 2 * i = I.bd + 2 * i + 1 by ring])
    (hbd _ (by (clear * - hi; omega))) (by rw [Nat.add_assoc]; exact hbd _ (by (clear * - hi; omega))) hl
  unfold mdig
  refine ⟨fun s h1 h2 l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨C1, C2, -⟩ := C l hl
    simp only [cv] at C1 C2
    rcases (show s = 1 ∨ s = 2 by (clear * - h1 h2; omega)) with rfl | rfl
    · simp only [← e, xin, chainCell, one_ne_zero, ↓reduceIte, hi, show 8 * 1 + l = 8 + l by ring, C1,
        ov_oS _ _ hd7 hi7]
      split_ifs <;> exact kval_congr M (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
    · simp only [← e, xin, chainCell, show (2 : Nat) ≠ 0 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), ↓reduceIte, hi,
        show 8 * 2 + l = 16 + l by ring, C2, ov_oS _ _ hd7 hi7]
      split_ifs <;> exact kval_congr M (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  · obtain ⟨-, -, C3⟩ := C l hl
    simp only [cv] at C3
    simp only [← e, endc, chainCell, hi, ↓reduceIte, C3, ov_oS _ _ hd7 hi7]
    split_ifs <;> exact kval_congr M (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))

/-- The digit of checksum chain `128 + u` from its bit cells. -/
def cdig (M : Mem) (I : SigIn) (u : Nat) : Nat :=
  bnat (M.k (I.bc + 2 * u)) + 2 * bnat (M.k (I.bc + 2 * u + 1))

/-- **A checksum chain's selections** (chain `128 + u`). -/
theorem sel_c {c : Ctx} {M : Mem} {I : SigIn} {o : SigOut} {q : Ptr} {Zn On u : Nat}
    (h : SegsHold c M q (loop [] (chainC I Zn On u) q).2)
    (e : (loop [] (chainC I Zn On u) q).1 = o.cc.getD u dLoop) (hZ : M.k Zn = 0) (hO : M.k On = 1)
    (hbc : ∀ k < 10, M.k (I.bc + k) = 0 ∨ M.k (I.bc + k) = 1) (hu : u < 5) :
    (∀ s, 1 ≤ s → s < 3 → ∀ l < 4, (M.k (xin I o (128 + u) s l)).val =
      if cdig M I u < s then (M.k (I.ys + 4 * (3 * (128 + u) + (s - 1)) + l)).val
        else (M.k (I.sg + 1 + 4 * (128 + u) + l)).val) ∧
    (∀ l < 4, (M.k (endc o (128 + u) l)).val =
      if cdig M I u < 3 then (M.k (I.ys + 4 * (3 * (128 + u) + 2) + l)).val
        else (M.k (I.sg + 1 + 4 * (128 + u) + l)).val) := by
  unfold chainC at h e
  have hjf : 0 < 2 ^ ([] : List Nat).sum := by simp
  have C := fun l (hl : l < 4) => chain_spec (d0 := oA (I.bc + 2 * u)) (d1 := oA (I.bc + 2 * u + 1))
    (Z := oA Zn) (O := oA On) (ots := fun l => oA (I.sg + 1 + 4 * (128 + u) + l))
    (o1 := fun l => oA (I.ys + 4 * (3 * (128 + u)) + l))
    (o2 := fun l => oA (I.ys + 4 * (3 * (128 + u) + 1) + l))
    (o3 := fun l => oA (I.ys + 4 * (3 * (128 + u) + 2) + l)) h hjf
    (fun x hx => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                    rcases hx with rfl | rfl | rfl | rfl <;> rfl)
    (fun l _ x hx => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                        rcases hx with rfl | rfl | rfl | rfl <;> rfl)
    (by rw [ov_oA, hZ]) (by rw [ov_oA, hO]) (b0 := M.k (I.bc + 2 * u))
    (b1 := M.k (I.bc + 2 * u + 1)) (by rw [ov_oA]) (by rw [ov_oA])
    (hbc _ (by (clear * - hu; omega))) (by rw [Nat.add_assoc]; exact hbc _ (by (clear * - hu; omega))) hl
  unfold cdig
  have hn : ¬ 128 + u < 128 := by (clear * - hu; omega)
  have hs : 128 + u - 128 = u := by (clear * - hu; omega)
  refine ⟨fun s h1 h2 l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨C1, C2, -⟩ := C l hl
    simp only [cv] at C1 C2
    rcases (show s = 1 ∨ s = 2 by (clear * - h1 h2; omega)) with rfl | rfl
    · simp only [← e, xin, chainCell, one_ne_zero, ↓reduceIte, hn, hs, show 8 * 1 + l = 8 + l by ring, C1,
        ov_oA]
      split_ifs <;> exact kval_congr M (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
    · simp only [← e, xin, chainCell, show (2 : Nat) ≠ 0 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), ↓reduceIte, hn, hs,
        show 8 * 2 + l = 16 + l by ring, C2, ov_oA]
      split_ifs <;> exact kval_congr M (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  · obtain ⟨-, -, C3⟩ := C l hl
    simp only [cv] at C3
    simp only [← e, endc, chainCell, hn, hs, ↓reduceIte, C3, ov_oA]
    split_ifs <;> rfl

/-! ## Digits -/

theorem mdig_eq {M : Mem} {I : SigIn} {o : SigOut} (hbits : SigBits I o M.k) {i : Nat} (hi : i < 128) :
    mdig M I i = (msgDigits (digAt M.k I.md))[i]'(by rw [msgDigits_length]; exact hi) := by
  rw [msgDigit_bits (digAt M.k I.md) (fun l => (M.k (I.md + l)).val) (fun k hk => digOfW_get _ hk) hi]
  unfold mdig
  have h0 := hbits.md (2 * i) (by (clear * - hi; omega))
  have h1 := hbits.md (2 * i + 1) (by (clear * - hi; omega))
  unfold Out1 at h0 h1
  rw [Nat.add_assoc, h0, h1, bnat_bit _ (Nat.mod_lt _ (by norm_num)),
    bnat_bit _ (Nat.mod_lt _ (by norm_num)), show 2 * i / 64 = i / 32 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - i; omega)),
    show (2 * i + 1) / 64 = i / 32 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - i; omega)), show (2 * i + 1) % 64 = 2 * i % 64 + 1 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - i; omega))]

theorem wdig_lt (m : Digest) {i : Nat} (hi : i < 128) :
    (wotsDigits m)[i]'(by rw [wotsDigits_length]; simp [wotsLen]; omega) =
      (msgDigits m)[i]'(by rw [msgDigits_length]; exact hi) := by
  simp only [wotsDigits]
  rw [List.getElem_append_left]

theorem range_mdig {M : Mem} {I : SigIn} {o : SigOut} (hbits : SigBits I o M.k) :
    (List.range 128).map (fun i => 3 - mdig M I i) = (msgDigits (digAt M.k I.md)).map (3 - ·) := by
  apply List.ext_getElem (by simp [msgDigits_length])
  intro n h1 h2
  have hn : n < 128 := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  rw [mdig_eq hbits hn]

theorem cdig_eq {M : Mem} {I : SigIn} (m : Digest)
    (hC : ((msgDigits m).map (3 - ·)).sum = bitsVal (cbit M I) 10) {u : Nat} (hu : u < 5) :
    cdig M I u = (wotsDigits m)[128 + u]'(by rw [wotsDigits_length]; simp [wotsLen]; omega) := by
  rw [checksum_digit m (cbit M I) hC hu, cdig, bnat_dec, bnat_dec]
  rfl

/-! ## The key leaf and the path nodes -/

/-- **The key leaf** of the chain ends. -/
theorem leaf_digest {c : Ctx} {M : Mem} {I : SigIn} {o : SigOut} {r3 r4 r5 : Ptr} {Zn : Nat}
    (hks : SigKS I o M.k) (hbits : SigBits I o M.k) (hZ : M.k Zn = 0)
    (hj : (M.k I.sg).val.toNat < 2 ^ 16)
    (hla : SegsHold c M r3 (loop [] (leafA I) r3).2) (ela : (loop [] (leafA I) r3).1 = o.msg.la)
    (hlb : SegsHold c M r4 (loop [9] (leafB I) r4).2) (elb : (loop [9] (leafB I) r4).1 = o.msg.lb)
    (hlc : SegsHold c M r5 (loop [] (leafC I Zn) r5).2) (elc : (loop [] (leafC I Zn) r5).1 = o.msg.lc) :
    digAt M.k I.yc = wotsLeaf (M.k I.sg).val.toNat
      ((List.range wotsLen).map fun i => digOfW (lanesW M.k (endc o i))) := by
  obtain ⟨sIn, sOut, hstart, hperm, hlink, hdig⟩ := hks.leaf
  rw [hdig]
  have hEk : ∀ k < 532, (M.k (I.be + 2 * k)).val = (M.k (endc o (k / 4) (k % 4))).val <<< (8 : Nat).toUInt64 ∧
      (M.k (I.be + 2 * k + 1)).val = (M.k (endc o (k / 4) (k % 4))).val >>> (56 : Nat).toUInt64 := by
    intro k hk
    have := hbits.e (k / 4) (by (clear * - hk; omega)) (k % 4) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - k; omega)))
    rw [show 2 * (4 * (k / 4) + k % 4) = 2 * k by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - k; omega))] at this
    exact ⟨sOut1_val this.1, sOut1_val this.2⟩
  have hbi : (M.k I.bi).val = (M.k I.sg).val <<< (8 : Nat).toUInt64 := by rw [hbits.idx_lo]; rfl
  obtain ⟨A0, A1⟩ := leafA_spec hla (jf := 0) (by simp)
  rw [ela] at A0 A1
  have hB : ∀ m < 512, V M (o.msg.lb.cell 0 m).n =
      V M (I.be + 2 * m + 1) ^^^ V M (I.be + 2 * (m + 1)) := fun m hm => by
    rw [← elb]; exact leafB_spec hlb (by simpa using hm)
  obtain ⟨C1, C2, C3, C4⟩ := leafC_spec hlc (jf := 0) (by simp) hZ
  beta_reduce at C1 C2 C3 C4
  rw [elc] at C1 C2 C3 C4
  dsimp only [V] at A0 A1 hB C1 C2 C3 C4
  refine leaf_of_lanes (lane := fun m => (M.k (leafLane o m)).val)
    (E := fun k => (M.k (endc o (k / 4) (k % 4))).val) hj ?_ ?_ (fun m h1 h2 => ?_) ?_
    (fun l h1 h2 => ?_) ?_ (by simp [wotsLen]) (fun i hi k hk => ?_) hstart
    (fun u hu => by have := hperm u hu; rwa [xcell_leaf _ _ hu] at this) hlink
  · show (M.k (leafLane o 0)).val = _
    simp only [leafLane, show (0 : Nat) < 2 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), ↓reduceIte]
    rw [A0, hbi]
  · show (M.k (leafLane o 1)).val = _
    simp only [leafLane, show (1 : Nat) < 2 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), ↓reduceIte]
    rw [A1]; exact (hEk 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))).1
  · show (M.k (leafLane o m)).val = _
    by_cases hm : m < 514
    · simp only [leafLane, show ¬ m < 2 by (clear * - h1 h2 hm; omega), hm, ↓reduceIte]
      rw [hB (m - 2) (by (clear * - h1 h2 hm; omega)), show m - 2 + 1 = m - 1 by (clear * - h1 h2 hm; omega)]
      exact congrArg₂ _ (hEk (m - 2) (by (clear * - h1 h2 hm; omega))).2 (hEk (m - 1) (by (clear * - h1 h2 hm; omega))).1
    · simp only [leafLane, show ¬ m < 2 by (clear * - h1 h2 hm; omega), hm, ↓reduceIte]
      rw [C1 (m - 514) (by (clear * - h1 h2 hm; omega)), show 512 + (m - 514) = m - 2 by (clear * - h1 h2 hm; omega),
        show 513 + (m - 514) = m - 1 by (clear * - h1 h2 hm; omega)]
      exact congrArg₂ _ (hEk (m - 2) (by (clear * - h1 h2 hm; omega))).2 (hEk (m - 1) (by (clear * - h1 h2 hm; omega))).1
  · show (M.k (leafLane o 533)).val = _
    simp only [leafLane, show ¬ (533 : Nat) < 2 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), show ¬ (533 : Nat) < 514 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega),
      ↓reduceIte]
    rw [show (533 : Nat) - 514 = 19 from rfl, C2]
    exact congrArg (· ^^^ _) (hEk 531 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))).2
  · show (M.k (leafLane o l)).val = _
    simp only [leafLane, show ¬ l < 2 by (clear * - h1 h2; omega), show ¬ l < 514 by (clear * - h1 h2; omega), ↓reduceIte]
    exact C3 (l - 514) (by (clear * - h1 h2; omega)) (by (clear * - h1 h2; omega))
  · show (M.k (leafLane o 543)).val = _
    simp only [leafLane, show ¬ (543 : Nat) < 2 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), show ¬ (543 : Nat) < 514 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega),
      ↓reduceIte]
    exact C4
  · simp only [List.getElem_map, List.getElem_range]
    rw [digOfW_get _ hk, show (4 * i + k / 8) / 4 = i by (clear * - hk; omega), show (4 * i + k / 8) % 4 = k / 8 by (clear * - hk; omega)]
    rfl

/-- **A path node** (level `t`) of the mux outputs. -/
theorem node_digest {c : Ctx} {M : Mem} {I : SigIn} {o : SigOut} {r : Ptr} {Zn : Nat}
    (hks : SigKS I o M.k) (hbits : SigBits I o M.k) (hZ : M.k Zn = 0)
    (h : SegsHold c M r (loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16) r).2)
    (e : (loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16) r).1 = o.msg.xp) {t : Nat} (ht : t < 16) :
    digAt M.k (I.yc + 4 * (t + 1)) = sigNode (digOfW fun l => (M.k (o.pa.cell (4 + l) t).n).val)
      (digOfW fun l => (M.k (o.pa.cell (8 + l) t).n).val) := by
  obtain ⟨st, hp, hd⟩ := hks.path t ht
  rw [hd]
  rw [xcell_path _ _ ht] at hp
  have hjf : t < 2 ^ ([4] : List Nat).sum := by simpa using ht
  have ht4 : t < 2 ^ 4 := by simpa using ht
  have hd4 := loop_dims_eq [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16) r
  obtain ⟨L0, Lk, L4, Lb, L8, Lz, L16⟩ := two_spec h hjf hZ
  beta_reduce at L0 Lk L4 Lb L8 Lz L16
  have hlane : ∀ l, (M.k (o.msg.xp.cell l t).n).val =
      V M ((loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16) r).1.cell l t).n := by
    intro l; rw [e]
  refine node_of_lanes (lane := fun l => (M.k (o.msg.xp.cell l t).n).val)
    (A := fun k => OV M (loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16) r).1 t (oS (I.bp + k) 16))
    (B := fun k => OV M (loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16) r).1 t (oS (I.bp + 8 + k) 16))
    (fun l hl => ⟨?_, ?_⟩) (fun l hl => ⟨?_, ?_⟩) (by rw [hlane]; exact L0)
    (fun k h1 h2 => by rw [hlane]; exact Lk k h1 h2) (by rw [hlane]; exact L4)
    (fun k h1 h2 => by rw [hlane]; exact Lb k h1 h2) (by rw [hlane]; exact L8)
    (fun l h1 h2 => by rw [hlane]; exact Lz l h1 h2) (by rw [hlane]; exact L16) hp
  · have := (hbits.p t ht 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) l hl).1
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [ovS_V hd4 ht4 (show I.bp + 2 * l + 16 * t = I.bp + 2 * (8 * t + l) by ring)]
    dsimp only [V]; rw [sOut1_val this]; rfl
  · have := (hbits.p t ht 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) l hl).2
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [ovS_V hd4 ht4 (show I.bp + (2 * l + 1) + 16 * t = I.bp + 2 * (8 * t + l) + 1 by ring)]
    dsimp only [V]; rw [sOut1_val this]; rfl
  · have := (hbits.p t ht 1 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) l hl).1
    rw [show 4 + 4 * 1 + l = 8 + l by ring] at this
    rw [ovS_V hd4 ht4 (show I.bp + 8 + 2 * l + 16 * t = I.bp + 2 * (8 * t + 4 * 1 + l) by ring)]
    dsimp only [V]; rw [sOut1_val this]; rfl
  · have := (hbits.p t ht 1 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) l hl).2
    rw [show 4 + 4 * 1 + l = 8 + l by ring] at this
    rw [ovS_V hd4 ht4
      (show I.bp + 8 + (2 * l + 1) + 16 * t = I.bp + 2 * (8 * t + 4 * 1 + l) + 1 by ring)]
    dsimp only [V]; rw [sOut1_val this]; rfl

/-! ## The index -/

theorem idx_lt {c : Ctx} {M : Mem} {I : SigIn} {o : SigOut} {q : Ptr}
    (has : Ok c M (assert0 (kc (I.bi + 17)) (kc I.flag)) q) (hg : M.k I.flag = 1)
    (hbits : SigBits I o M.k) : (M.k I.sg).val.toNat < 2 ^ 16 := by
  have a := ok_assert0 (a := kc (I.bi + 17)) rfl has
  rw [hg, one_mul] at a
  have hb := hbits.idx_hi
  unfold Out1 at hb
  rw [a] at hb
  have hw : (M.k I.sg).val >>> (16 : Nat).toUInt64 = 0 := (congrArg FK.val hb).symm
  have := congrArg UInt64.toNat hw
  simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.toNat_zero] at this
  have h16 : (16 : Nat).toUInt64.toNat % 64 = 16 := by decide
  rw [h16] at this
  exact Nat.lt_of_div_eq_zero (by norm_num) this

end Lvm.QSig.SigH
end
-- ===== end of `LvmQSigSigAux` =====

-- ===== merged from `LvmQSigSig` (GOLF module merge: `LvmQSigSig.lean` is now a stub importing `LvmQSigSound`) =====
section

/-!
# `Q_sig`: the child's signature (`SigOk`)

New for lvm (WP-12). See `LvmQSigDefs` for the hypotheses. FR's `wots_sound` with the chains
(`chain_end` of `step_m`/`step_c` and `sel_m`/`sel_c`), the key leaf (`leaf_digest`), the path
(`node_digest`, `path_spec`) and the root check of `header_spec`; helpers in `LvmQSigSigAux`.
-/

set_option autoImplicit false

namespace Lvm.QSig

open RecursionFast RecursionFast.Keccak Lvm Lvm.Loop Lvm.Loop.Build Lvm.Bits Lvm.KSponge Lvm.Wots
open Lvm.QSig.SigH

/-- **The child's signature** (the one WOTS walk, A2). -/
theorem qsig_sigOk {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : Ok c M (qsig I) p)
    (hg : M.k I.flag = 1) (hks : SigKS I (qsig I p).1 M.k) (hbits : SigBits I (qsig I p).1 M.k)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true := by
  obtain ⟨⟨q1, hpre, epre⟩, ⟨q2, hcm, ecm⟩, hcc, ⟨q4, hck⟩, ⟨q5, hpa, epa⟩, ⟨q6, hhd⟩, ⟨q7, has⟩, -,
    ⟨q9, hmsg, emsg⟩⟩ := qsig_parts h
  obtain ⟨⟨r1, hxm, exm⟩, hxc, ⟨r3, hla, ela⟩, ⟨r4, hlb, elb⟩, ⟨r5, hlc, elc⟩, ⟨r6, hxp, exp⟩, -, -⟩ :=
    gMsg_parts hmsg
  rw [emsg] at exm hxc ela elb elc exp
  have pre := gPre_spec hpre.1
  rw [epre] at pre
  obtain ⟨hZt, hOt, hZ, hO, hT⟩ := pre
  clear h hpre epre hmsg emsg
  generalize (qsig I p).1 = o at *
  have hj := idx_lt has hg hbits
  have hbd : ∀ q < 256, M.k (I.bd + q) = 0 ∨ M.k (I.bd + q) = 1 := fun q hq => by
    rw [hbits.md q hq]; exact bit_bool _ (Nat.mod_lt _ (by norm_num))
  have hbc : ∀ k < 10, M.k (I.bc + k) = 0 ∨ M.k (I.bc + k) = 1 := by
    obtain ⟨w, hw⟩ := hbits.cs
    exact fun k hk => by rw [hw k hk]; exact bit_bool w (by (clear * - hk; omega))
  have hx := gCheck_spec hZt hOt hck.1 hck.2 hg hZ hO hbd hbc
  rw [range_mdig hbits] at hx
  have hC := checksum_of_pow _ _ hinj hx
  have hdr := header_spec hZt hOt hhd.1 hhd.2 hg hZ hO
  refine wots_sound (σ := sigAt' M.k I.sg) hj (by simp [sigAt']) (by simp [sigAt'])
    (ends := (List.range wotsLen).map fun i => digOfW (lanesW M.k (endc o i))) (by simp)
    (fun i hi => ?_) (cur := fun t => digAt M.k (I.yc + 4 * t)) ?_ (fun t ht => ?_) ?_
  · -- one chain
    simp only [sigAt', List.getElem_map, List.getElem_range]
    by_cases hi' : i < 128
    · rw [wdig_lt _ hi', ← mdig_eq hbits hi']
      obtain ⟨hm, he⟩ := sel_m hcm.1 ecm hZ hO hbd hi'
      have hle : mdig M I i ≤ 3 := by
        unfold mdig; have := bnat_le (M.k (I.bd + 2 * i)); have := bnat_le (M.k (I.bd + 2 * i + 1))
        (clear ecm ela elb elc epa exm exp hC hO hOt hT hZ hZt has hbc hbd hbits hcc hck hcm hdr he hg hhd hi hi' hinj hj hks hla hlb hlc hm hpa hx hxc hxm hxp; omega)
      exact chain_end hle (fun s hs => step_m hks hbits hZ hT hj hxm.1 exm hi' hs) hm he
    · obtain ⟨u, rfl⟩ : ∃ u, i = 128 + u := ⟨i - 128, by (clear * - hi'; omega)⟩
      have hu : u < 5 := by simp [wotsLen] at hi; (clear * - hi; omega)
      rw [← cdig_eq _ hC hu]
      obtain ⟨q, hq, eq⟩ := hcc u hu
      obtain ⟨r, hr, er⟩ := hxc u hu
      obtain ⟨hm, he⟩ := sel_c hq.1 eq hZ hO hbc hu
      have hle : cdig M I u ≤ 3 := by
        unfold cdig; have := bnat_le (M.k (I.bc + 2 * u)); have := bnat_le (M.k (I.bc + 2 * u + 1))
        (clear ecm ela elb elc epa eq er exm exp hC hO hOt hT hZ hZt has hbc hbd hbits hcc hck hcm hdr he hg hhd hi hi' hinj hj hks hla hlb hlc hm hpa hq hr hu hx hxc hxm hxp; omega)
      exact chain_end hle (fun s hs => step_c hks hbits hZ hj hu hr.1 er hs) hm he
  · -- the leaf
    show digAt M.k (I.yc + 4 * 0) = _
    rw [Nat.mul_zero, Nat.add_zero]
    exact leaf_digest hks hbits hZ hj hla.1 ela hlb.1 elb hlc.1 elc
  · -- the walk
    have ht' : t < 16 := by simpa [sigAt', sigHeight] using ht
    show digAt M.k (I.yc + 4 * (t + 1)) = _
    rw [node_digest hks hbits hZ hxp.1 exp ht']
    have hb := hbits.idx_bit t ht'
    unfold Out1 at hb
    have hbool : M.k (I.bi + 1 + t) = 0 ∨ M.k (I.bi + 1 + t) = 1 := by
      rw [hb]; exact bit_bool _ (by (clear * - ht'; omega))
    have hA : (digOfW fun l => (M.k (o.pa.cell (4 + l) t).n).val) =
        if M.k (I.bi + 1 + t) = 1 then digAt M.k (I.sg + 533 + 4 * t) else digAt M.k (I.yc + 4 * t) :=
      digOfW_ite fun l hl => by
        rw [← epa, (path_spec hpa.1 ht' hl hbool).1]
        split_ifs <;> exact kval_congr M (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
    have hB : (digOfW fun l => (M.k (o.pa.cell (8 + l) t).n).val) =
        if M.k (I.bi + 1 + t) = 1 then digAt M.k (I.yc + 4 * t) else digAt M.k (I.sg + 533 + 4 * t) :=
      digOfW_ite fun l hl => by
        rw [← epa, (path_spec hpa.1 ht' hl hbool).2]
        split_ifs <;> exact kval_congr M (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
    have key : M.k (I.bi + 1 + t) = 1 ↔ ¬ ((M.k I.sg).val.toNat / 2 ^ t % 2 = 0) := by
      rw [hb, w64_bit _ (by (clear * - ht'; omega)), ubit_testBit, Nat.testBit_eq_decide_div_mod_eq]
      have h01 : ¬ ((0 : FK) = 1) := by decide
      by_cases hq : (M.k I.sg).val.toNat / 2 ^ t % 2 = 1
      · simp [hq]
      · simp [hq, h01]
    simp only [sigAt', List.getElem_map, List.getElem_range]
    rw [hA, hB]
    by_cases hc : M.k (I.bi + 1 + t) = 1
    · have := key.mp hc
      simp only [hc, ↓reduceIte, this]
    · have : (M.k I.sg).val.toNat / 2 ^ t % 2 = 0 := by
        by_contra hn; exact hc (key.mpr hn)
      simp only [hc, ↓reduceIte, this]
  · -- the root
    show digAt M.k (I.yc + 4 * 16) = digAt M.k I.vk
    unfold digAt
    exact digOfW_congr fun l hl => by
      rw [show I.yc + 4 * 16 + l = I.yc + 64 + l by ring, hdr.2.1 l hl]

end Lvm.QSig
end
-- ===== end of `LvmQSigSig` =====

-- ===== merged from `LvmQSigXs` (GOLF module merge: `LvmQSigXs.lean` is now a stub importing `LvmQSigSound`) =====
section

/-!
# `Q_sig`: the `KS` message lanes are input cells (decision A19)

New for lvm (WP-12). The `KS` rows read their message lanes from the input array `I.xs` (row `r`'s
lane `l` at `I.xs + 17 r + l`); `Q_sig` computes the message lanes consecutively from `o.x0`
(`xcell_eq`) and asserts, gated by the node flag, that they equal the input array (`gXeq`,
`qsig_xeq`). **`qsig_sound_in`** is `qsig_sound` with the `KS` hypothesis on the input array
(`SigKSin`, which does not mention `Q_sig`'s output).
-/

set_option autoImplicit false

namespace Lvm.QSig

open RecursionFast RecursionFast.Keccak Lvm Lvm.Loop Lvm.Loop.Build Lvm.KSponge Lvm.Wots

/-! ## The layout of the message lanes -/

theorem out_bind {α β : Type} (m : BM α) (f : α → BM β) (p : Ptr) :
    ((m >>= f) p).1 = (f (m p).1 (p.adv (m p).2)).1 := rfl

theorem getPtr_apply (p : Ptr) : getPtr p = (p, []) := rfl

/-! The same equations as proof-producing `simp` rules (proofs that are not `rfl`): as `rfl` lemmas
`simp` applies them definitionally and the kernel re-derives each step by unfolding `>>=`, where it
compares the blocks' builders first (1 s each in `qsig_msg`, `qsig_gXeq`). -/

theorem out_bind_eq {α β : Type} (m : BM α) (f : α → BM β) (p : Ptr) :
    ((m >>= f) p).1 = (f (m p).1 (p.adv (m p).2)).1 := (out_bind m f p).trans rfl

theorem getPtr_apply_eq (p : Ptr) : getPtr p = (p, []) := (getPtr_apply p).trans rfl

theorem pure_apply_eq {α : Type} (x : α) (p : Ptr) : (pure x : BM α) p = (x, []) := (pure_apply x p).trans rfl

/-- Every template row writes one `K` cell. -/
def AllK (tpl : List LRow) : Prop := ∀ r ∈ tpl, r.op ≠ .assert0 ∧ r.ty = .K

theorem ltw_allK {tpl : List LRow} (hw : AllK tpl) : ltw .K tpl = tpl.length := by
  have hall : ∀ r ∈ tpl, LRow.w .K r = 1 := fun r hr => by
    obtain ⟨h1, h2⟩ := hw r hr
    obtain ⟨op, ty, args⟩ := r
    simp only at h1 h2; subst h2
    cases op <;> simp_all [LRow.w, Row.w, Row.writes]
  unfold ltw
  rw [List.map_congr_left (g := fun _ => 1) hall]
  simp

theorem loop_cellK {dims : List Nat} {tpl : List LRow} (q : Ptr) (hw : AllK tpl) {t : Nat}
    (jf : Nat) (ht : t < tpl.length) :
    ((loop dims tpl q).1.cell t jf).n = q.k + t + tpl.length * jf :=
  cell_lin1 _ t jf ht hw

theorem loop_advK {dims : List Nat} {tpl : List LRow} (q : Ptr) (hw : AllK tpl) :
    (q.adv (loop dims tpl q).2).k = q.k + tpl.length * 2 ^ dims.sum := by
  have hs : (mkLoop q dims tpl).size = 2 ^ dims.sum := rfl
  show q.k + segsW .K [.blk (mkLoop q dims tpl)] = _
  simp only [segsW_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Seg.w, mkLoop_tw,
    ltw_allK hw, hs, Nat.add_zero]

/-- A sequence of loops of the same size. -/
theorem seqAll_loops {d : List Nat} {tp : Nat → List LRow} {w : Nat} (hw : ∀ u, AllK (tp u))
    (hl : ∀ u, (tp u).length * 2 ^ d.sum = w) :
    ∀ (ls : List Nat) (q : Ptr),
      (q.adv (seqAll (ls.map fun u => loop d (tp u)) q).2).k = q.k + w * ls.length ∧
      ∀ i < ls.length, ∃ q' : Ptr, q'.k = q.k + w * i ∧
        (seqAll (ls.map fun u => loop d (tp u)) q).1.getD i dLoop = (loop d (tp (ls.getD i 0)) q').1
  | [], q => ⟨by simp [seqAll, pure_apply], fun i hi => absurd hi (by simp)⟩
  | u :: ls, q => by
    obtain ⟨ih1, ih2⟩ := seqAll_loops hw hl ls (q.adv (loop d (tp u) q).2)
    rw [List.map_cons, seqAll_cons_apply]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [List.append_nil, Ptr.adv_append, ih1, loop_advK q (hw u), hl u, List.length_cons,
        Nat.mul_succ]
      (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    · cases i with
      | zero => exact ⟨q, by simp, rfl⟩
      | succ i =>
        obtain ⟨q', e1, e2⟩ := ih2 i (by simpa using hi)
        refine ⟨q', ?_, by simpa using e2⟩
        rw [e1, loop_advK q (hw u), hl u, Nat.mul_succ]
        (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)

theorem forN_loops {n : Nat} {d : List Nat} {tp : Nat → List LRow} {w : Nat} (hw : ∀ u, AllK (tp u))
    (hl : ∀ u, (tp u).length * 2 ^ d.sum = w) (q : Ptr) :
    (q.adv (forN n (fun u => loop d (tp u)) q).2).k = q.k + w * n ∧
      ∀ i < n, ∃ q' : Ptr, q'.k = q.k + w * i ∧
        (forN n (fun u => loop d (tp u)) q).1.getD i dLoop = (loop d (tp i) q').1 := by
  obtain ⟨h1, h2⟩ := seqAll_loops hw hl (List.range n) q
  refine ⟨by rw [List.length_range] at h1; exact h1, fun i hi => ?_⟩
  obtain ⟨q', e1, e2⟩ := h2 i (by simpa using hi)
  refine ⟨q', e1, ?_⟩
  rw [show (List.range n).getD i 0 = i by simp [hi]] at e2
  exact e2

theorem stepsTpl_allK (I : SigIn) (Zn : Nat) (T : Opd) (c1 : Nat → UInt64) (xb st : Nat) :
    AllK (stepsTpl I Zn T c1 xb st) := by
  simp only [AllK, stepsTpl, stepLanes, zeroLanes, padLane, List.forall_mem_append,
    List.forall_mem_cons, List.forall_mem_map]
  simp

theorem stepsTpl_len (I : SigIn) (Zn : Nat) (T : Opd) (c1 : Nat → UInt64) (xb st : Nat) :
    (stepsTpl I Zn T c1 xb st).length = 51 := by
  simp [stepsTpl, stepLanes, zeroLanes]

theorem leafA_allK (I : SigIn) : AllK (leafA I) := by
  simp only [AllK, leafA, List.forall_mem_cons]
  simp

theorem leafB_allK (I : SigIn) : AllK (leafB I) := by
  simp only [AllK, leafB, List.forall_mem_cons]
  simp

theorem leafC_allK (I : SigIn) (Zn : Nat) : AllK (leafC I Zn) := by
  simp only [AllK, leafC, zeroLanes, padLane, List.forall_mem_append, List.forall_mem_cons,
    List.forall_mem_map]
  simp

theorem leafC_len (I : SigIn) (Zn : Nat) : (leafC I Zn).length = 30 := by simp [leafC, zeroLanes]

theorem twoLanes_allK (Zn : Nat) (tag : UInt64) (aB bB st : Nat) :
    AllK (twoLanes Zn tag aB bB st) := by
  simp only [AllK, twoLanes, zeroLanes, padLane, List.forall_mem_append, List.forall_mem_cons,
    List.forall_mem_map]
  simp

theorem twoLanes_len (Zn : Nat) (tag : UInt64) (aB bB st : Nat) :
    (twoLanes Zn tag aB bB st).length = 17 := by simp [twoLanes, zeroLanes]

theorem leafStmt_allK (I : SigIn) (Zn : Nat) : AllK (leafStmtLanes I Zn) := by
  simp only [AllK, leafStmtLanes, zeroLanes, padLane, List.forall_mem_append, List.forall_mem_cons,
    List.forall_mem_map]
  simp

theorem leafStmt_len (I : SigIn) (Zn : Nat) : (leafStmtLanes I Zn).length = 17 := by
  simp [leafStmtLanes, zeroLanes]

/-- **The message lanes of `gMsg` at `q` are consecutive from `q.k`.** -/
theorem gMsg_xcell {I : SigIn} {Zn Tb : Nat} {q : Ptr} {o : SigOut} (hm : o.msg = (gMsg I Zn Tb q).1)
    {r l : Nat} (hr : r < 449) (hl : l < 17) : xcell o r l = q.k + 17 * r + l := by
  simp only [gMsg, out_bind, pure_apply] at hm
  obtain ⟨hF, hG⟩ := forN_loops (n := 5) (d := []) (w := 51)
    (tp := fun u => stepsTpl I Zn (oA Zn)
      (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
      (I.bx + 24 * (128 + u)) 0)
    (fun u => stepsTpl_allK _ _ _ _ _ _) (fun u => by simp [stepsTpl_len])
    (q.adv (loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) q).2)
  unfold xcell leafLane
  by_cases h1 : r < 384
  on_goal 1 => rw [if_pos h1]
  on_goal 2 => rw [if_neg h1]; by_cases h2 : r < 399
  on_goal 2 => rw [if_pos h2]
  on_goal 3 => rw [if_neg h2]; by_cases h3 : r < 431
  on_goal 3 => rw [if_pos h3]; by_cases h4 : 17 * (r - 399) + l < 2
  on_goal 3 => rw [if_pos h4]
  on_goal 4 => rw [if_neg h4]; by_cases h5 : 17 * (r - 399) + l < 514
  on_goal 4 => rw [if_pos h5]
  on_goal 5 => rw [if_neg h5]
  on_goal 6 => rw [if_neg h3]; by_cases h6 : r < 447
  on_goal 6 => rw [if_pos h6]
  on_goal 7 => rw [if_neg h6]; by_cases h7 : r = 447
  on_goal 7 => rw [if_pos h7]
  on_goal 8 => rw [if_neg h7]
  all_goals (rw [hm]; dsimp only)
  · rw [loop_cellK _ (stepsTpl_allK _ _ _ _ _ _) _ (by rw [stepsTpl_len]; (clear * - hl; omega)), stepsTpl_len]
    (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q r l; omega))
  · obtain ⟨q', e1, e2⟩ := hG ((r - 384) / 3) (by (clear * - hr h1 h2; omega))
    rw [e2, loop_cellK _ (stepsTpl_allK _ _ _ _ _ _) _ (by rw [stepsTpl_len]; (clear * - hl; omega)), e1,
      loop_advK _ (stepsTpl_allK _ _ _ _ _ _), stepsTpl_len]
    simp only [List.sum_cons, List.sum_nil]
    (clear * - hr h1 h2; omega)
  · rw [loop_cellK _ (leafA_allK I) _ (by simp [leafA]; (clear * - h4; omega)), hF,
      loop_advK _ (stepsTpl_allK _ _ _ _ _ _), stepsTpl_len]
    simp only [List.sum_cons, List.sum_nil]
    (clear * - hr hl h1 h2 h3 h4; omega)
  · rw [loop_cellK _ (leafB_allK I) _ (by simp [leafB]), loop_advK _ (leafA_allK I), hF,
      loop_advK _ (stepsTpl_allK _ _ _ _ _ _), stepsTpl_len]
    simp only [List.sum_cons, List.sum_nil, leafA, leafB, List.length_cons, List.length_nil]
    (clear * - hr h1 h2 h3 h4 h5; omega)
  · rw [loop_cellK _ (leafC_allK I Zn) _ (by rw [leafC_len]; (clear * - hr hl h1 h2 h3 h5; omega)), loop_advK _ (leafB_allK I),
      loop_advK _ (leafA_allK I), hF, loop_advK _ (stepsTpl_allK _ _ _ _ _ _), stepsTpl_len]
    simp only [List.sum_cons, List.sum_nil, leafA, leafB, List.length_cons, List.length_nil]
    (clear * - hr h1 h2 h3 h5; omega)
  · rw [loop_cellK _ (twoLanes_allK _ _ _ _ _) _ (by rw [twoLanes_len]; (clear * - hl; omega)), twoLanes_len,
      loop_advK _ (leafC_allK I Zn), loop_advK _ (leafB_allK I),
      loop_advK _ (leafA_allK I), hF, loop_advK _ (stepsTpl_allK _ _ _ _ _ _), stepsTpl_len, leafC_len]
    simp only [List.sum_cons, List.sum_nil, leafA, leafB, List.length_cons, List.length_nil]
    (clear * - hr h1 h2 h3 h6; omega)
  · rw [loop_cellK _ (leafStmt_allK _ _) _ (by rw [leafStmt_len]; (clear * - hl; omega)), leafStmt_len,
      loop_advK _ (twoLanes_allK _ _ _ _ _), twoLanes_len, loop_advK _ (leafC_allK I Zn),
      loop_advK _ (leafB_allK I), loop_advK _ (leafA_allK I), hF, loop_advK _ (stepsTpl_allK _ _ _ _ _ _),
      stepsTpl_len, leafC_len]
    simp only [List.sum_cons, List.sum_nil, leafA, leafB, List.length_cons, List.length_nil]
    (clear * - h7; omega)
  · rw [loop_cellK _ (twoLanes_allK _ _ _ _ _) _ (by rw [twoLanes_len]; (clear * - hl; omega)), twoLanes_len,
      loop_advK _ (leafStmt_allK _ _), leafStmt_len,
      loop_advK _ (twoLanes_allK _ _ _ _ _), twoLanes_len, loop_advK _ (leafC_allK I Zn),
      loop_advK _ (leafB_allK I), loop_advK _ (leafA_allK I), hF, loop_advK _ (stepsTpl_allK _ _ _ _ _ _),
      stepsTpl_len, leafC_len]
    simp only [List.sum_cons, List.sum_nil, leafA, leafB, List.length_cons, List.length_nil]
    (clear * - hr h1 h2 h3 h6 h7; omega)

theorem qsig_msg (I : SigIn) (p : Ptr) : ∃ q : Ptr, (qsig I p).1.x0 = q.k ∧
    (qsig I p).1.msg = (gMsg I (qsig I p).1.pre.1.n (Tbase (qsig I p).1.pre) q).1 := by
  unfold qsig
  simp only [out_bind_eq, getPtr_apply_eq, pure_apply_eq, Ptr.adv_nil]
  exact ⟨_, rfl, rfl⟩

/-- **KS row `r`'s lane `l` is the cell `x0 + 17 r + l`.** -/
theorem xcell_eq {I : SigIn} {p : Ptr} {r l : Nat} (hr : r < 449) (hl : l < 17) :
    xcell (qsig I p).1 r l = (qsig I p).1.x0 + 17 * r + l := by
  obtain ⟨q, e1, e2⟩ := qsig_msg I p
  rw [e1]
  exact gMsg_xcell e2 hr hl

/-! ## The equality with the input array -/

/-- One `xeqTpl` loop: lane `off + j` of the message equals lane `off + j` of the input array when
the gate is on. -/
theorem xeq_loop {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} {x0 d off : Nat}
    (h : SegsHold c M p (loop [d] (xeqTpl I x0 off) p).2)
    (hA : SegsAssert M p (loop [d] (xeqTpl I x0 off) p).2) (hg : M.k I.flag = 1) :
    ∀ j < 2 ^ d, M.k (x0 + off + j) = M.k (I.xs + off + j) := by
  intro j hj
  have hjf : j < 2 ^ ([d] : List Nat).sum := by simpa using hj
  have hK : OpdK (loop [d] (xeqTpl I x0 off) p).1 (.cur 0) := rfl
  have r := loopK_lin h hjf (t := 0) (by simp [xeqTpl]) rfl rfl rfl
  have a := loopK_as0 hA hjf (t := 1) (by simp [xeqTpl]) rfl hK rfl
  rw [ov_cur M _ hjf 0 rfl, r, ov_oA, ov_oS M _ rfl hj, ov_oS M _ rfl hj, hg] at a
  simp only [one_mul, add_zero] at a
  have := congrArg (· + M.k (I.xs + off + j)) a
  simpa [add_assoc, FK.add_self] using this

/-- **`gXeq`**: the 7,633 message lanes equal the input array when the gate is on. -/
theorem gXeq_spec {c : Ctx} {M : Mem} {q : Ptr} {I : SigIn} {x0 : Nat} (h : Ok c M (gXeq I x0) q)
    (hg : M.k I.flag = 1) : ∀ j < 7633, M.k (x0 + j) = M.k (I.xs + j) := by
  obtain ⟨h, hA⟩ := h
  simp only [gXeq, hold_bind, assert_bind] at h hA
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, -⟩ := hA
  have e0 := xeq_loop h0 a0 hg
  have e1 := xeq_loop h1 a1 hg
  have e2 := xeq_loop h2 a2 hg
  have e3 := xeq_loop h3 a3 hg
  have e4 := xeq_loop h4 a4 hg
  have e5 := xeq_loop h5 a5 hg
  have e6 := xeq_loop h6 a6 hg
  have e7 := xeq_loop h7 a7 hg
  intro j hj
  have key : ∀ off d, (∀ i < 2 ^ d, M.k (x0 + off + i) = M.k (I.xs + off + i)) →
      off ≤ j → j < off + 2 ^ d → M.k (x0 + j) = M.k (I.xs + j) := fun off d e h1 h2 => by
    have := e (j - off) (by (clear * - h1 h2; omega))
    rwa [show x0 + off + (j - off) = x0 + j by (clear * - h1; omega),
      show I.xs + off + (j - off) = I.xs + j by (clear * - h1; omega)] at this
  by_cases k0 : j < 4096
  · exact key 0 12 e0 (by (clear * - hj k0; omega)) (by norm_num; omega)
  by_cases k1 : j < 6144
  · exact key 4096 11 e1 (by (clear * - hj k0 k1; omega)) (by norm_num; omega)
  by_cases k2 : j < 7168
  · exact key 6144 10 e2 (by (clear * - hj k0 k1 k2; omega)) (by norm_num; omega)
  by_cases k3 : j < 7424
  · exact key 7168 8 e3 (by (clear * - hj k0 k1 k2 k3; omega)) (by norm_num; omega)
  by_cases k4 : j < 7552
  · exact key 7424 7 e4 (by (clear * - hj k0 k1 k2 k3 k4; omega)) (by norm_num; omega)
  by_cases k5 : j < 7616
  · exact key 7552 6 e5 (by (clear * - hj k0 k1 k2 k3 k4 k5; omega)) (by norm_num; omega)
  by_cases k6 : j < 7632
  · exact key 7616 4 e6 (by (clear * - hj k0 k1 k2 k3 k4 k5 k6; omega)) (by norm_num; omega)
  · exact key 7632 0 e7 (by (clear * - hj k0 k1 k2 k3 k4 k5 k6; omega)) (by norm_num; omega)

set_option maxRecDepth 100000 in
theorem qsig_gXeq {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : Ok c M (qsig I) p) :
    ∃ q, Ok c M (gXeq I (qsig I p).1.x0) q := by
  unfold qsig at h ⊢
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨o, -, -⟩ := ok_bind' h
  simp only [getPtr_apply_eq, Ptr.adv_nil] at o
  simp only [out_bind_eq, getPtr_apply_eq, pure_apply_eq, Ptr.adv_nil]
  exact ⟨_, o⟩

/-- **The message lanes are the `KS` input lanes** (A19): with the node flag `1`, cell
`x0 + j` equals cell `xs + j` for every `j < 7633`. -/
theorem qsig_xeq {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : Ok c M (qsig I) p)
    (hg : M.k I.flag = 1) : ∀ j < 7633, M.k ((qsig I p).1.x0 + j) = M.k (I.xs + j) := by
  obtain ⟨q, hq⟩ := qsig_gXeq h
  exact gXeq_spec hq hg

/-! ## `qsig_sound` on the input array -/

/-- **The `KS` rows of the signature schedule, on the input array** (`SigKS` with row `r`'s lanes
the cells `I.xs + 17 r + l`). -/
structure SigKSin (I : SigIn) (v : Nat → FK) : Prop where
  step : ∀ r < 399, OneHash v (fun l => I.xs + 17 * r + l) (I.ys + 4 * r)
  leaf : ∃ sIn sOut : Nat → State, sIn 0 = zeroSt ∧
    (∀ u < 32, BlockPerm (xorMsg (sIn u) (laneByte (lanesW v (fun l => I.xs + 17 * (399 + u) + l))))
      (sOut u)) ∧
    (∀ u, u + 1 < 32 → sIn (u + 1) = sOut u) ∧ digAt v I.yc = stDigest (sOut 31)
  path : ∀ t < 16, OneHash v (fun l => I.xs + 17 * (431 + t) + l) (I.yc + 4 * (t + 1))
  ls : OneHash v (fun l => I.xs + 17 * 447 + l) I.yls
  ns : OneHash v (fun l => I.xs + 17 * 448 + l) I.yns

/-- A block's absorption reads only lanes `0 … 16`. -/
theorem xorMsg_lanes {a : State} {v : Nat → FK} {f g : Nat → Nat} (h : ∀ l < 17, v (f l) = v (g l)) :
    xorMsg a (laneByte (lanesW v f)) = xorMsg a (laneByte (lanesW v g)) := by
  have e : rateArr (laneByte (lanesW v f)) = rateArr (laneByte (lanesW v g)) := by
    unfold rateArr
    congr 1
    funext j
    have hj : j.val < 136 := j.2
    simp only [laneByte, lanesW]
    rw [h _ (by (clear * - hj; omega))]
  simp only [xorMsg, e]

theorem oneHash_lanes {v : Nat → FK} {f g : Nat → Nat} {y : Nat} (h : ∀ l < 17, v (f l) = v (g l))
    (hg : OneHash v g y) : OneHash v f y := by
  obtain ⟨s, h1, h2⟩ := hg
  exact ⟨s, by rw [xorMsg_lanes h]; exact h1, h2⟩

/-- `SigKSin` gives `SigKS`. -/
theorem sigKS_of_in {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : Ok c M (qsig I) p)
    (hg : M.k I.flag = 1) (hks : SigKSin I M.k) : SigKS I (qsig I p).1 M.k := by
  have hx : ∀ r < 449, ∀ l < 17, M.k (xcell (qsig I p).1 r l) = M.k (I.xs + 17 * r + l) :=
    fun r hr l hl => by
      rw [xcell_eq hr hl, Nat.add_assoc, qsig_xeq h hg _ (by (clear * - hr hl; omega)), Nat.add_assoc]
  obtain ⟨sIn, sOut, h0, h1, h2, h3⟩ := hks.leaf
  refine ⟨fun r hr => oneHash_lanes (hx r (by (clear * - hr; omega))) (hks.step r hr),
    ⟨sIn, sOut, h0, fun u hu => ?_, h2, h3⟩,
    fun t ht => oneHash_lanes (hx _ (by (clear * - ht; omega))) (hks.path t ht),
    oneHash_lanes (hx _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))) hks.ls, oneHash_lanes (hx _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))) hks.ns⟩
  rw [xorMsg_lanes (hx _ (by (clear * - hu; omega)))]
  exact h1 u hu

end Lvm.QSig
end
-- ===== end of `LvmQSigXs` =====

/-!
# `Q_sig` is sound (BLUEPRINT §4.6, §11 A2, A3)

New for lvm (WP-12). **`qsig_sound`** (the theorem WP-14 consumes): `LvmQSigDefs` states the
hypotheses (`SigKS`, `SigBits`) and the conclusions (`SigOk`, `ChildOk`). **`qsig_sound_in`**: the
same with the `KS` hypothesis on the message input array `I.xs` (`SigKSin`, decision A19), which
`Q_sig` asserts equal to its message lanes (`LvmQSigXs`).
-/

set_option autoImplicit false

namespace Lvm.QSig

open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build

/-- **`Q_sig` is sound.** -/
theorem qsig_sound {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (hln : 1 ≤ I.ln ∧ I.ln ≤ 62) (h : Ok c M (qsig I) p)
    (hg : M.k I.flag = 1) (hks : SigKS I (qsig I p).1 M.k) (hbits : SigBits I (qsig I p).1 M.k)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true ∧ ChildOk I M.k :=
  ⟨qsig_sigOk h hg hks hbits hinj, qsig_child hln h hg hks hbits⟩

/-- **`Q_sig` is sound, `KS` on the input array** (A19). -/
theorem qsig_sound_in {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (hln : 1 ≤ I.ln ∧ I.ln ≤ 62) (h : Ok c M (qsig I) p)
    (hg : M.k I.flag = 1) (hks : SigKSin I M.k) (hbits : SigBits I (qsig I p).1 M.k)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true ∧ ChildOk I M.k :=
  qsig_sound hln h hg (sigKS_of_in h hg hks) hbits hinj

end Lvm.QSig
end BroadLvmQSigSound
