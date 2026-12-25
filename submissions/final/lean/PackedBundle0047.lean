import PackedBundle0010
import Batteries.Data.BitVec

section ScopeLvmKSpongeBits
-- Copied from flock-recursive `FRKeccakBits.lean` lines 1-127 and `digest_ext` (stage K2-LS) for lvm (WP-8) as `LvmKSpongeBits`; namespace FR.KSponge → Lvm.KSponge; the block `Layout` part is not copied.



/-!
# Lanes, bytes and bits: the contract's `State` as the circuit sees it

The contract's state is 25 `UInt64` lanes, lane `i = x + 5y`, a lane the little-endian word of 8
state bytes (`Contract/Hash/Keccak.lean`). The circuit sees **state bit `k < 1600`**: bit `k % 64`
of lane `k / 64`, i.e. bit `k % 8` of state byte `k / 8` (`kblock.py`: "lane x + 5y, bit z
little-endian", state bit `i = 64 (x + 5y) + z`). A rate byte `j < 136` is message bits
`8 j … 8 j + 7`, absorbed into state bits `8 j … 8 j + 7` (`xorMsg_bit`).

* `stBit a k`, `ofBits g` (the state with bit `k` = `g k`), `stBit_ofBits`, `state_ext`;
* `blockLane_bit`, **`xorMsg_bit`**: bit `k` of `xorMsg a m` is `stBit a k ⊕ [k < 1088] ∧ bit k%8 of m (k/8)`;
* `msgOfBits`, `stDigest_bit`: digest byte `e` bit `t` is state bit `8 e + t`.
-/

namespace Lvm
namespace KSponge
open RecursionFast RecursionFast.Keccak

/-! ## State bits -/

/-- **State bit `k`**: bit `k % 64` of lane `k / 64` (`false` past 1600). -/
def stBit (a : State) (k : ℕ) : Bool :=
  if h : k < 1600 then (a[k / 64]'(by omega)).toBitVec.getLsbD (k % 64) else false

/-- The state whose bit `k` is `g k`. -/
def ofBits (g : ℕ → Bool) : State :=
  Vector.ofFn fun i : Fin 25 => ⟨BitVec.ofFnLE fun z : Fin 64 => g (64 * i + z)⟩

theorem stBit_ofBits (g : ℕ → Bool) {k : ℕ} (hk : k < 1600) : stBit (ofBits g) k = g k := by
  simp only [stBit, hk, dite_true, ofBits, Vector.getElem_ofFn, BitVec.getLsbD_ofFnLE,
    Nat.mod_lt _ (show 0 < 64 by decide)]
  congr 1
  omega

/-- Two states are equal when their 1600 bits are. -/
theorem state_ext {a a' : State} (h : ∀ k < 1600, stBit a k = stBit a' k) : a = a' := by
  refine Vector.ext fun i hi => UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun z hz => ?_)
  have := h (64 * i + z) (by omega)
  simp only [stBit, show 64 * i + z < 1600 by omega, dite_true,
    show (64 * i + z) / 64 = i by omega, show (64 * i + z) % 64 = z by omega] at this
  exact this

theorem stBit_zeroSt {k : ℕ} : stBit zeroSt k = false := by
  unfold stBit zeroSt
  split <;> simp

/-! ## Rate bytes into lanes -/

/-- Bit `z` of lane `i` of a block is bit `z % 8` of its byte `8 i + z / 8` (little-endian). -/
theorem blockLane_bit (arr : Array UInt8) (i : ℕ) {z : ℕ} (hz : z < 64) :
    (blockLane arr i).toBitVec.getLsbD z = (arr.getD (8 * i + z / 8) 0).toBitVec.getLsbD (z % 8) := by
  rw [blockLane_unfold]
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    BitVec.getLsbD_or, BitVec.getLsbD_zero, BitVec.ofNat_eq_ofNat,
    BitVec.zero_umod, BitVec.shiftLeft_eq', BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod,
    BitVec.shiftLeft_zero, UInt64.toBitVec_ofNat, BitVec.reduceMod, Bool.false_or]
  have L : ∀ (x : BitVec 8) (s k : ℕ), s = 8 * k → k < 8 →
      (BitVec.setWidth 64 x <<< (s % 18446744073709551616)).getLsbD z =
        (decide (z / 8 = k) && x.getLsbD (z % 8)) := by
    intro x s k hs hk
    subst hs
    rw [Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h : z / 8 = k
    · rw [show z - 8 * k = z % 8 by omega]
      simp [h, hz, show ¬ z < 8 * k by omega, show z % 8 < 64 by omega]
    · rcases Nat.lt_or_ge z (8 * k) with h1 | h1
      · simp [h, h1]
      · simp [h, BitVec.getLsbD_of_ge x _ (show 8 ≤ z - 8 * k by omega)]
  have L0 : ∀ (x : BitVec 8), (BitVec.setWidth 64 x).getLsbD z =
      (decide (z / 8 = 0) && x.getLsbD (z % 8)) := by
    intro x
    rw [BitVec.getLsbD_setWidth]
    by_cases h : z < 8
    · simp [h, hz, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · simp [hz, show ¬ z / 8 = 0 by omega, BitVec.getLsbD_of_ge x z (by omega)]
  rw [L0, L _ 8 1 rfl (by decide), L _ 16 2 rfl (by decide), L _ 24 3 rfl (by decide),
    L _ 32 4 rfl (by decide), L _ 40 5 rfl (by decide), L _ 48 6 rfl (by decide),
    L _ 56 7 rfl (by decide)]
  have hq : z / 8 < 8 := by omega
  generalize z / 8 = q at hq ⊢
  generalize z % 8 = r
  interval_cases q <;> simp only [Nat.reduceEqDiff, decide_false, decide_true, Bool.false_and,
    Bool.true_and, Bool.false_or, Bool.or_false, Nat.add_zero]

/-- **Absorbing, bit by bit**: state bit `k` of `xorMsg a m` is `stBit a k`, XORed for `k < 1088`
with bit `k % 8` of rate byte `k / 8`. -/
theorem xorMsg_bit (a : State) (m : ℕ → UInt8) {k : ℕ} (hk : k < 1600) :
    stBit (xorMsg a m) k =
      (stBit a k ^^ (decide (k < 1088) && (m (k / 8)).toBitVec.getLsbD (k % 8))) := by
  simp only [stBit, hk, dite_true, xorMsg, Vector.getElem_ofFn, UInt64.toBitVec_xor,
    BitVec.getLsbD_xor]
  congr 1
  rw [blockLane_bit _ _ (Nat.mod_lt _ (by decide)), rateArr_getD,
    show 8 * (k / 64) + k % 64 / 8 = k / 8 by omega, show k % 64 % 8 = k % 8 by omega]
  by_cases h : k < 1088
  · rw [ite_eq_left (by simp only [rate]; omega)]; simp [h]
  · rw [ite_eq_right (by simp only [rate]; omega)]; simp [h]

/-- The bytes whose bit `8 j + t` is `g (8 j + t)`. -/
def msgOfBits (g : ℕ → Bool) : ℕ → UInt8 :=
  fun j => ⟨BitVec.ofFnLE fun t : Fin 8 => g (8 * j + t)⟩

theorem msgOfBits_bit (g : ℕ → Bool) (j : ℕ) {t : ℕ} (ht : t < 8) :
    (msgOfBits g j).toBitVec.getLsbD t = g (8 * j + t) := by
  simp [msgOfBits, ht]

/-- A state given bitwise as `g₀ ⊕ [k < 1088] g₁` is `g₀`'s state with `g₁`'s bytes absorbed. -/
theorem ofBits_eq_xorMsg {g g₀ g₁ : ℕ → Bool}
    (h : ∀ k < 1600, g k = (g₀ k ^^ (decide (k < 1088) && g₁ k))) :
    ofBits g = xorMsg (ofBits g₀) (msgOfBits g₁) := by
  refine state_ext fun k hk => ?_
  rw [xorMsg_bit _ _ hk, stBit_ofBits _ hk, stBit_ofBits _ hk, h k hk,
    msgOfBits_bit _ _ (Nat.mod_lt _ (by decide)), show 8 * (k / 8) + k % 8 = k by omega]

theorem xorMsg_zero (a : State) : xorMsg a (fun _ => 0) = a :=
  state_ext fun k hk => by rw [xorMsg_bit _ _ hk]; simp

/-! ## The digest of a state -/

theorem stDigest_eq_outBytes (a : State) : stDigest a = outBytes (S25.ofVec a) := by
  rw [outBytes_eq, S25.toVec_ofVec]; rfl

/-- Digest byte `e` is byte `e % 8` of lane `e / 8`. -/
theorem stDigest_getElem (a : State) {e : ℕ} (he : e < 32) :
    (stDigest a)[e] = (a[e / 8]'(by omega) >>> (8 * (e % 8)).toUInt64).toUInt8 := by
  rw [stDigest_eq_outBytes]
  interval_cases e <;> rfl

/-- **Digest byte `e` bit `t` is state bit `8 e + t`.** -/
theorem stDigest_bit (a : State) {e t : ℕ} (he : e < 32) (ht : t < 8) :
    (stDigest a)[e].toBitVec.getLsbD t = stBit a (8 * e + t) := by
  rw [stDigest_getElem _ he, stBit, dite_eq_left (show 8 * e + t < 1600 by omega)]
  simp only [show (8 * e + t) / 64 = e / 8 by omega, show (8 * e + t) % 64 = 8 * (e % 8) + t by omega]
  have hn : e % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize e % 8 = n at hn ⊢
  simp only [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight,
    decide_eq_true ht, Bool.true_and, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  have h8 : ∀ n < 8, ((8 * n).toUInt64.toBitVec % 64).toNat = 8 * n := by decide
  rw [h8 n hn]

/-- Two digests are equal when their bits are. -/
theorem digest_ext {d d' : Digest}
    (h : ∀ e (he : e < 32), ∀ t < 8, d[e].toBitVec.getLsbD t = d'[e].toBitVec.getLsbD t) :
    d = d' :=
  Vector.ext fun e he => UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun t ht => h e he t ht)

end KSponge
end Lvm

end ScopeLvmKSpongeBits

section ScopeLvmKSpongeDigests
-- Copied from flock-recursive `FRKeccakDigests.lean` (stage K2-LS) for lvm (WP-8) as `LvmKSpongeDigests`; namespace FR.KSponge → Lvm.KSponge.


-- (GOLF2: 4 declarations that `certified` does not use moved verbatim to `LvmVEqWireOff`, outside its import closure.)

/-!
# The contract's digests from chains of permutation blocks

What the node hashes in-circuit (K0-DES §3.4), each as "blocks that are `BlockPerm`s of their input
XOR their rate bytes, with these bytes ⇒ the contract's digest". The bytes are stated pointwise, as
the block kinds pin them (tags, `padAt`) and as the slots carry them (digests, `enc64` words).

One block from the zero state (`absorb_one`; the kinds `chain`, `w43`, `hash41`, `hash65`):
* `chainStep_block` (33 B), `wotsStep_block` (43 B), `leafStmt_block` (41 B),
  `nodeStmt_block`, `sigNode_block` (65 B).

Streams (`absorb_sound`, `absorb_whole`):
* `traceDigest_whole`: `q` whole blocks carrying `0x54 ‖ traceBytes tr` (`136 q` bytes) and a final
  pad block give `traceDigest tr`; `traceDigest_272` is the node's case `q = 2k` (streams of
  `272 k` bytes, the pad block even);
* `wotsLeaf_stream`: 32 blocks carrying `0x4B ‖ enc64 j ‖ end₀ ‖ … ‖ end₁₃₂` (4,265 B, the last block
  `tail 49`) give `wotsLeaf j ends`; `wotsLeaf_bytes` gives the stream from the per-end bytes
  (end `i` byte `k` at stream offset `9 + 32 i + k`); `padOk_iff_tail` the tail block's pins.

The digest-level selections (`wots_chain_sound`, `sigRoot_bits`, `wots_sound` in `FRWots`) are
hash-agnostic and take these digests as they are.
-/

namespace Lvm
namespace KSponge
open RecursionFast RecursionFast.Keccak

/-! ## Byte access helpers -/

theorem getD_app (l₁ l₂ : List UInt8) (q : ℕ) :
    (l₁ ++ l₂).getD q 0 = if q < l₁.length then l₁.getD q 0 else l₂.getD (q - l₁.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega)]

theorem getElem_eq_getD (l : List UInt8) {p : ℕ} (h : p < l.length) : l[p] = l.getD p 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_cons0 (a : UInt8) (l : List UInt8) (q : ℕ) :
    (a :: l).getD q 0 = if q = 0 then a else l.getD (q - 1) 0 := by
  cases q <;> simp

theorem digest_getD (d : Digest) {k : ℕ} (hk : k < 32) : d.toList.getD k 0 = d[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem enc64_getD (n : ℕ) {k : ℕ} (hk : k < 8) : (enc64 n).getD k 0 = (n / 256 ^ k).toUInt8 := by
  rw [enc64, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hk, dite_true, Option.getD_some]

@[simp] theorem enc64_length (n : ℕ) : (enc64 n).length = 8 := by simp [enc64]

/-! ## One block -/

/-- **A leaf item block** (probe port of the chain step block): rate bytes `tagItem ‖ d ‖ pad`
from the zero state output `leafItem d`. -/
theorem leafItem_block (d : Digest) (m : ℕ → UInt8) (sOut : State)
    (h0 : m 0 = tagItem) (hd : ∀ k (hk : k < 32), m (1 + k) = d[k])
    (hpad : ∀ q, 33 ≤ q → q < rate → m q = padAt 33 q)
    (hperm : BlockPerm (xorMsg zeroSt m) sOut) : stDigest sOut = leafItem d := by
  refine absorb_one _ (by simp [rate]) m sOut (fun q hq => ?_) (by simpa using hpad) hperm
  simp only [List.length_cons, Vector.length_toList] at hq
  rw [getD_cons0]
  split
  · subst_vars; exact h0
  · rw [digest_getD _ (by (clear * - hq; omega)), ← hd _ (by (clear * - hq; omega))]; congr 1; (clear h0 hd hpad hperm; omega)

/-- **A WOTS chain step block** (kind `w43 i s`): rate bytes
`tagWots ‖ enc64 j ‖ i ‖ s ‖ x ‖ pad` from the zero state output `wotsStep j i s x`. -/
theorem wotsStep_block (j i s : ℕ) (x : Digest) (m : ℕ → UInt8) (sOut : State)
    (h0 : m 0 = tagWots) (hj : ∀ k < 8, m (1 + k) = (j / 256 ^ k).toUInt8)
    (hi : m 9 = i.toUInt8) (hs : m 10 = s.toUInt8) (hx : ∀ k (hk : k < 32), m (11 + k) = x[k])
    (hpad : ∀ q, 43 ≤ q → q < rate → m q = padAt 43 q)
    (hperm : BlockPerm (xorMsg zeroSt m) sOut) : stDigest sOut = wotsStep j i s x := by
  refine absorb_one _ (by simp [rate]) m sOut (fun q hq => ?_) (by simpa using hpad) hperm
  simp only [List.length_cons, List.length_append, enc64_length, Vector.length_toList,
    List.length_nil] at hq
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  rw [getD_cons0]
  by_cases q0 : q = 0
  · subst q0; simpa using h0
  rw [ite_eq_right q0, getD_app, enc64_length]
  by_cases q9 : q - 1 < 8
  · rw [ite_eq_left q9, enc64_getD _ q9, ← hj _ q9]
    congr 1; (clear * - hq q0 q9; omega)
  rw [ite_eq_right q9, getD_cons0]
  by_cases q9' : q - 1 - 8 = 0
  · rw [ite_eq_left q9', show q = 9 by (clear * - hq q9 q9'; omega), hi]
  rw [ite_eq_right q9', getD_cons0]
  by_cases q10 : q - 1 - 8 - 1 = 0
  · rw [ite_eq_left q10, show q = 10 by (clear * - hq q9' q10; omega), hs]
  rw [ite_eq_right q10, digest_getD _ (by (clear * - hq; omega)), ← hx _ (by (clear * - hq; omega))]
  congr 1; (clear * - hq q10; omega)

/-- **A leaf statement block** (kind `hash41`): rate bytes `tagLeaf ‖ h ‖ enc64 n ‖ pad` from the
zero state output `leafStmt h n`. -/
theorem leafStmt_block (h : Digest) (n : ℕ) (m : ℕ → UInt8) (sOut : State)
    (h0 : m 0 = tagLeaf) (hh : ∀ k (hk : k < 32), m (1 + k) = h[k])
    (hn : ∀ k < 8, m (33 + k) = (n / 256 ^ k).toUInt8)
    (hpad : ∀ q, 41 ≤ q → q < rate → m q = padAt 41 q)
    (hperm : BlockPerm (xorMsg zeroSt m) sOut) : stDigest sOut = leafStmt h n := by
  refine absorb_one _ (by simp [rate]) m sOut (fun q hq => ?_) (by simpa using hpad) hperm
  simp only [List.length_cons, List.length_append, enc64_length, Vector.length_toList] at hq
  rw [List.cons_append, getD_cons0]
  by_cases q0 : q = 0
  · subst q0; simpa using h0
  rw [ite_eq_right q0, getD_app, Vector.length_toList]
  by_cases q33 : q - 1 < 32
  · rw [ite_eq_left q33, digest_getD _ q33, ← hh _ q33]
    congr 1; (clear * - hq q0 q33; omega)
  rw [ite_eq_right q33, enc64_getD _ (by (clear * - hq; omega)), ← hn _ (by (clear * - hq; omega))]
  congr 1; (clear * - hq q33; omega)

/-- Two digests after a tag (`nodeStmt`, `sigNode`). -/
theorem two_block (tag : UInt8) (l r : Digest) (m : ℕ → UInt8) (sOut : State)
    (h0 : m 0 = tag) (hl : ∀ k (hk : k < 32), m (1 + k) = l[k]) (hr : ∀ k (hk : k < 32), m (33 + k) = r[k])
    (hpad : ∀ q, 65 ≤ q → q < rate → m q = padAt 65 q)
    (hperm : BlockPerm (xorMsg zeroSt m) sOut) :
    stDigest sOut = keccakDigest (tag :: l.toList ++ r.toList) := by
  refine absorb_one _ (by simp [rate]) m sOut (fun q hq => ?_) (by simpa using hpad) hperm
  simp only [List.length_cons, List.length_append, Vector.length_toList] at hq
  rw [List.cons_append, getD_cons0]
  by_cases q0 : q = 0
  · subst q0; simpa using h0
  rw [ite_eq_right q0, getD_app, Vector.length_toList]
  by_cases q33 : q - 1 < 32
  · rw [ite_eq_left q33, digest_getD _ q33, ← hl _ q33]
    congr 1; (clear * - hq q0 q33; omega)
  rw [ite_eq_right q33, digest_getD _ (by (clear * - hq; omega)), ← hr _ (by (clear * - hq; omega))]
  congr 1; (clear * - hq q33; omega)

/-- **A node statement block** (kind `hash65 tagNode`): `tagNode ‖ c₁ ‖ c₂ ‖ pad` ⇒
`nodeStmt c₁ c₂`. -/
theorem nodeStmt_block (c₁ c₂ : Digest) (m : ℕ → UInt8) (sOut : State)
    (h0 : m 0 = tagNode) (h₁ : ∀ k (hk : k < 32), m (1 + k) = c₁[k]) (h₂ : ∀ k (hk : k < 32), m (33 + k) = c₂[k])
    (hpad : ∀ q, 65 ≤ q → q < rate → m q = padAt 65 q)
    (hperm : BlockPerm (xorMsg zeroSt m) sOut) : stDigest sOut = nodeStmt c₁ c₂ :=
  two_block _ _ _ m sOut h0 h₁ h₂ hpad hperm

/-- **A signature Merkle node block** (kind `hash65 tagSigNode`): `tagSigNode ‖ l ‖ r ‖ pad` ⇒
`sigNode l r`. -/
theorem sigNode_block (l r : Digest) (m : ℕ → UInt8) (sOut : State)
    (h0 : m 0 = tagSigNode) (hl : ∀ k (hk : k < 32), m (1 + k) = l[k]) (hr : ∀ k (hk : k < 32), m (33 + k) = r[k])
    (hpad : ∀ q, 65 ≤ q → q < rate → m q = padAt 65 q)
    (hperm : BlockPerm (xorMsg zeroSt m) sOut) : stDigest sOut = sigNode l r :=
  two_block _ _ _ m sOut h0 hl hr hpad hperm

/-! ## The trace digest -/

/-! ## The WOTS key leaf -/

/-- **The WOTS key leaf** (32 blocks, 4,265 bytes, the last block the `tail 49` kind). -/
theorem wotsLeaf_stream (j : ℕ) (ends : List Digest)
    (m : ℕ → ℕ → UInt8) (sIn sOut : ℕ → State)
    (hstart : sIn 0 = zeroSt)
    (hperm : ∀ i < 32, BlockPerm (xorMsg (sIn i) (m i)) (sOut i))
    (hlink : ∀ i, i + 1 < 32 → sIn (i + 1) = sOut i)
    (hpad : PadOk m 4265)
    (hmsg : streamOf m 4265 = tagWotsLeaf :: enc64 j ++ ends.flatMap Vector.toList) :
    stDigest (sOut 31) = wotsLeaf j ends := by
  have := absorb_sound 4265 m sIn sOut hstart (fun i hi => hperm i (by simpa [nBlk, rate] using hi))
    (fun i hi => hlink i (by simpa [nBlk, rate] using hi)) hpad
  rw [hmsg] at this
  exact this

theorem flatMap_digest_getD (ends : List Digest) {i k : ℕ} (hi : i < ends.length) (hk : k < 32) :
    (ends.flatMap Vector.toList).getD (32 * i + k) 0 = (ends[i])[k] := by
  induction ends generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    rw [List.flatMap_cons, getD_app, Vector.length_toList]
    cases i with
    | zero => simp [hk]
    | succ i =>
      rw [ite_eq_right (by (clear * - hk; omega)), show 32 * (i + 1) + k - 32 = 32 * i + k by (clear * - hk; omega),
        ih (by simpa using hi)]
      simp

theorem flatMap_digest_length (ends : List Digest) :
    (ends.flatMap Vector.toList).length = 32 * ends.length := by
  induction ends with
  | nil => simp
  | cons e es ih => simp [List.length_flatMap] at ih ⊢; (clear * - es ih; omega)

/-- **The key leaf's bytes**, pointwise: stream byte 0 is the tag, bytes `1 … 8` are `enc64 j`, and
byte `k` of end `i` is at offset `9 + 32 i + k` (the mirrors' `133` ends, K0-DES §3.4). -/
theorem wotsLeaf_bytes (j : ℕ) (ends : List Digest) (hlen : ends.length = wotsLen)
    (m : ℕ → ℕ → UInt8) (h0 : m 0 0 = tagWotsLeaf)
    (hj : ∀ k < 8, m ((1 + k) / rate) ((1 + k) % rate) = (j / 256 ^ k).toUInt8)
    (he : ∀ i (hi : i < wotsLen), ∀ k (hk : k < 32),
      m ((9 + 32 * i + k) / rate) ((9 + 32 * i + k) % rate) = (ends[i]'(hlen ▸ hi))[k]) :
    streamOf m 4265 = tagWotsLeaf :: enc64 j ++ ends.flatMap Vector.toList := by
  have hl := flatMap_digest_length ends
  rw [hlen] at hl
  apply List.ext_getElem
  · rw [streamOf_length]; simp [hl, wotsLen]
  intro p h1 h2
  rw [getElem_eq_getD, getElem_eq_getD]
  rw [streamOf_length] at h1
  rw [streamOf_getD _ _ h1, List.cons_append, getD_cons0]
  by_cases p0 : p = 0
  · subst p0; simpa using h0
  rw [ite_eq_right p0, getD_app, enc64_length]
  by_cases p9 : p - 1 < 8
  · rw [ite_eq_left p9, enc64_getD _ p9, ← hj _ p9]
    congr 2 <;> (clear * - h1 p0 p9; omega)
  rw [ite_eq_right p9]
  have hi : (p - 9) / 32 < wotsLen := by simp only [wotsLen]; (clear * - h1; omega)
  rw [show p - 1 - 8 = 32 * ((p - 9) / 32) + (p - 9) % 32 by (clear * - h1; omega),
    flatMap_digest_getD _ (by rw [hlen]; exact hi) (Nat.mod_lt _ (by decide)),
    ← he _ hi _ (Nat.mod_lt _ (by decide))]
  congr 2 <;> (clear * - h1 p9; omega)

end KSponge
end Lvm

end ScopeLvmKSpongeDigests
