/-
  EV-HPQ2 Submodule 2E: `HPQ2B32` — consolidated B32 = GF(2^32) subfield basis, domain,
  novel polynomial basis, message/code facts, XIR coordinate-change machine ops, static
  well-formedness checkers, and `every` L1 (ptK) -> L2 (B32) transition bridge (`WtEB32`,
  `tailE2_L1toL2`, `lowMsgF_sum_novelF_b32`).
  Consolidated from stage_cand2_ship `Subfield32{Basis,Domain,Inverse,Novel,Message,Code,Machine,MachineOps,Static}`
  for zero filename collisions and minimal file count against `every` (<= 1,024 files, <= 32 MiB).
-/
import LvmNovelBasis
import LvmRS
import LvmFieldFacts
import LvmXDec
import Lvm6WhirPos
import Lvm6WhirLevel
import Lvm6WhirFinal
import Lvm6WhirWeights
import Lvm6WhirWok
import Lvm6WhirLanes
import Lvm6FDSemBase
import Lvm6FDSemLane
import Lvm6FDSemLam
import LvmXLoop
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

set_option autoImplicit false


-- ===== Subfield32Basis.lean =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Lvm6.Subfield32
open LeanVM.Parameters

/-- Add the indicated source bit into a set of target bits. The target mask omits the source, so the same operation reverses it. -/
structure Shear where
  bit : Nat
  targets : Nat
  deriving DecidableEq, Repr

namespace Shear

def Good (s : Shear) : Prop := s.targets < 2^64 ∧ s.targets.testBit s.bit = false
instance (s : Shear) : Decidable s.Good := inferInstanceAs (Decidable (_ ∧ _))

def run (s : Shear) (a : Nat) : Nat := if a.testBit s.bit then a ^^^ s.targets else a

theorem invol (s : Shear) (hg : s.Good) (a : Nat) : s.run (s.run a) = a := by
  unfold run
  cases h : a.testBit s.bit <;> simp [h, Nat.testBit_xor, hg.2, Nat.xor_assoc]

theorem additive (s : Shear) (a b : Nat) : s.run (a ^^^ b) = s.run a ^^^ s.run b := by
  unfold run
  cases h : a.testBit s.bit <;> cases k : b.testBit s.bit <;> simp [h,k,Nat.testBit_xor]
  all_goals
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> cases s.targets.testBit i <;> decide

theorem bounded (s : Shear) (hg : s.Good) {a : Nat} (ha : a < 2^64) : s.run a < 2^64 := by
  unfold run
  split
  · exact Nat.xor_lt_two_pow ha hg.1
  · exact ha

end Shear

def change : List Shear → Nat → Nat
  | [], a => a
  | s::ss, a => change ss (s.run a)

theorem change_inj {ss : List Shear} (hg : ∀ s ∈ ss, s.Good) : Function.Injective (change ss) := by
  induction ss with
  | nil => exact fun _ _ eq => eq
  | cons s ss ih =>
    intro a b h
    have hs := hg s (by simp)
    have h' : s.run a = s.run b := ih (fun v hv => hg v (by simp [hv])) h
    simpa [s.invol hs] using congrArg s.run h'

theorem change_xor (ss : List Shear) (a b : Nat) : change ss (a ^^^ b) = change ss a ^^^ change ss b := by
  induction ss generalizing a b with
  | nil => rfl
  | cons s ss ih => simp only [change, Shear.additive, ih]

theorem change_bounded {ss : List Shear} (hg : ∀ s ∈ ss, s.Good) {a : Nat} (ha : a < 2^64) :
    change ss a < 2^64 := by
  induction ss generalizing a with
  | nil => exact ha
  | cons s ss ih =>
    exact ih (fun v hv => hg v (by simp [hv])) (s.bounded (hg s (by simp)) ha)

end Lvm6.Subfield32
end


-- ===== Subfield32Domain.lean =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 80000000

namespace Lvm6.Subfield32
open LeanVM.Parameters

/-- A circuit for the 64 input basis vectors. The first 32 are the powers of
the norm of the polynomial generator and the second 32 their multiples by that generator. -/
def gates : List Shear := [
  ⟨63,0x12af9beef67bc658⟩, ⟨62,0x3b3de32c87c7d66b⟩, ⟨62,0x8000000000000000⟩,
  ⟨63,0x4000000000000000⟩, ⟨62,0x8000000000000000⟩, ⟨61,0x049bdf9582e01b65⟩,
  ⟨61,0x8000000000000000⟩, ⟨63,0x2000000000000000⟩, ⟨61,0x8000000000000000⟩,
  ⟨60,0x6656cfdeaf9196fc⟩, ⟨59,0xa670d41b1fb2478e⟩, ⟨59,0x1000000000000000⟩,
  ⟨60,0x0800000000000000⟩, ⟨59,0x1000000000000000⟩, ⟨58,0x708dc55ba0507ea2⟩,
  ⟨57,0x4093e687ae4d84d9⟩, ⟨57,0x1000000000000000⟩, ⟨60,0x0200000000000000⟩,
  ⟨57,0x1000000000000000⟩, ⟨56,0xf0dbba3bfd2e0782⟩, ⟨55,0x7004ec53905692b8⟩,
  ⟨54,0xc017202fabd95165⟩, ⟨54,0x0200000000000000⟩, ⟨57,0x0040000000000000⟩,
  ⟨54,0x0200000000000000⟩, ⟨53,0x1e1fde10318d7d43⟩, ⟨53,0x0080000000000000⟩,
  ⟨55,0x0020000000000000⟩, ⟨53,0x0080000000000000⟩, ⟨52,0xddcab3d824d03b03⟩,
  ⟨52,0x0020000000000000⟩, ⟨53,0x0010000000000000⟩, ⟨52,0x0020000000000000⟩,
  ⟨51,0xda06ac76e718df3f⟩, ⟨51,0x0100000000000000⟩, ⟨56,0x0008000000000000⟩,
  ⟨51,0x0100000000000000⟩, ⟨50,0x6730924f4e0342d3⟩, ⟨49,0x1111f5427a4e988e⟩,
  ⟨48,0x643af8ef942ff51e⟩, ⟨47,0x5b71142b057933f5⟩, ⟨46,0x336d38b9b2e15b51⟩,
  ⟨46,0x0000800000000000⟩, ⟨47,0x0000400000000000⟩, ⟨46,0x0000800000000000⟩,
  ⟨45,0x428c83552bbdd0f4⟩, ⟨45,0x0000400000000000⟩, ⟨46,0x0000200000000000⟩,
  ⟨45,0x0000400000000000⟩, ⟨44,0x84d1490a3ab75ed7⟩, ⟨43,0xeb31479b0152cbea⟩,
  ⟨42,0x4660f1a955f74db8⟩, ⟨42,0x0000080000000000⟩, ⟨43,0x0000040000000000⟩,
  ⟨42,0x0000080000000000⟩, ⟨41,0x2120b9e6759acd7c⟩, ⟨41,0x0000040000000000⟩,
  ⟨42,0x0000020000000000⟩, ⟨41,0x0000040000000000⟩, ⟨40,0xa0bc90378f63c51a⟩,
  ⟨39,0xe463a869f91f4107⟩, ⟨38,0x167c4c217f7f3073⟩, ⟨37,0xff47a1161defe440⟩,
  ⟨37,0x0000004000000000⟩, ⟨38,0x0000002000000000⟩, ⟨37,0x0000004000000000⟩,
  ⟨36,0x21143ae2608d1ab7⟩, ⟨35,0xb7b0ef567f3a6778⟩, ⟨34,0x196721220460cfef⟩,
  ⟨33,0x25f8b141b3faa2ef⟩, ⟨33,0x0000002000000000⟩, ⟨37,0x0000000200000000⟩,
  ⟨33,0x0000002000000000⟩, ⟨32,0xf806cc64209b7f72⟩, ⟨32,0x0000000200000000⟩,
  ⟨33,0x0000000100000000⟩, ⟨32,0x0000000200000000⟩, ⟨31,0xeb55548e2eb8fd33⟩,
  ⟨30,0x5fcdda7a1b3e30f8⟩, ⟨30,0x0000000100000000⟩, ⟨32,0x0000000040000000⟩,
  ⟨30,0x0000000100000000⟩, ⟨29,0xf35117b55ed28961⟩, ⟨28,0x1226616ccc8ba7ee⟩,
  ⟨28,0x0000000020000000⟩, ⟨29,0x0000000010000000⟩, ⟨28,0x0000000020000000⟩,
  ⟨27,0x47db9f5542597c6c⟩, ⟨27,0x0000000020000000⟩, ⟨29,0x0000000008000000⟩,
  ⟨27,0x0000000020000000⟩, ⟨26,0x1aef05231192fcf4⟩, ⟨25,0x0028abb751b2cf71⟩,
  ⟨25,0x0000000004000000⟩, ⟨26,0x0000000002000000⟩, ⟨25,0x0000000004000000⟩,
  ⟨24,0xfc6959c70009a196⟩, ⟨24,0x0000000004000000⟩, ⟨26,0x0000000001000000⟩,
  ⟨24,0x0000000004000000⟩, ⟨23,0xad3bc36ba6541dba⟩, ⟨23,0x0000000001000000⟩,
  ⟨24,0x0000000000800000⟩, ⟨23,0x0000000001000000⟩, ⟨22,0xeedc4d468333ade7⟩,
  ⟨22,0x0000000000800000⟩, ⟨23,0x0000000000400000⟩, ⟨22,0x0000000000800000⟩,
  ⟨21,0xe9e48c215fcf8371⟩, ⟨20,0x4ad8070886ec2dfb⟩, ⟨19,0x519f464174425f9b⟩,
  ⟨18,0xe3f01d136cf2f06f⟩, ⟨18,0x0000000000080000⟩, ⟨19,0x0000000000040000⟩,
  ⟨18,0x0000000000080000⟩, ⟨17,0x51802c30ff08e5c7⟩, ⟨17,0x0000000000040000⟩,
  ⟨18,0x0000000000020000⟩, ⟨17,0x0000000000040000⟩, ⟨16,0x1eb7ab909350613d⟩,
  ⟨15,0x4a2a61a3ad187e01⟩, ⟨15,0x0000000000020000⟩, ⟨17,0x0000000000008000⟩,
  ⟨15,0x0000000000020000⟩, ⟨14,0xbc155d0fa48cade1⟩, ⟨13,0x0d688647bf95d315⟩,
  ⟨12,0x04e2febc91f3e2b5⟩, ⟨11,0xa54b5ecb964e0438⟩, ⟨10,0x1d2db6f747a040ba⟩,
  ⟨10,0x0000000000002000⟩, ⟨13,0x0000000000000400⟩, ⟨10,0x0000000000002000⟩,
  ⟨9,0x0d5462c39713b04c⟩, ⟨9,0x0000000000000800⟩, ⟨11,0x0000000000000200⟩,
  ⟨9,0x0000000000000800⟩, ⟨8,0xa540d14a0b64661e⟩, ⟨7,0xee00e1bba9601633⟩,
  ⟨6,0xad24c1983a866400⟩, ⟨6,0x0000000000000200⟩, ⟨9,0x0000000000000040⟩,
  ⟨6,0x0000000000000200⟩, ⟨5,0x55861414a2165416⟩, ⟨5,0x0000000000000100⟩,
  ⟨8,0x0000000000000020⟩, ⟨5,0x0000000000000100⟩, ⟨4,0x58ac9a23d208ac41⟩,
  ⟨3,0x5c79d7311f0ac940⟩, ⟨3,0x0000000000000010⟩, ⟨4,0x0000000000000008⟩,
  ⟨3,0x0000000000000010⟩, ⟨2,0x5d57376e5f9a7d02⟩, ⟨2,0x0000000000000008⟩,
  ⟨3,0x0000000000000004⟩, ⟨2,0x0000000000000008⟩, ⟨1,0xb8c446ceee050a08⟩
]

theorem gates_good : ∀ s ∈ gates, s.Good := by
  have hs : gates.all (fun s => decide s.Good) = true := by decide
  intro s h
  exact of_decide_eq_true (List.all_eq_true.mp hs s h)

def encode (v : Nat) : Nat := change gates v
def point (v : Nat) : K := K.ofBits (encode v)

theorem encode_injective : Function.Injective encode := change_inj gates_good

theorem encode_bounded {a : Nat} (h : a < 2^64) : encode a < 2^64 := change_bounded gates_good h

theorem point_injOn : Set.InjOn point (Set.Iio (2^64)) := by
  intro a ha b hb h
  apply encode_injective
  exact LeanVM.Protocol.Whir.ofBits_injOn (encode_bounded ha) (encode_bounded hb) h

theorem point_xor (a b : Nat) : point (a ^^^ b) = point a + point b := by
  rw [point, encode, change_xor, LeanVM.Protocol.Whir.ofBits_xor]
  rfl

@[simp] theorem point_zero : point 0 = 0 := by decide
@[simp] theorem point_one : point 1 = 1 := by decide

/-- Concrete images of the coordinate vectors, matching the independent producer and its wire codec. -/
def coordinates : Array Nat := #[
  0x0000000000000001, 0xb8c446ceee050a0a, 0xe59371a0b19f7702, 0x5c79d7311f0ac950,
  0x58ac9a23d208ac45, 0x507db9592f84844d, 0xad24c1983a866600, 0x5e15840fbae936c3,
  0xfcc2ab3699fc7c7d, 0x199a05ca03006052, 0xaf54807df1cabd91, 0x5eb72afd85025c89,
  0xae2f2da36409dd9a, 0xfb20ee9b22f7def3, 0xe9584eecc4a45719, 0x1e04433d5888d53b,
  0x4136253abfe763cc, 0xa00c96c8f614b0f7, 0x1dd8ddac15ac67a8, 0x405b386955231e9e,
  0xfe07faf285508130, 0x0bf4d53553e22d10, 0xec0bb6c37bfb4031, 0xb398486973503bc7,
  0xbf0c6b463a3ced69, 0x1f51dad88c98fb65, 0x05b339124a4e88f3, 0x42ecedebb5f2ae41,
  0x4acae9d1a60e1a70, 0xa125d8e2afb19a15, 0x0d5c41f1e166752e, 0x0b297761883bf096,
  0x0000000000000002, 0x71888d9ddc0a140f, 0xcb26e341633eee1f, 0xb8f3ae623e1592a0,
  0xb1593447a411588a, 0xa0fb72b25f09089a, 0x5a498330750ccc1b, 0xbc2b081f75d26d86,
  0xf985566d33f8f8e1, 0x33340b940600c0a4, 0x5ea900fbe3957b39, 0xbd6e55fb0a04b912,
  0x5c5e5b46c813bb2f, 0xf641dd3645efbdfd, 0xd2b09dd98948ae29, 0x3c08867ab111aa76,
  0x826c4a757fcec798, 0x40192d91ec2961f5, 0x3bb1bb582b58cf50, 0x80b670d2aa463d3c,
  0xfc0ff5e50aa1027b, 0x17e9aa6aa7c45a20, 0xd8176d86f7f68079, 0x673090d2e6a07795,
  0x7e18d68c7479dac9, 0x3ea3b5b11931f6ca, 0x0b667224949d11e6, 0x85d9dbd76be55c82,
  0x9595d3a34c1c34e0, 0x424bb1c55f633431, 0x1ab883e3c2ccea5c, 0x1652eec31077e12c
]

theorem coordinates_exact : ∀ i : Fin 64, encode (2^i.val) = coordinates[i.val]! := by decide

end Lvm6.Subfield32
end


-- ===== Subfield32Inverse.lean =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Lvm6.Subfield32

theorem change_append (xs ys : List Shear) (n : Nat) :
    change (xs ++ ys) n = change ys (change xs n) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => exact ih (x.run n)

theorem change_inverse (xs : List Shear) (h : ∀ s ∈ xs, s.Good) (n : Nat) :
    change xs.reverse (change xs n) = n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, change_append, change]
    rw [ih (fun a ha => h a (by simp [ha])), x.invol (h x (by simp))]

def decode (v : Nat) : Nat := change gates.reverse v

theorem decode_encode (v : Nat) : decode (encode v) = v :=
  change_inverse gates gates_good v

theorem encode_decode (v : Nat) : encode (decode v) = v := by
  have h := change_inverse gates.reverse (fun s hs => gates_good s (List.mem_reverse.mp hs)) v
  simpa only [List.reverse_reverse, encode, decode] using h

theorem decode_point {v : Nat} (h : v < 2^64) : decode (point v).toBitVec.toNat = v := by
  change decode ((BitVec.ofNat 64 (encode v)).toNat) = v
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (encode_bounded h), decode_encode]

theorem point_injOn_N {n : Nat} (h : n ≤ 64) : Set.InjOn point (Set.Iio (2^n)) := by
  intro a ha b hb e
  apply point_injOn (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) h))
    (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) h)) e

end Lvm6.Subfield32
end


-- ===== Subfield32Novel.lean =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/NovelBasis.lean` (formal rev 40f877dc) as `LvmNovelBasis` for lvm (WP-7): `ReedSolomon.code`/`evalOnPoints` are LvmRS's `rsCode`/`evalOnPoints`; one 4.34.1 drift fix in `enc_eq_evalOnPoints` (WP-2).
/-
  LeanVM.Protocol.Whir.NovelBasis

  The novel polynomial basis `X_j = ∏_i Ŵ_i^{j_i}`, the evaluation domain `D_{κ,R}`, and the
  encoder `Enc_{κ,R}` of leanVM's binary Reed-Solomon code, with its range: exactly the
  Reed-Solomon code of degree `2^κ` on `D_{κ,R}`.
-/

set_option maxRecDepth 6000

-- ===== merged from `LvmSubspace` (GOLF module merge: `LvmSubspace.lean` is now a stub importing `LvmNovelBasis`) =====
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Subspace.lean` (formal rev 40f877dc) as `LvmSubspace` for lvm (WP-7).
/-
  LeanVM.Protocol.Whir.Subspace

  The F₂-subspaces `U_i` of `K` spanned by the first `i` powers of `x`, their vanishing
  polynomials `W_i`, and the normalized `Ŵ_i = W_i / W_i(e_i)`: the subspace polynomials of
  leanVM's binary Reed-Solomon code.
-/

/-!
# Subspace vanishing polynomials

Annex D ("Novel polynomial basis and additive NTT", `app:ntt`; Annex B §B.6 until `127510d1`) of
the leanVM specification, `doc/leanvm/body/d-novel-basis.tex:2-27` at leanVM pin
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`. The definitions are the Annex's, and the
lemma is its Lemma `lem:subspace`, parts (i) and (ii) proved here; its first sentence, added at
`127510d1` (each `W_i` has only the monomials `X^(2^j)`), is not formalized.

* `basisVec c` is `e_c = x^c`, the word `Lvm6.Subfield32.point (2^c)`; `e_0 = 1`.
* `subspace i` is `U_i = ⟨e_0, …, e_{i-1}⟩_{F₂}`, the words `Lvm6.Subfield32.point v` for `v < 2^i`
  (`ofBits_eq_sum`: the word with bits `v` is `Σ_c v_c e_c`). Below `2^64` the words are distinct
  (`ofBits_injOn`), so `|U_i| = 2^i` for `i ≤ 64`.
* `vanishing i` is `W_i(X) = ∏_{u ∈ U_i} (X + u)`, written as the product over `v < 2^i`
  (`vanishing_eq_prod_subspace` for `i ≤ 64`); `vanishingAt i a` is its computable evaluation.
  Monic of degree `2^i` (`vanishing_monic`, `natDegree_vanishing`), with roots exactly `U_i`
  (`vanishingAt_eq_zero_iff`).
* Lemma `lem:subspace`: (i) `W_{i+1} = W_i·(W_i + W_i(e_i))` (`vanishing_succ`) with
  `W_i(e_i) ≠ 0` for `i < 64` (`vanishingAt_basisVec_ne_zero`); (ii) `W_i(X + Y) = W_i(X) + W_i(Y)`
  in `K[X, Y]` (`vanishing_add_bivariate`, from `aeval_vanishing_add` in any commutative
  `K`-algebra), `W_i(X + a) = W_i(X) + W_i(a)` in `K[X]` (`vanishing_comp_add`), so `W_i` is
  additive on `K` (`vanishingAt_add`).
* `normVanishing i` is `Ŵ_i = W_i / W_i(e_i)`, with `Ŵ_i(e_i) = 1` (`normVanishingAt_basisVec`),
  degree `2^i` for `i < 64` (`natDegree_normVanishing`), additive, and `Ŵ_0 = X`
  (`normVanishing_zero`).

## Wrong readings excluded

* `W_i` vanishes on the *subspace* `U_i`, not on the first `2^i` integers read as field elements
  under some other encoding: `Lvm6.Subfield32.point v` is the word whose bit `c` is the coefficient of `x^c`.
* The recurrence (i) and the identity (ii) hold for every `i`; only `W_i(e_i) ≠ 0` needs
  `i < 64`. At `i ≥ 64` the word `2^i` wraps to `0`, `e_i = 0`, and `Ŵ_i` is `0` by Lean's
  convention `0⁻¹ = 0`.
-/

namespace Lvm6.Subfield32.Whir
open LeanVM.Protocol.Whir (rsCode evalOnPoints)

open LeanVM.Parameters Polynomial

section

/-! ## Words and the basis `e_c` -/

/-- `e_c = x^c`, the word with the single bit `c`. -/
def basisVec (c : ℕ) : K := Lvm6.Subfield32.point (2 ^ c)

/-- `U_i = ⟨e_0, …, e_{i-1}⟩_{F₂}`, as the words whose bits lie below `i`. -/
def subspace (i : ℕ) : Finset K := (Finset.range (2 ^ i)).image Lvm6.Subfield32.point

/-- `e_0 = 1`. -/
theorem basisVec_zero : basisVec 0 = 1 := Lvm6.Subfield32.point_one

/-- `Lvm6.Subfield32.point 0 = 0`. -/
@[simp] theorem ofBits_zero : Lvm6.Subfield32.point 0 = 0 := Lvm6.Subfield32.point_zero

/-- The row-domain word map is injective. -/
theorem ofBits_injOn : Set.InjOn Lvm6.Subfield32.point {n | n < 2 ^ 64} := Lvm6.Subfield32.point_injOn

/-- A word below `2^64` is zero only when it is `0`. -/
theorem ofBits_eq_zero_iff {n : ℕ} (hn : n < 2 ^ 64) : Lvm6.Subfield32.point n = 0 ↔ n = 0 :=
  ⟨fun h ↦ ofBits_injOn (show n < 2 ^ 64 from hn) (show 0 < 2 ^ 64 by norm_num) (h.trans ofBits_zero.symm),
    fun h ↦ h ▸ ofBits_zero⟩

/-- Below `2^i`, adding `2^i` sets a bit that is clear: it is the exclusive or. -/
theorem two_pow_add_eq_xor {i v : ℕ} (hv : v < 2 ^ i) : 2 ^ i + v = 2 ^ i ^^^ v := by
  have h := Nat.two_pow_add_eq_or_of_lt hv 1
  rw [mul_one] at h
  rw [h]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : i = j
  · subst hj
    simp [Nat.testBit_lt_two_pow hv]
  · simp [hj]

/-- Sum in `K` is bitwise exclusive or of words. -/
theorem ofBits_xor (a b : ℕ) : Lvm6.Subfield32.point (a ^^^ b) = Lvm6.Subfield32.point a + Lvm6.Subfield32.point b := Lvm6.Subfield32.point_xor _ _

/-- `x_{2^i + v} = e_i + x_v` for `v < 2^i`: the coset `e_i + U_i`. -/
theorem ofBits_two_pow_add {i v : ℕ} (hv : v < 2 ^ i) :
    Lvm6.Subfield32.point (2 ^ i + v) = basisVec i + Lvm6.Subfield32.point v := by
  rw [two_pow_add_eq_xor hv, ofBits_xor, basisVec]

/-- The word with bits `v` is `Σ_c v_c e_c`: `U_i` is the span of `e_0, …, e_{i-1}`. -/
theorem ofBits_eq_sum {i v : ℕ} (hv : v < 2 ^ i) :
    Lvm6.Subfield32.point v = ∑ c ∈ Finset.range i, if v.testBit c then basisVec c else 0 := by
  induction i generalizing v with
  | zero =>
    obtain rfl : v = 0 := by simpa using hv
    simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    by_cases hb : v.testBit i
    · have hlt : v - 2 ^ i < 2 ^ i := by
        have := Nat.ge_two_pow_of_testBit hb
        rw [pow_succ] at hv
        (clear * - v i hv this; omega)
      have hv' : v = 2 ^ i + (v - 2 ^ i) := by
        have := Nat.ge_two_pow_of_testBit hb
        (clear * - v i this; omega)
      have hbits : ∀ c < i, v.testBit c = (v - 2 ^ i).testBit c := by
        intro c hc
        conv_lhs => rw [hv']
        exact Nat.testBit_two_pow_add_gt hc _
      have hb' : (2 ^ i + (v - 2 ^ i)).testBit i = true := by rw [← hv']; exact hb
      rw [hv', ofBits_two_pow_add hlt, ih hlt, hb']
      simp only [ite_true]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [← hv', hbits c (Finset.mem_range.mp hc)]
    · have hlt : v < 2 ^ i := by
        by_contra h
        have h1 : 2 ^ i ≤ v := not_lt.mp h
        have : v.testBit i = true := by
          have hv2 : v - 2 ^ i < 2 ^ i := by rw [pow_succ] at hv; (clear * - v i hv h; omega)
          have := Nat.testBit_two_pow_add_eq (v - 2 ^ i) i
          rw [Nat.add_sub_cancel' h1, Nat.testBit_lt_two_pow hv2] at this
          simpa using this
        exact hb this
      simp only [Bool.not_eq_true] at hb
      rw [ih hlt, hb]
      simp

/-! ## The vanishing polynomials -/

/-- `W_i(X) = ∏_{u ∈ U_i} (X + u)`, the product over the words `v < 2^i`. -/
noncomputable def vanishing (i : ℕ) : K[X] := ∏ v ∈ Finset.range (2 ^ i), (X + C (Lvm6.Subfield32.point v))

/-- `W_i(a)`, computed from the product. -/
def vanishingAt (i : ℕ) (a : K) : K := ∏ v ∈ Finset.range (2 ^ i), (a + Lvm6.Subfield32.point v)

/-- `vanishingAt` evaluates `vanishing`. -/
@[simp] theorem eval_vanishing (i : ℕ) (a : K) : (vanishing i).eval a = vanishingAt i a := by
  simp [vanishing, vanishingAt, eval_prod]

/-- `deg W_i = 2^i`. -/
theorem natDegree_vanishing (i : ℕ) : (vanishing i).natDegree = 2 ^ i := by
  rw [vanishing, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
  simp

/-- `W_0 = X`. -/
theorem vanishing_zero : vanishing 0 = X := by simp [vanishing]

/-- The roots of `W_i` are exactly `U_i`. -/
theorem vanishingAt_eq_zero_iff (i : ℕ) (a : K) : vanishingAt i a = 0 ↔ a ∈ subspace i := by
  simp only [vanishingAt, Finset.prod_eq_zero_iff, subspace, Finset.mem_image]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq, eq_comm]

/-- `W_i(X + e_i)` is the product over the coset `e_i + U_i`, the upper half of `U_{i+1}`. -/
private theorem vanishing_succ_split (i : ℕ) :
    vanishing (i + 1) = vanishing i * (vanishing i).comp (X + C (basisVec i)) := by
  rw [vanishing, pow_succ, mul_two, Finset.prod_range_add, vanishing, prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [ofBits_two_pow_add (Finset.mem_range.mp hv)]
  simp only [add_comp, X_comp, C_comp, C_add]
  ring

/-- `(A + B)(A + B + c) = A(A + c) + B(B + c)` in characteristic two. -/
private theorem char_two_cross (A B c : K[X]) :
    (A + B) * (A + B + c) = A * (A + c) + B * (B + c) := by
  linear_combination (A * B) * (CharTwo.two_eq_zero : (2 : K[X]) = 0)

/-- Lemma `lem:subspace`, jointly: (ii) at `i`, then (i) at `i`. -/
private theorem vanishing_comp_add_and_succ (i : ℕ) :
    (∀ a : K, (vanishing i).comp (X + C a) = vanishing i + C (vanishingAt i a)) ∧
      vanishing (i + 1) =
        vanishing i * (vanishing i + C (vanishingAt i (basisVec i))) := by
  have step : ∀ i, (∀ a : K, (vanishing i).comp (X + C a) = vanishing i + C (vanishingAt i a)) →
      vanishing (i + 1) = vanishing i * (vanishing i + C (vanishingAt i (basisVec i))) := by
    intro i h
    rw [vanishing_succ_split, h]
  induction i with
  | zero =>
    refine ⟨fun a ↦ ?_, step 0 fun a ↦ ?_⟩ <;>
    · simp [vanishing_zero, vanishingAt]
  | succ i ih =>
    have hadd : ∀ a : K,
        (vanishing (i + 1)).comp (X + C a) = vanishing (i + 1) + C (vanishingAt (i + 1) a) := by
      intro a
      rw [← eval_vanishing (i + 1) a, ih.2, mul_comp, add_comp, C_comp, ih.1 a, eval_mul,
        eval_add, eval_C, eval_vanishing, C_mul, C_add]
      exact char_two_cross _ _ _
    exact ⟨hadd, step _ hadd⟩

/-- Lemma `lem:subspace` (ii): `W_i(X + a) = W_i(X) + W_i(a)`, a polynomial identity in `X`. -/
theorem vanishing_comp_add (i : ℕ) (a : K) :
    (vanishing i).comp (X + C a) = vanishing i + C (vanishingAt i a) :=
  (vanishing_comp_add_and_succ i).1 a

/-- Lemma `lem:subspace` (i): `W_{i+1} = W_i·(W_i + W_i(e_i))`. -/
theorem vanishing_succ (i : ℕ) :
    vanishing (i + 1) = vanishing i * (vanishing i + C (vanishingAt i (basisVec i))) :=
  (vanishing_comp_add_and_succ i).2

/-- The recurrence (i), evaluated: `W_{i+1}(a) = W_i(a)^2 + W_i(e_i)·W_i(a)`, the update of the
verifier's `subspace_roots` (`crates/verifier/src/whir.rs:92-104`) and of the prover's `next_s`. -/
theorem vanishingAt_succ (i : ℕ) (a : K) :
    vanishingAt (i + 1) a = vanishingAt i a ^ 2 + vanishingAt i (basisVec i) * vanishingAt i a := by
  rw [← eval_vanishing, vanishing_succ, eval_mul, eval_add, eval_C, eval_vanishing]
  ring

/-- `W_i` is additive on `K`, hence `F₂`-linear. -/
theorem vanishingAt_add (i : ℕ) (a b : K) :
    vanishingAt i (a + b) = vanishingAt i a + vanishingAt i b := by
  have h := congrArg (eval a) (vanishing_comp_add i b)
  rw [eval_comp, eval_add, eval_X, eval_C, eval_add, eval_C, eval_vanishing,
    eval_vanishing] at h
  exact h

/-- `W_i(0) = 0`. -/
@[simp] theorem vanishingAt_zero (i : ℕ) : vanishingAt i 0 = 0 :=
  (vanishingAt_eq_zero_iff i 0).mpr
    (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos i), ofBits_zero⟩)

/-- Lemma `lem:subspace`: `W_i(e_i) ≠ 0` for `i < 64`, since `e_i ∉ U_i`. -/
theorem vanishingAt_basisVec_ne_zero {i : ℕ} (hi : i < 64) : vanishingAt i (basisVec i) ≠ 0 := by
  rw [vanishingAt]
  refine Finset.prod_ne_zero_iff.mpr fun v hv ↦ ?_
  have hv' := Finset.mem_range.mp hv
  rw [← ofBits_two_pow_add hv']
  have hlt : 2 ^ i + v < 2 ^ 64 := by
    have : 2 ^ (i + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hi
    rw [pow_succ] at this
    (clear * - i v hv' this; omega)
  rw [Ne, ofBits_eq_zero_iff hlt]
  have := Nat.two_pow_pos i
  (clear * - i v hv'; omega)

/-! ## The normalized polynomials -/

/-- `Ŵ_i = W_i / W_i(e_i)`. The hat is normalization, not multilinear extension. -/
noncomputable def normVanishing (i : ℕ) : K[X] := C (vanishingAt i (basisVec i))⁻¹ * vanishing i

/-- `Ŵ_i(a)`, computed from the product. -/
def normVanishingAt (i : ℕ) (a : K) : K := vanishingAt i a * (vanishingAt i (basisVec i))⁻¹

/-- `normVanishingAt` evaluates `normVanishing`. -/
@[simp] theorem eval_normVanishing (i : ℕ) (a : K) :
    (normVanishing i).eval a = normVanishingAt i a := by
  rw [normVanishing, normVanishingAt, eval_mul, eval_C, eval_vanishing, mul_comm]

/-- `Ŵ_i(e_i) = 1` for `i < 64`. -/
theorem normVanishingAt_basisVec {i : ℕ} (hi : i < 64) : normVanishingAt i (basisVec i) = 1 :=
  mul_inv_cancel₀ (vanishingAt_basisVec_ne_zero hi)

/-- `deg Ŵ_i = 2^i` for `i < 64`. -/
theorem natDegree_normVanishing {i : ℕ} (hi : i < 64) :
    (normVanishing i).natDegree = 2 ^ i := by
  rw [normVanishing, natDegree_C_mul (inv_ne_zero (vanishingAt_basisVec_ne_zero hi)),
    natDegree_vanishing]

/-- `Ŵ_i ≠ 0` for `i < 64`. -/
theorem normVanishing_ne_zero {i : ℕ} (hi : i < 64) : normVanishing i ≠ 0 := by
  intro h
  have := natDegree_normVanishing hi
  rw [h, natDegree_zero] at this
  exact (Nat.two_pow_pos i).ne this

/-- `Ŵ_i` is additive on `K`. -/
theorem normVanishingAt_add (i : ℕ) (a b : K) :
    normVanishingAt i (a + b) = normVanishingAt i a + normVanishingAt i b := by
  rw [normVanishingAt, normVanishingAt, normVanishingAt, vanishingAt_add, add_mul]

end
end Lvm6.Subfield32.Whir
end
-- ===== end of `LvmSubspace` =====

/-!
# The novel basis and the encoder

The leanVM specification at leanVM pin `127510d14c98ade4e8a97646c44fa7f1ff5e752d`: Annex B §B.2
"Reed-Solomon codes over binary fields" (`sec:binary-rs`,
`doc/leanvm/body/b-polynomial-commitment-scheme.tex:87-94`) and Annex D Definition `def:enc`
(`doc/leanvm/body/d-novel-basis.tex:40-46`; in Annex B until `127510d1`). The
definitions are the Annex's and the claims of `def:enc` are proved here.

* Cube points `u : Fin κ → Bool` are read bit `0` first: `bitsToNat u = ⟨u⟩ = Σ_i u_i 2^i`, and
  `bitsEquiv κ : (Fin κ → Bool) ≃ Fin (2^κ)` is the bijection, with inverse
  `j ↦ (i ↦ j.testBit i)`, CompPoly's table indexing.
* `novel j` is `X_j = ∏_i Ŵ_i^{j_i}`, with `deg X_j = j` for `j < 2^64` (`natDegree_novel`), and
  `novelAt j a` its computable evaluation.
* `domain κ R h` is `D_{κ,R} = ⟨e_0, …, e_{κ+R-1}⟩_{F₂} = {x_v = Lvm6.Subfield32.point v | v < 2^(κ+R)}`, as an
  embedding `Fin (2^(κ+R)) ↪ E` through `ofK`; it needs `h : κ + R ≤ 64`.
* `enc κ R` is `Enc_{κ,R}`, `g ↦ (Σ_u g(u)·X_⟨u⟩(x_v))_v`, an `E`-linear map; the message is read
  directly as novel-basis coefficients. `encK κ R` is the same sum for a `K`-valued message.

The claims of `def:enc` and §B.2, for `κ + R ≤ 64`:

* `enc_eq_evalOnPoints`: `Enc_{κ,R}(g)` is the evaluation on `D_{κ,R}` of the message polynomial
  `msgPoly κ g = P_g = Σ_u g(u)·X_⟨u⟩`;
* `range_msgPoly`: the `X_j`, `j < 2^κ`, span exactly the polynomials of degree `< 2^κ`;
* `range_enc`: the range of `Enc_{κ,R}` is ArkLib's `rsCode (domain κ R h) (2^κ)`;
* `enc_injective`: `Enc_{κ,R}` is injective;
* `enc_ofK`, `isInK_enc_ofK`: a `K`-valued message gives a `K`-valued word.

The rate `2^-R` is `2^κ / |D_{κ,R}|`; §B.2 assumes `R ≥ 1` (`def:enc` allows `R ≥ 0`), which none
of the statements here needs.

## Wrong readings excluded

* `⟨u⟩` reads `u 0` as the *low* bit. Reading it high bit first is a different encoder (the
  negative test in `LeanVMTests.Protocol.Whir.NovelBasis`).
* No change of basis is applied to the message: `g(u)` is the coefficient of `X_⟨u⟩`, not of the
  monomial `X^⟨u⟩`.
* The domain is the subspace `U_{κ+R}` itself, not a coset of it and not a multiplicative group.
-/

namespace Lvm6.Subfield32.Whir
open LeanVM.Protocol.Whir (rsCode evalOnPoints)

open LeanVM.Parameters Polynomial

section

/-! ## Cube points as integers -/

/-- `⟨u⟩ = Σ_i u_i 2^i`, the integer whose bits are `u`, bit `0` first. -/
def bitsToNat {κ : ℕ} (u : Fin κ → Bool) : ℕ := ∑ i, (u i).toNat * 2 ^ (i : ℕ)

/-- The bijection `u ↦ ⟨u⟩` between cube points and `Fin (2^κ)`. -/
def bitsEquiv (κ : ℕ) : (Fin κ → Bool) ≃ Fin (2 ^ κ) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- `bitsEquiv` sends `u` to `⟨u⟩`. -/
theorem bitsEquiv_val {κ : ℕ} (u : Fin κ → Bool) : (bitsEquiv κ u : ℕ) = bitsToNat u := by
  rw [bitsEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, bitsToNat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply]
  cases u i <;> rfl

/-- The inverse of `bitsEquiv` reads the bits of an index. -/
theorem bitsEquiv_symm_apply {κ : ℕ} (j : Fin (2 ^ κ)) (i : Fin κ) :
    (bitsEquiv κ).symm j i = (j : ℕ).testBit i := by
  rw [bitsEquiv, Equiv.symm_trans_apply, Nat.testBit_eq_decide_div_mod_eq]
  simp only [Equiv.arrowCongr_symm, Equiv.symm_symm, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Function.comp_apply, id_eq]
  have h := finFunctionFinEquiv_symm_apply_val j i
  rcases Nat.mod_two_eq_zero_or_one ((j : ℕ) / 2 ^ (i : ℕ)) with h2 | h2
  · have : finFunctionFinEquiv.symm j i = 0 := Fin.ext (by rw [h, h2]; rfl)
    rw [this, h2]
    rfl
  · have : finFunctionFinEquiv.symm j i = 1 := Fin.ext (by rw [h, h2]; rfl)
    rw [this, h2]
    rfl

/-- `⟨u⟩ < 2^κ`. -/
theorem bitsToNat_lt {κ : ℕ} (u : Fin κ → Bool) : bitsToNat u < 2 ^ κ := by
  rw [← bitsEquiv_val]
  exact (bitsEquiv κ u).isLt

/-- Bit `i` of `⟨u⟩` is `u i`. -/
theorem testBit_bitsToNat {κ : ℕ} (u : Fin κ → Bool) (i : Fin κ) :
    (bitsToNat u).testBit i = u i := by
  rw [← bitsEquiv_val, ← bitsEquiv_symm_apply, Equiv.symm_apply_apply]

/-- The bits of `j < 2^κ` read back to `j`. -/
theorem bitsToNat_testBit {κ j : ℕ} (hj : j < 2 ^ κ) :
    bitsToNat (fun i : Fin κ ↦ j.testBit i) = j := by
  have h := bitsEquiv_val ((bitsEquiv κ).symm ⟨j, hj⟩)
  rw [Equiv.apply_symm_apply, show (bitsEquiv κ).symm ⟨j, hj⟩ = fun i : Fin κ ↦ j.testBit i from
    funext fun i ↦ bitsEquiv_symm_apply _ i] at h
  exact h.symm

/-! ## The novel basis -/

/-- The novel basis polynomial `X_j = ∏_i Ŵ_i^{j_i}`, over the 64 bits a word can have. -/
noncomputable def novel (j : ℕ) : K[X] :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normVanishing i else 1

/-- `X_j(a)`, computed from the products. -/
def novelAt (j : ℕ) (a : K) : K :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normVanishingAt i a else 1

/-- `novelAt` evaluates `novel`. -/
@[simp] theorem eval_novel (j : ℕ) (a : K) : (novel j).eval a = novelAt j a := by
  rw [novel, novelAt, eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split <;> simp

/-- On a cube point of dimension `κ ≤ 64` only the first `κ` factors remain. -/
private theorem prod_range_testBit {M : Type*} [CommMonoid M] {κ : ℕ} (hκ : κ ≤ 64)
    (u : Fin κ → Bool) (f : ℕ → M) :
    ∏ i ∈ Finset.range 64, (if (bitsToNat u).testBit i then f i else 1) =
      ∏ i : Fin κ, if u i then f i else 1 := by
  rw [← Finset.prod_subset (Finset.range_subset_range.mpr hκ), Finset.prod_range]
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [testBit_bitsToNat]
  · intro i _ hi
    have hi' : κ ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt u)
      (Nat.pow_le_pow_right (by norm_num) hi'))]
    rfl

/-- `X_⟨u⟩(a) = ∏_{i<κ} Ŵ_i(a)^{u_i}` for a cube point of dimension `κ ≤ 64`. -/
theorem novelAt_bitsToNat {κ : ℕ} (hκ : κ ≤ 64) (u : Fin κ → Bool) (a : K) :
    novelAt (bitsToNat u) a = ∏ i : Fin κ, if u i then normVanishingAt i a else 1 :=
  prod_range_testBit hκ u _

/-- `X_j ≠ 0`. -/
theorem novel_ne_zero (j : ℕ) : novel j ≠ 0 := by
  rw [novel, Finset.prod_ne_zero_iff]
  intro i hi
  split
  · exact normVanishing_ne_zero (Finset.mem_range.mp hi)
  · exact one_ne_zero

/-- `deg X_j = j` for `j < 2^64`: the `X_j`, `j < 2^κ`, are a triangular basis. -/
theorem natDegree_novel {j : ℕ} (hj : j < 2 ^ 64) : (novel j).natDegree = j := by
  rw [novel, natDegree_prod _ _ fun i hi ↦ by
    split
    · exact normVanishing_ne_zero (Finset.mem_range.mp hi)
    · exact one_ne_zero]
  conv_rhs => rw [← bitsToNat_testBit hj]
  rw [bitsToNat, ← Finset.sum_range (fun i ↦ (j.testBit i).toNat * 2 ^ i)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  split
  · rename_i h
    rw [natDegree_normVanishing (Finset.mem_range.mp hi), h]
    simp
  · rename_i h
    simp [h]

/-! ## The domain and the encoder -/

/-- `D_{κ,R} = {x_v = Lvm6.Subfield32.point v | v < 2^(κ+R)}` in `E`, for `κ + R ≤ 64`. -/
def domain (κ R : ℕ) (h : κ + R ≤ 64) : Fin (2 ^ (κ + R)) ↪ E where
  toFun v := ofK (Lvm6.Subfield32.point v)
  inj' := by
    intro a b hab
    have hle : 2 ^ (κ + R) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) h
    exact Fin.ext (ofBits_injOn (show (a : ℕ) < 2 ^ 64 from lt_of_lt_of_le a.isLt hle)
      (show (b : ℕ) < 2 ^ 64 from lt_of_lt_of_le b.isLt hle) (ofK_injective hab))

/-- `Enc_{κ,R}(g) = (Σ_u g(u)·X_⟨u⟩(x_v))_{v < 2^(κ+R)}`. -/
def enc (κ R : ℕ) : ((Fin κ → Bool) → E) →ₗ[E] (Fin (2 ^ (κ + R)) → E) where
  toFun g v := ∑ u, g u * ofK (novelAt (bitsToNat u) (Lvm6.Subfield32.point v))
  map_add' g h := by
    funext v
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The defining sum of `enc`. -/
theorem enc_apply (κ R : ℕ) (g : (Fin κ → Bool) → E) (v : Fin (2 ^ (κ + R))) :
    enc κ R g v = ∑ u, g u * ofK (novelAt (bitsToNat u) (Lvm6.Subfield32.point v)) := rfl

/-- The encoder on a `K`-valued message. -/
def encK (κ R : ℕ) (g : (Fin κ → Bool) → K) (v : Fin (2 ^ (κ + R))) : K :=
  ∑ u, g u * novelAt (bitsToNat u) (Lvm6.Subfield32.point v)

/-- A `K`-valued message gives a `K`-valued word: `encK` lifted. -/
theorem enc_ofK (κ R : ℕ) (g : (Fin κ → Bool) → K) :
    enc κ R (fun u ↦ ofK (g u)) = fun v ↦ ofK (encK κ R g v) := by
  funext v
  rw [enc_apply, encK]
  change _ = algebraMap K E _
  rw [map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ (ofK_mul _ _).symm

/-! ## The message polynomial and the range -/

/-- `X_j` over `E`. -/
noncomputable abbrev novelE (j : ℕ) : E[X] := (novel j).map (algebraMap K E)

/-- `P_g = Σ_u g(u)·X_⟨u⟩`, the polynomial whose evaluations are the codeword. -/
noncomputable def msgPoly (κ : ℕ) : ((Fin κ → Bool) → E) →ₗ[E] E[X] where
  toFun g := ∑ u, g u • novelE (bitsToNat u)
  map_add' g h := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c g := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    mul_smul]

/-- `Enc_{κ,R}(g)` is `P_g` evaluated on `D_{κ,R}`. -/
theorem enc_eq_evalOnPoints {κ R : ℕ} (h : κ + R ≤ 64) (g : (Fin κ → Bool) → E) :
    enc κ R g = evalOnPoints (domain κ R h) (msgPoly κ g) := by
  funext v
  rw [enc_apply]
  change _ = (∑ u : Fin κ → Bool, g u • novelE (bitsToNat u)).eval (ofK (Lvm6.Subfield32.point v))
  simp only [eval_finsetSum, eval_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [eval_map]
  change _ = g u * eval₂ (algebraMap K E) (algebraMap K E (Lvm6.Subfield32.point (v : ℕ))) (novel (bitsToNat u))
  rw [eval₂_hom, eval_novel]
  rfl

/-- `deg X_⟨u⟩ < 2^κ` for `κ ≤ 64`. -/
private theorem novelE_mem_degreeLT {κ : ℕ} (hκ : κ ≤ 64) (u : Fin κ → Bool) :
    novelE (bitsToNat u) ∈ degreeLT E (2 ^ κ) := by
  have hlt : bitsToNat u < 2 ^ 64 :=
    lt_of_lt_of_le (bitsToNat_lt u) (Nat.pow_le_pow_right (by norm_num) hκ)
  rw [mem_degreeLT]
  refine lt_of_le_of_lt degree_le_natDegree ?_
  rw [natDegree_map, natDegree_novel hlt]
  exact_mod_cast bitsToNat_lt u

/-- `X_⟨u⟩` is the message polynomial of the indicator of `u`. -/
private theorem msgPoly_single {κ : ℕ} (u : Fin κ → Bool) :
    msgPoly κ (Pi.single u 1) = novelE (bitsToNat u) := by
  simp only [msgPoly, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The `X_j`, `j < 2^κ`, span exactly the polynomials of degree `< 2^κ` (for `κ ≤ 64`). -/
theorem range_msgPoly {κ : ℕ} (hκ : κ ≤ 64) :
    LinearMap.range (msgPoly κ) = degreeLT E (2 ^ κ) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (novelE_mem_degreeLT hκ u)
  · suffices H : ∀ n ≤ 2 ^ κ, degreeLT E n ≤ LinearMap.range (msgPoly κ) from H _ le_rfl
    intro n
    induction n with
    | zero =>
      intro _ p hp
      rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
      have hp0 : p = 0 := Polynomial.ext fun m ↦ by simpa using hp m (Nat.zero_le m)
      rw [hp0]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro hn p hp
      set u := (bitsEquiv κ).symm ⟨n, hn⟩ with hu_def
      have hu : bitsToNat u = n := by rw [← bitsEquiv_val, hu_def, Equiv.apply_symm_apply]
      have hn64 : n < 2 ^ 64 :=
        lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hκ)
      set q := novelE n
      have hqdeg : q.natDegree = n := by rw [natDegree_map, natDegree_novel hn64]
      have hq0 : q ≠ 0 := by
        rw [Ne, Polynomial.map_eq_zero_iff (algebraMap K E).injective]
        exact novel_ne_zero n
      have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
      set c := p.coeff n / q.leadingCoeff
      have hp' : p - c • q ∈ degreeLT E n := by
        rw [mem_degreeLT, degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
        rcases eq_or_lt_of_le hm with hm | hm
        · subst hm
          rw [← hqdeg, coeff_natDegree, hqdeg, div_mul_cancel₀ _ hlc, sub_self]
        · rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
          rw [hp m (by exact_mod_cast hm), coeff_eq_zero_of_natDegree_lt (by (clear * - hn hu hqdeg hm; omega)), mul_zero,
            sub_zero]
      have hq : q ∈ LinearMap.range (msgPoly κ) := ⟨Pi.single u 1, by rw [msgPoly_single, hu]⟩
      have := Submodule.add_mem _ (ih (by (clear * - hn hu hqdeg; omega)) hp') (Submodule.smul_mem _ c hq)
      rwa [sub_add_cancel] at this

/-- The message polynomial is injective (for `κ ≤ 64`): the `X_j`, `j < 2^κ`, are linearly
independent, by dimension count against `range_msgPoly`. -/
theorem msgPoly_injective {κ : ℕ} (hκ : κ ≤ 64) : Function.Injective (msgPoly κ) := by
  have hmem : ∀ g, msgPoly κ g ∈ degreeLT E (2 ^ κ) := fun g ↦
    range_msgPoly hκ ▸ LinearMap.mem_range_self _ g
  set f := (msgPoly κ).codRestrict (degreeLT E (2 ^ κ)) hmem
  have hrank : Module.finrank E ((Fin κ → Bool) → E) = Module.finrank E (degreeLT E (2 ^ κ)) := by
    rw [Module.finrank_fintype_fun_eq_card, (degreeLTEquiv E (2 ^ κ)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have : FiniteDimensional E (degreeLT E (2 ^ κ)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv E (2 ^ κ)).symm
  have hsurj : Function.Surjective f := by
    rintro ⟨p, hp⟩
    rw [← range_msgPoly hκ] at hp
    obtain ⟨g, rfl⟩ := hp
    exact ⟨g, rfl⟩
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  intro a b hab
  exact hinj (Subtype.ext hab)

/-- The range of `Enc_{κ,R}` is the Reed-Solomon code of degree `2^κ` on `D_{κ,R}`. -/
theorem range_enc {κ R : ℕ} (h : κ + R ≤ 64) :
    LinearMap.range (enc κ R) = rsCode (domain κ R h) (2 ^ κ) := by
  have : enc κ R = (evalOnPoints (domain κ R h)).comp (msgPoly κ) :=
    LinearMap.ext fun g ↦ enc_eq_evalOnPoints h g
  rw [this, LinearMap.range_comp, range_msgPoly (by (clear * - h; omega)), rsCode]

/-- `Enc_{κ,R}` is injective for `κ + R ≤ 64`: a polynomial of degree `< 2^κ` vanishing on the
`2^(κ+R)` points of `D_{κ,R}` is zero. -/
theorem enc_injective {κ R : ℕ} (h : κ + R ≤ 64) : Function.Injective (enc κ R) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  apply msgPoly_injective (show κ ≤ 64 by (clear * - h; omega))
  rw [map_zero]
  have hmem : msgPoly κ g ∈ degreeLT E (2 ^ κ) :=
    range_msgPoly (show κ ≤ 64 by (clear * - h; omega)) ▸ LinearMap.mem_range_self _ g
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (domain κ R h).injective
    (fun v ↦ ?_) ?_
  · have := congrFun (enc_eq_evalOnPoints h g) v
    rw [hg] at this
    exact this.symm
  · rw [Fintype.card_fin]
    rw [mem_degreeLT] at hmem
    have hlt : (msgPoly κ g).natDegree < 2 ^ κ := by
      by_cases h0 : msgPoly κ g = 0
      · rw [h0, natDegree_zero]
        exact Nat.two_pow_pos κ
      · exact (natDegree_lt_iff_degree_lt h0).mpr hmem
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - κ R; omega))))

end
end Lvm6.Subfield32.Whir
end


-- ===== Subfield32Message.lean =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
-- New for lvm6 (WP W1). The messages of the deployed code over any field `F ⊇ K` (deployed: `E2`):
-- the novel-basis message polynomial, its range and injectivity, the low part `lowMsgF` modulo the
-- subspace polynomial `W_κ`, and the out-of-domain functional (the multilinear extension of the
-- message at a point) with its separation by Schwartz–Zippel. Ported from season 1's
-- `LvmNovelBasis` (`msgPoly`, `range_msgPoly`, `msgPoly_injective`; there over season 1's `E`) and
-- leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Tuple.lean` (`vanE`, `lowMsg`,
-- `msgPoly_lowMsg`, `lowMsg_msgPoly_add`) @ fdb317982, with the field a parameter.

/-!
# Messages, low parts and OOD functionals (W1)

* `novelF j`, `msgPolyF κ g = Σ_u g(u)·X_⟨u⟩` over `F`; `range_msgPolyF`: the polynomials of degree
  `< 2^κ`; `msgPolyF_injective`.
* `vanF κ` (monic, degree `2^κ`), `lowMsgF κ P`: the message of `P mod W_κ` (`F`-linear);
  `msgPolyF_lowMsgF`, `lowMsgF_msgPolyF_add`: the low part of `P_g + W_κ·H` is `g`.
* `mlePoly g`: the multilinear extension of a message on `ν` variables; `mleEval z g`; `mlePoly_ne_zero`,
  `totalDegree_mlePoly_le`; **`card_mle_eq_le`**: two distinct messages agree at at most
  `ν · |F|^(ν−1)` points.
-/

namespace Lvm6.Subfield32.Deployed

open LeanVM.Parameters Lvm6.Subfield32.Whir Polynomial Finset

variable {F : Type} [Field F] [Algebra K F]

/-! ## The message polynomial over `F` -/

/-- The novel basis polynomial over `F`. -/
noncomputable abbrev novelF (j : ℕ) : F[X] := (novel j).map (algebraMap K F)

/-- **The message polynomial** `P_g = Σ_u g(u)·X_⟨u⟩` over `F`. -/
noncomputable def msgPolyF (κ : ℕ) : ((Fin κ → Bool) → F) →ₗ[F] F[X] where
  toFun g := ∑ u, g u • novelF (bitsToNat u)
  map_add' g h := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c g := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    mul_smul]

theorem novelF_mem_degreeLT {κ : ℕ} (hκ : κ ≤ 64) (u : Fin κ → Bool) :
    novelF (F := F) (bitsToNat u) ∈ degreeLT F (2 ^ κ) := by
  have hlt : bitsToNat u < 2 ^ 64 :=
    lt_of_lt_of_le (bitsToNat_lt u) (Nat.pow_le_pow_right (by norm_num) hκ)
  rw [mem_degreeLT]
  refine lt_of_le_of_lt degree_le_natDegree ?_
  rw [natDegree_map, natDegree_novel hlt]
  exact_mod_cast bitsToNat_lt u

theorem msgPolyF_single {κ : ℕ} (u : Fin κ → Bool) :
    msgPolyF (F := F) κ (Pi.single u 1) = novelF (bitsToNat u) := by
  simp only [msgPolyF, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The `X_j`, `j < 2^κ`, span exactly the polynomials of degree `< 2^κ` (for `κ ≤ 64`). -/
theorem range_msgPolyF {κ : ℕ} (hκ : κ ≤ 64) :
    LinearMap.range (msgPolyF (F := F) κ) = degreeLT F (2 ^ κ) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (novelF_mem_degreeLT hκ u)
  · suffices H : ∀ n ≤ 2 ^ κ, degreeLT F n ≤ LinearMap.range (msgPolyF (F := F) κ) from
      H _ le_rfl
    intro n
    induction n with
    | zero =>
      intro _ p hp
      rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
      have hp0 : p = 0 := Polynomial.ext fun m ↦ by simpa using hp m (Nat.zero_le m)
      rw [hp0]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro hn p hp
      set u := (bitsEquiv κ).symm ⟨n, hn⟩ with hu_def
      have hu : bitsToNat u = n := by rw [← bitsEquiv_val, hu_def, Equiv.apply_symm_apply]
      have hn64 : n < 2 ^ 64 :=
        lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hκ)
      set q : F[X] := novelF n
      have hqdeg : q.natDegree = n := by rw [natDegree_map, natDegree_novel hn64]
      have hq0 : q ≠ 0 := by
        rw [Ne, Polynomial.map_eq_zero_iff (algebraMap K F).injective]
        exact novel_ne_zero n
      have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
      set c := p.coeff n / q.leadingCoeff
      have hp' : p - c • q ∈ degreeLT F n := by
        rw [mem_degreeLT, degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
        rcases eq_or_lt_of_le hm with hm | hm
        · subst hm
          rw [← hqdeg, coeff_natDegree, hqdeg, div_mul_cancel₀ _ hlc, sub_self]
        · rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
          rw [hp m (by exact_mod_cast hm), coeff_eq_zero_of_natDegree_lt
            (by (clear * - hn hu hqdeg hm; omega)), mul_zero, sub_zero]
      have hq : q ∈ LinearMap.range (msgPolyF (F := F) κ) :=
        ⟨Pi.single u 1, by rw [msgPolyF_single, hu]⟩
      have := Submodule.add_mem _ (ih (by (clear * - hn hu hqdeg; omega)) hp')
        (Submodule.smul_mem _ c hq)
      rwa [sub_add_cancel] at this

/-- The message polynomial is injective (for `κ ≤ 64`), by dimension count. -/
theorem msgPolyF_injective {κ : ℕ} (hκ : κ ≤ 64) :
    Function.Injective (msgPolyF (F := F) κ) := by
  have hmem : ∀ g, msgPolyF (F := F) κ g ∈ degreeLT F (2 ^ κ) := fun g ↦
    (range_msgPolyF (F := F) hκ) ▸ LinearMap.mem_range_self _ g
  set f := (msgPolyF (F := F) κ).codRestrict (degreeLT F (2 ^ κ)) hmem
  have hrank : Module.finrank F ((Fin κ → Bool) → F) =
      Module.finrank F (degreeLT F (2 ^ κ)) := by
    rw [Module.finrank_fintype_fun_eq_card, (degreeLTEquiv F (2 ^ κ)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have : FiniteDimensional F (degreeLT F (2 ^ κ)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv F (2 ^ κ)).symm
  have hsurj : Function.Surjective f := by
    rintro ⟨p, hp⟩
    rw [← range_msgPolyF hκ] at hp
    obtain ⟨g, rfl⟩ := hp
    exact ⟨g, rfl⟩
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  intro a b hab
  exact hinj (Subtype.ext hab)

/-- The message polynomial has degree below `2^κ`. -/
theorem natDegree_msgPolyF_lt {κ : ℕ} (hκ : κ ≤ 64) (g : (Fin κ → Bool) → F) :
    (msgPolyF κ g).degree < (2 ^ κ : ℕ) := by
  have : msgPolyF κ g ∈ degreeLT F (2 ^ κ) :=
    (range_msgPolyF (F := F) hκ) ▸ LinearMap.mem_range_self _ g
  rwa [mem_degreeLT] at this

/-! ## The low part -/

/-- The subspace polynomial `W_κ` over `F`. -/
noncomputable def vanF (κ : ℕ) : F[X] := (vanishing κ).map (algebraMap K F)

theorem vanF_monic (κ : ℕ) : (vanF (F := F) κ).Monic :=
  Monic.map _ (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _)

theorem natDegree_vanF (κ : ℕ) : (vanF (F := F) κ).natDegree = 2 ^ κ := by
  rw [vanF, natDegree_map, natDegree_vanishing]

theorem modByMonic_mem_rangeF {κ : ℕ} (hκ : κ ≤ 64) (P : F[X]) :
    P %ₘ vanF κ ∈ LinearMap.range (msgPolyF (F := F) κ) := by
  rw [range_msgPolyF hκ, mem_degreeLT]
  have := degree_modByMonic_lt P (vanF_monic (F := F) κ)
  rwa [degree_eq_natDegree (vanF_monic κ).ne_zero, natDegree_vanF] at this

/-- **The message of the low part**, `F`-linear: `msgPolyF κ (lowMsgF κ P) = P mod W_κ`. -/
noncomputable def lowMsgF (κ : ℕ) : F[X] →ₗ[F] ((Fin κ → Bool) → F) :=
  if hκ : κ ≤ 64 then
    (LinearEquiv.ofInjective (msgPolyF κ) (msgPolyF_injective hκ)).symm.toLinearMap ∘ₗ
      (modByMonicHom (vanF κ)).codRestrict _ (modByMonic_mem_rangeF hκ)
  else 0

theorem msgPolyF_lowMsgF {κ : ℕ} (hκ : κ ≤ 64) (P : F[X]) :
    msgPolyF κ (lowMsgF κ P) = P %ₘ vanF κ := by
  simp only [lowMsgF, hκ, ↓reduceDIte, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.ofInjective_symm_apply]
  rfl

/-- **The low part of `P_g + W_κ·H` is `g`.** -/
theorem lowMsgF_msgPolyF_add {κ : ℕ} (hκ : κ ≤ 64) (g : (Fin κ → Bool) → F) (H : F[X]) :
    lowMsgF κ (msgPolyF κ g + vanF κ * H) = g := by
  apply msgPolyF_injective hκ
  rw [msgPolyF_lowMsgF hκ]
  have hlt : (msgPolyF κ g).degree < (vanF (F := F) κ).degree := by
    rw [degree_eq_natDegree (vanF_monic κ).ne_zero, natDegree_vanF]
    exact natDegree_msgPolyF_lt hκ g
  have h0 : (vanF κ * H) %ₘ vanF κ = 0 :=
    (modByMonic_eq_zero_iff_dvd (vanF_monic κ)).mpr (dvd_mul_right _ _)
  rw [← modByMonicHom_apply, map_add, modByMonicHom_apply, modByMonicHom_apply, h0, add_zero,
    (modByMonic_eq_self_iff (vanF_monic κ)).mpr hlt]

/-- The low part of `W_κ·H` is zero. -/
theorem lowMsgF_vanF_mul {κ : ℕ} (hκ : κ ≤ 64) (H : F[X]) : lowMsgF κ (vanF κ * H) = 0 := by
  have := lowMsgF_msgPolyF_add hκ (0 : (Fin κ → Bool) → F) H
  rwa [map_zero, zero_add] at this

/-! ## The OOD functional: the multilinear extension -/

/-- The multilinear extension of a message on `ν` variables. -/
noncomputable def mlePoly {ν : ℕ} (g : (Fin ν → Bool) → F) : MvPolynomial (Fin ν) F :=
  ∑ x, MvPolynomial.C (g x) *
    ∏ i, (if x i then MvPolynomial.X i else 1 - MvPolynomial.X i)

/-- The multilinear extension at a point, linear in the message. -/
noncomputable def mleEval {ν : ℕ} (z : Fin ν → F) : ((Fin ν → Bool) → F) →ₗ[F] F where
  toFun g := MvPolynomial.eval z (mlePoly g)
  map_add' g h := by simp [mlePoly, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by simp [mlePoly, Finset.mul_sum, mul_assoc]

omit [Algebra K F] in
theorem mlePoly_sub {ν : ℕ} (g h : (Fin ν → Bool) → F) : mlePoly (g - h) = mlePoly g - mlePoly h := by
  simp [mlePoly, sub_mul, Finset.sum_sub_distrib]

omit [Algebra K F] in
/-- The extension at a cube point is the message's value. -/
theorem eval_mlePoly_bool {ν : ℕ} (g : (Fin ν → Bool) → F) (y : Fin ν → Bool) :
    MvPolynomial.eval (fun i ↦ if y i then (1 : F) else 0) (mlePoly g) = g y := by
  classical
  simp only [mlePoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod]
  rw [Finset.sum_eq_single y]
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    by_cases h : y i <;> simp [h]
  · intro x _ hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      exact hxy (funext fun i ↦ not_not.mp ((not_exists.mp hc) i))
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    cases hx : x i <;> cases hy : y i <;> simp_all
  · simp

omit [Algebra K F] in
theorem mlePoly_ne_zero {ν : ℕ} {g : (Fin ν → Bool) → F} (hg : g ≠ 0) : mlePoly g ≠ 0 := by
  intro h
  apply hg
  funext y
  rw [← eval_mlePoly_bool g y, h, map_zero, Pi.zero_apply]

omit [Algebra K F] in
theorem totalDegree_mlePoly_le {ν : ℕ} (g : (Fin ν → Bool) → F) : (mlePoly g).totalDegree ≤ ν := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (if x i then MvPolynomial.X i else 1 - MvPolynomial.X i : MvPolynomial (Fin ν) F).totalDegree
      ≤ ∑ _i : Fin ν, 1 := Finset.sum_le_sum fun i _ ↦ by
        split
        · exact (MvPolynomial.totalDegree_X i).le
        · refine (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (by simp) (MvPolynomial.totalDegree_X i).le)
    _ = ν := by simp

/-- **OOD separation** (Schwartz–Zippel): two distinct messages on `ν = k + 1` variables have equal
extensions at at most `(k + 1) · |F|^k` points. -/
theorem card_mle_eq_le [Fintype F] [DecidableEq F] {k : ℕ} {g h : (Fin (k + 1) → Bool) → F} (hgh : g ≠ h) :
    (univ.filter fun z : Fin (k + 1) → F ↦ mleEval z g = mleEval z h).card ≤
      (k + 1) * Fintype.card F ^ k := by
  have hp : mlePoly (g - h) ≠ 0 := mlePoly_ne_zero (sub_ne_zero.mpr hgh)
  have hz := MvPolynomial.schwartz_zippel_totalDegree hp (univ : Finset F)
  rw [Fintype.piFinset_univ, card_univ] at hz
  have hF : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) hF] at hz
  have hset : (univ.filter fun z : Fin (k + 1) → F ↦ mleEval z g = mleEval z h) =
      univ.filter fun z ↦ MvPolynomial.eval z (mlePoly (g - h)) = 0 := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [mleEval, mlePoly_sub, sub_eq_zero]
  rw [hset]
  have h1 : ((univ.filter fun z : Fin (k + 1) → F ↦
      MvPolynomial.eval z (mlePoly (g - h)) = 0).card : ℚ≥0) * Fintype.card F ≤
      ((k + 1) * Fintype.card F ^ k : ℕ) * Fintype.card F := by
    calc _ ≤ ((mlePoly (g - h)).totalDegree : ℚ≥0) * (Fintype.card F : ℚ≥0) ^ (k + 1) := hz
      _ ≤ ((k + 1 : ℕ) : ℚ≥0) * (Fintype.card F : ℚ≥0) ^ (k + 1) := by
          gcongr; exact_mod_cast totalDegree_mlePoly_le _
      _ = _ := by push_cast; ring
  exact_mod_cast le_of_mul_le_mul_right h1 hF

end Lvm6.Subfield32.Deployed
end


-- ===== Subfield32Code.lean =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
-- New for lvm6 (WP W1). The deployed code facts of a WHIR level at `E2` as `TailIface`/`FinIface`
-- instances (FORMAT6 v2.2.1 §5, §6.6): the domain `K(p)` of `2^h` positions, the next tuple's
-- message (the low parts of its lanes, `lowMsgF`), the current polynomial of a message
-- (`msgPolyF`), the high part `Ŵ_κ·Σ_s φ_s X_s`, the OOD functional (the message's multilinear
-- extension, separated by Schwartz–Zippel) and the positions (`posE2`). After leanVM
-- `formal/lean_vm/LeanVM/Protocol/Whir/Sound/{LevelMid,Escape,Tuple}.lean` @ fdb317982.

/-!
# The deployed levels' code facts (W1)

* `domE h`: position `p < 2^h` is the point `K(p)` (`Lvm6.Subfield32.point p`) of `E2`.
* `vanNF κ`: the normalised subspace polynomial `Ŵ_κ` over `E2`; `highF κ ℓ hi = Ŵ_κ·Σ_{s<ℓ} hi_s X_s`.
* `keyE κ' ℓ' ko hκ U`: the message of a next tuple `U` (`ℓ'` lanes, low parts on `κ'` variables),
  on `ko + 1 = ℓ' + κ'` variables, lane bits first.
* **`tailE2`**: the `TailIface` of a level with `κ = ko + 1` message variables, `ℓ` rounds, positions
  `2^h`, next level `(κ', ℓ', h')`: `φ U = P_{key U}`, `hp = highF`, `ood z = mleEval z ∘ key`,
  `δ = ko + 1`, `pos = posE2`.
* **`finE2`**: the `FinIface` of the final level: `fpoly s = P_{s[0..2^κ)} + Ŵ_κ·Σ_{j<ℓ} s_{2^κ+j} X_j`.
-/

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters Lvm6.Subfield32.Whir Polynomial Finset
open scoped ENNReal

/-! ## The domain and the high part -/

/-- **The domain of `2^h` positions**: `p ↦ K(p)`. -/
noncomputable def domE (h : ℕ) (hh : h ≤ 64) : Fin (2 ^ h) ↪ E2 where
  toFun p := algebraMap K E2 (Lvm6.Subfield32.point p)
  inj' p q hpq := by
    have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (Nat.pow_le_pow_right (by norm_num) hh)
    exact Fin.ext (ofBits_injOn hp hq ((algebraMap K E2).injective hpq))

/-- The normalised subspace polynomial `Ŵ_κ` over `E2`. -/
noncomputable def vanNF (κ : ℕ) : E2[X] := (normVanishing κ).map (algebraMap K E2)

theorem natDegree_vanNF {κ : ℕ} (hκ : κ < 64) : (vanNF κ).natDegree = 2 ^ κ := by
  rw [vanNF, natDegree_map, natDegree_normVanishing hκ]

/-- **The high part** `Ŵ_κ·Σ_{s<ℓ} hi_s X_s` (FORMAT6 §6.7: `φ_s` is the coefficient of `Ŵ_κ X_s`). -/
noncomputable def highF (κ ℓ : ℕ) (hi : List E2) : E2[X] :=
  vanNF κ * ∑ s ∈ range ℓ, C (hi.getD s 0) * novelF s

theorem natDegree_highF_le {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ64 : ℓ ≤ 2 ^ 64)
    (hi : List E2) : (highF κ ℓ hi).natDegree ≤ 2 ^ κ - 1 + ℓ := by
  unfold highF
  refine natDegree_mul_le.trans ?_
  rw [natDegree_vanNF hκ]
  have hs : (∑ s ∈ range ℓ, C (hi.getD s 0) * novelF (F := E2) s).natDegree ≤ ℓ - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    have hs' := Finset.mem_range.mp hs
    rw [natDegree_map, natDegree_novel (by omega)]
    omega
  have : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  omega

/-! ## The next tuple's message -/

/-- **The message of a next tuple**: lane bits first (`ℓ'`), then the low part's `κ'` bits. -/
noncomputable def keyE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] ((Fin (ko + 1) → Bool) → E2) where
  toFun U w := lowMsgF κ' (U fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inl j))))
    fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inr j)))
  map_add' U V := by funext w; simp
  map_smul' c U := by funext w; simp

/-- The current polynomial of a next tuple's message, as a single-lane tuple. -/
noncomputable def phiE (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] Tup E2 0 where
  toFun U _ := msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U)
  map_add' U V := by funext r; simp
  map_smul' c U := by funext r; simp

theorem phiE_apply (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (U : Tup E2 (0 + ℓ'))
    (r : Fin 0 → Bool) : phiE κ' ℓ' ko hκ U r = msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) := rfl

/-- A message polynomial plus a high part has degree at most `2^κ − 1 + ℓ`. -/
theorem natDegree_msg_high_le {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (g : (Fin κ → Bool) → E2) (hi : List E2) :
    (msgPolyF κ g + highF κ ℓ hi).natDegree ≤ 2 ^ κ - 1 + ℓ := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_highF_le hκ hℓ
    (hℓ'.trans (Nat.lt_two_pow_self).le) hi))
  have h1 := natDegree_msgPolyF_lt (F := E2) (show κ ≤ 64 by omega) g
  by_cases h0 : msgPolyF κ g = 0
  · rw [h0, natDegree_zero]; exact Nat.zero_le _
  · have := (natDegree_lt_iff_degree_lt h0).mpr h1
    omega

open Classical in
/-- **The code facts of a deployed level** with a next one. -/
noncomputable def tailE2 (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    TailIface E2 (2 ^ h) (2 ^ h') (0 + ℓ') where
  dom := domE h hh
  dom' := domE h' hh'
  d := 2 ^ (ko + 1) - 1 + ℓ
  d' := 2 ^ κ' - 1 + ℓ'
  Msg := (Fin (ko + 1) → Bool) → E2
  msgDec := inferInstance
  key := keyE κ' ℓ' ko hκ
  φ := phiE κ' ℓ' ko hκ
  φ_key U V hUV := by
    funext r
    show msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) = msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ V)
    rw [hUV]
  nh := ℓ
  hp hi := fun _ ↦ highF (ko + 1) ℓ hi
  cand_deg U hi _ := fun r ↦ by
    rw [Pi.add_apply, phiE_apply]
    exact natDegree_msg_high_le hko hℓ hℓ' _ hi
  ko := ko
  ood z := mleEval z ∘ₗ keyE κ' ℓ' ko hκ
  ood_key z U V hUV := by simp [hUV]
  δ := ko + 1
  ood_sep U V _ _ hk := by
    simp only [LinearMap.coe_comp, Function.comp_apply]
    exact card_mle_eq_le hk
  kq := kq
  t := t
  pos := posE2 h c (kq + 1) t hc ht
  card_pos S := by
    have := card_posE2 hc hch ht S
    rw [card_E2] at this ⊢; exact this

/-! ## The final level -/

/-- **The final polynomial** from `2^κ + ℓ` scalars: the message, then the high part. -/
noncomputable def fpolyE (κ ℓ : ℕ) (s : List E2) : Tup E2 0 := fun _ ↦
  msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0) + highF κ ℓ (s.drop (2 ^ κ))

open Classical in
/-- **The code facts of the final level.** -/
noncomputable def finE2 (κ ℓ h kq t c : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64)
    (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : FinIface E2 (2 ^ h) where
  dom := domE h hh
  d := 2 ^ κ - 1 + ℓ
  nf := 2 ^ κ + ℓ
  fpoly := fpolyE κ ℓ
  fdeg s := fun r ↦ natDegree_msg_high_le hκ hℓ hℓ' _ _
  kq := kq
  t := t
  pos := posE2 h c (kq + 1) t hc ht
  card_pos S := by
    have := card_posE2 hc hch ht S
    rw [card_E2] at this ⊢; exact this

end Lvm6.Subfield32.Deployed
end


-- ===== Subfield32Machine.lean =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.Machine
open RecursionFast Lvm.X Lvm6.FD

/-- Apply one elementary binary change of coordinates, using registers 7–8 as workspace. -/
def shearCode (r : Nat) (g : Shear) : List Prim :=
  [.const 7 (toWord g.bit), .op .shr 8 r 7, .op .and 8 8 cOne,
   .const 7 (toWord g.targets), .op .mul 8 8 7, .op .xor r r 8]

def basisCode (r : Nat) : List Shear → XIR
  | [] => .blk []
  | g :: gs => .seq (.blk (shearCode r g)) (basisCode r gs)

theorem shear_word (g : Shear) (hk : g.bit < 64) (n : Nat) (hn : n < 2^64) :
    XOp.xor.eval (toWord n) (XOp.mul.eval
      (XOp.and.eval (XOp.shr.eval (toWord n) (toWord g.bit)) 1)
      (toWord g.targets)) = toWord (g.run n) := by
  rw [shr_toWord hn hk, and_one_toWord ((Nat.div_le_self _ _).trans_lt hn), bit_eq]
  cases h : n.testBit g.bit <;> simp [h, Shear.run, XOp.eval, toWord, BitVec.ofNat_xor]

theorem shear_sem (r : Nat) (hr : 8 < r) (hr' : r < 256) (g : Shear) (hk : g.bit < 64)
    (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (.blk (shearCode r g)) s).M r = toWord (g.run (rd s.M r).toNat) := by
  have hz : 256 ≤ s.M.size := hM.1
  have hc : rd s.M 0 = 1 := hM.2 0 (by decide)
  have hr0 : r ≠ cOne := by simp only [cOne]; omega
  have h7 : (7 : Nat) ≠ cOne := by decide
  have h8 : (8 : Nat) ≠ cOne := by decide
  rw [semBlk]
  simp (disch := first | decide | (try simp only [size_set]); omega) only
    [shearCode, runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne, hc, cOne]
  simpa only [toWord, BitVec.ofNat_toNat, BitVec.setWidth_eq] using shear_word g hk (rd s.M r).toNat (rd s.M r).isLt

theorem shear_wf (r : Nat) (hr : 8 < r) (g : Shear) : WF (.blk (shearCode r g)) := by
  simp [WF, shearCode, Prim.dst]; omega

theorem basis_wf (r : Nat) (hr : 8 < r) : ∀ gs, WF (basisCode r gs)
  | [] => by simp [basisCode, WF]
  | g::gs => ⟨shear_wf r hr g, basis_wf r hr gs⟩

theorem basis_sem (r : Nat) (hr : 8 < r) (hr' : r < 256) (gs : List Shear)
    (hgs : ∀ g ∈ gs, g.Good ∧ g.bit < 64) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (basisCode r gs) s).M r = toWord (change gs (rd s.M r).toNat) := by
  induction gs generalizing s with
  | nil => simp [basisCode, change, semBlk, runPrims, toWord]
  | cons g gs ih =>
    rw [basisCode, semXIR_seq, ih (fun h hh => hgs h (by simp [hh]))
      _ (inv_sem I (shear_wf r hr g) hM), shear_sem r hr hr' g (hgs g (by simp)).2 I s hM,
      toNat_toWord ((g.bounded (hgs g (by simp)).1) (rd s.M r).isLt)]
    rfl

theorem basis_no_write (r q : Nat) (hr : q ≠ r) (h1 : q ≠ 7) (h2 : q ≠ 8) :
    ∀ gs, ¬ Writes (basisCode r gs) q
  | [] => by simp [basisCode, Writes]
  | g::gs => by
    simp [basisCode, Writes, shearCode, Prim.dst, hr.symm, h1.symm, h2.symm,
      hr, h1, h2, basis_no_write r q hr h1 h2 gs]

theorem basis_cost (r t : Nat) : ∀ gs, cost (basisCode r gs) t = 12*gs.length + 1
  | [] => rfl
  | g::gs => by simp [basisCode, cost, shearCode, blkSteps, basis_cost r t gs]; omega

theorem basis_size (r : Nat) : ∀ gs, sizeIR (basisCode r gs) = 12*gs.length + 1
  | [] => rfl
  | g::gs => by simp [basisCode, sizeIR, shearCode, blkSteps, basis_size r gs]; omega


theorem basis_low (r : Nat) (hr : r < regs) : ∀ gs, Lo (basisCode r gs)
  | [] => by simp [basisCode, Lo]
  | g::gs => by simp [basisCode, Lo, shearCode, Prim.dst, regs, basis_low r hr gs]; exact hr

theorem basis_get (r q : Nat) (hr : 8 < r) (hq : q < regs) (hqr : q ≠ r) (h1 : q ≠ 7)
    (h2 : q ≠ 8) (gs : List Shear) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (basisCode r gs) s).M q = rd s.M q :=
  frame I _ s (basis_wf r hr gs) hM q hq (basis_no_write r q hqr h1 h2 gs)

theorem gates_bounded : ∀ g ∈ gates, g.Good ∧ g.bit < 64 := by
  have e : gates.all (fun g => decide (g.bit < 64)) = true := by decide
  exact fun g hg => ⟨gates_good g hg, of_decide_eq_true (List.all_eq_true.mp e g hg)⟩

end Lvm6.Subfield32.Machine
end


-- ===== Subfield32MachineOps.lean =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.Machine
open Lvm.X RecursionFast Lvm6.FD

theorem basis_frame (d q : Nat) (hd : 8 < d) (hd' : d < regs) (hq : q < 5 ∨ 9 ≤ q) (hqd : q ≠ d)
    (gs : List Shear) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (basisCode d gs) s).M q = rd s.M q := by
  by_cases h : q < regs
  · exact basis_get d q hd h hqd (by omega) (by omega) gs I s hM
  · exact hframe I _ s (basis_low d hd' gs) q (by omega)

def copyPoint (d b : Nat) : XIR := .seq (.blk [.op .or d b b]) (basisCode d gates)

theorem copyPoint_wf (d b : Nat) (hd : 8 < d) : WF (copyPoint d b) :=
  ⟨by simp [WF, Prim.dst]; omega, basis_wf d hd gates⟩

theorem copyPoint_eq (d b : Nat) (hd : 8 < d) (hd' : d < regs) (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (copyPoint d b) s).M d = toWord (encode (rd s.M b).toNat) := by
  rw [copyPoint, semXIR_seq, basis_sem d hd hd' gates gates_bounded I _
    (inv_sem I (copyPoint_wf d b hd).1 hM), semBlk]
  simp only [runPrims, List.foldl, Prim.run, rd_set_self (hd'.trans_le hM.1), XOp.eval, BitVec.or_self]
  rfl

theorem copyPoint_frame (d b q : Nat) (hd : 8 < d) (hd' : d < regs) (hq : q < 5 ∨ 9 ≤ q) (hqd : q ≠ d)
    (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (copyPoint d b) s).M q = rd s.M q := by
  rw [copyPoint, semXIR_seq, basis_frame d q hd hd' hq hqd gates I _ (inv_sem I (copyPoint_wf d b hd).1 hM), semBlk]
  simp only [runPrims, List.foldl, Prim.run, rd_set_ne hqd.symm]

theorem copyPoint_heap (d b q : Nat) (hd : 8 < d) (hd' : d < regs) (hq : regs ≤ q)
    (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I (copyPoint d b) s).M q = rd s.M q :=
  copyPoint_frame d b q hd hd' (Or.inr (by unfold regs at hq; omega))
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le hd' hq)) I s hM

def mulPoint : XIR := .seq (copyPoint zU zI) (mulK zU zW zU)

theorem mulPoint_wf : WF mulPoint := ⟨copyPoint_wf _ _ (by decide), wf_mulK _ _ _ (by decide)⟩

theorem mulPoint_eq (I : Array Word) (s : St) (hM : Inv s.M) :
    rdK (semXIR I mulPoint s).M zU = rdK s.M zW * point (rd s.M zI).toNat := by
  have v : rdK (semXIR I (copyPoint zU zI) s).M zU = point (rd s.M zI).toNat :=
    congrArg wK (copyPoint_eq zU zI (by decide) (by decide) I s hM)
  rw [mulPoint, semXIR_seq, mulK_sem (inv_sem I mulPoint_wf.1 hM) (by decide) (by decide) (by decide) (by decide),
    rdK_eq (copyPoint_frame zU zI zW (by decide) (by decide) (by decide) (by decide) I s hM),
    v]

theorem mulPoint_frame (q : Nat) (hq : q < 5 ∨ 9 ≤ q) (hqd : q ≠ zU)
    (I : Array Word) (s : St) (hM : Inv s.M) : rd (semXIR I mulPoint s).M q = rd s.M q := by
  rw [mulPoint, semXIR_seq, mulK, sem_blk, mulKC_frame _ _ _ hq hqd]
  exact copyPoint_frame zU zI q (by decide) (by decide) hq hqd I s hM

def mulIndex : XIR := .seq (mulK zU zS1 zW) (basisCode zU gates.reverse)
theorem mulIndex_wf : WF mulIndex := ⟨wf_mulK _ _ _ (by decide), basis_wf _ (by decide) _⟩

theorem rdK_word (M : Mem) (r : Nat) : (rdK M r).toBitVec.toNat = (rd M r).toNat := by
  simp only [rdK, wK, BF64.toBitVec_ofBitVec]

theorem mulIndex_eq (I : Array Word) (s : St) (hM : Inv s.M) :
    (rd (semXIR I mulIndex s).M zU).toNat =
      decode (rdK s.M zS1 * rdK s.M zW).toBitVec.toNat := by
  have h := mulK_sem (I := I) (s := s) hM (d := zU) (a := zS1) (b := zW)
    (by decide) (by decide) (by decide) (by decide)
  rw [mulIndex, semXIR_seq, basis_sem zU (by decide) (by decide) gates.reverse
    (fun g hg => gates_bounded g (List.mem_reverse.mp hg)) I _ (inv_sem I mulIndex_wf.1 hM)]
  rw [toNat_toWord (change_bounded (fun g hg => (gates_bounded g (List.mem_reverse.mp hg)).1) (rd _ _).isLt)]
  change decode _ = decode _
  apply congrArg decode
  rw [← h, rdK_word]

theorem mulIndex_frame (q : Nat) (hq : q < 5 ∨ 9 ≤ q) (hqd : q ≠ zU)
    (I : Array Word) (s : St) (hM : Inv s.M) : rd (semXIR I mulIndex s).M q = rd s.M q := by
  rw [mulIndex, semXIR_seq, basis_frame zU q (by decide) (by decide) hq hqd _ I _ (inv_sem I mulIndex_wf.1 hM),
    mulK, sem_blk, mulKC_frame _ _ _ hq hqd]

end Lvm6.Subfield32.Machine
end


-- ===== Subfield32Static.lean =====
section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace Lvm6.Subfield32.Static
open Lvm.X Lvm6.FD

def writesB : XIR → Nat → Bool
  | .blk p, i => p.any fun q => q.dst == i
  | .load d _, i | .input d _, i => i == d
  | .store .., i => i == cTmp
  | .out _, _ => false
  | .seq p q, i | .ite _ p q, i => writesB p i || writesB q i
  | .loopK c _ _ p, i => i == c || i == cTmp || writesB p i
  | .loopT c _ _ p, i => i == c || writesB p i

theorem writesB_iff (p : XIR) (i : Nat) : writesB p i = true ↔ Writes p i := by
  induction p <;> simp_all [writesB, Writes, or_assoc]

def wellFormed : XIR → Bool
  | .blk ps => ps.all fun p => decide (4 ≤ p.dst)
  | .load d _ | .input d _ => decide (4 ≤ d)
  | .store a _ => a != cTmp
  | .out _ => true
  | .seq p q | .ite _ p q => wellFormed p && wellFormed q
  | .loopK c n _ b | .loopT c n _ b =>
    decide (4 < c ∧ n ≠ c ∧ n ≠ cTmp) && decide (c < regs) && !writesB b c && wellFormed b

theorem wellFormed_iff (p : XIR) : wellFormed p = true ↔ WF p := by
  induction p <;> simp_all [wellFormed, WF, ← writesB_iff, and_assoc]

def fixed : XIR → Bool
  | .seq p q | .ite _ p q => fixed p && fixed q
  | .loopK _ _ _ p => fixed p
  | .loopT .. => false
  | _ => true

theorem fixed_iff (p : XIR) : fixed p = true ↔ NoLoopT p := by
  induction p <;> simp_all [fixed, NoLoopT]

theorem cost_fixed (p : XIR) (t : Nat) (h : NoLoopT p) : cost p t = cost p 0 := by
  induction p <;> simp_all [cost, NoLoopT]

theorem outs_zero (p : XIR) (t : Nat) (h : hasOutF p = false) : outs p t = 0 := by
  induction p <;> simp_all [outs, hasOutF]

end Lvm6.Subfield32.Static
end


-- ===== every L1 (ptK) -> L2 (B32) bridge & WtEB32 =====
section
set_option autoImplicit false
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Whir.Sound Polynomial Finset
open scoped ENNReal

/-- `Subfield32` `lowMsgF` of a `B32` novel-basis sum: for `m ≤ 2^κ`, coefficients below `2^κ` are preserved. -/
theorem novel_two_pow_add_b32 {κ y : ℕ} (hκ : κ < 64) (hy : y < 2 ^ κ) :
    Lvm6.Subfield32.Whir.novel (2 ^ κ + y) =
      Lvm6.Subfield32.Whir.novel y * Lvm6.Subfield32.Whir.normVanishing κ := by
  have hyκ : y.testBit κ = false := Nat.testBit_lt_two_pow hy
  have hb : ∀ i, i ≠ κ → (2 ^ κ + y).testBit i = y.testBit i := by
    intro i hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · exact Nat.testBit_two_pow_add_gt h y
    · have h2 : 2 ^ (κ + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at h2
      have h3 : y < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow (show 2 ^ κ + y < 2 ^ i by omega), Nat.testBit_lt_two_pow h3]
  have hk : (2 ^ κ + y).testBit κ = true := by rw [Nat.testBit_two_pow_add_eq, hyκ]; rfl
  rw [Lvm6.Subfield32.Whir.novel, Lvm6.Subfield32.Whir.novel,
    ← Finset.mul_prod_erase _ _ (mem_range.2 hκ),
    ← Finset.mul_prod_erase (range 64) _ (mem_range.2 hκ), hk, hyκ]
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [hb i (mem_erase.1 hi).1]

theorem novelF_two_pow_add_b32 {F : Type} [Field F] [Algebra K F] {κ y : ℕ} (hκ : κ < 64) (hy : y < 2 ^ κ) :
    ∃ q : F[X], novelF (F := F) (2 ^ κ + y) = vanF κ * q := by
  refine ⟨C (algebraMap K F (Lvm6.Subfield32.Whir.vanishingAt κ (Lvm6.Subfield32.Whir.basisVec κ))⁻¹) *
    novelF y, ?_⟩
  rw [novelF, novel_two_pow_add_b32 hκ hy, Polynomial.map_mul, Lvm6.Subfield32.Whir.normVanishing,
    Polynomial.map_mul, Polynomial.map_C, ← vanF]
  ring

theorem lowMsgF_sum_novelF_b32 {F : Type} [Field F] [Algebra K F] {κ m : ℕ} (hκ : κ < 64) (hm : m ≤ 2 ^ κ)
    (c : ℕ → F) (u : Fin κ → Bool) :
    lowMsgF κ (∑ x ∈ range (2 ^ κ + m), C (c x) * novelF (F := F) x) u =
      c (Lvm6.Subfield32.Whir.bitsToNat u) := by
  rw [Finset.sum_range_add, map_add]
  have h1 : ∑ x ∈ range (2 ^ κ), C (c x) * novelF (F := F) x =
      msgPolyF κ (fun v ↦ c (Lvm6.Subfield32.Whir.bitsToNat v)) := by
    rw [msgPolyF, LinearMap.coe_mk, AddHom.coe_mk,
      ← (Lvm6.Subfield32.Whir.bitsEquiv κ).symm.sum_comp,
      ← Fin.sum_univ_eq_sum_range (fun x ↦ C (c x) * novelF (F := F) x) (2 ^ κ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : Lvm6.Subfield32.Whir.bitsToNat ((Lvm6.Subfield32.Whir.bitsEquiv κ).symm i) = i.val := by
      rw [← Lvm6.Subfield32.Whir.bitsEquiv_val, Equiv.apply_symm_apply]
    dsimp only
    rw [hi, smul_eq_C_mul]
  have h2 : lowMsgF κ (∑ x ∈ range m, C (c (2 ^ κ + x)) * novelF (F := F) (2 ^ κ + x)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨q, hq⟩ := novelF_two_pow_add_b32 (F := F) hκ ((mem_range.1 hx).trans_le hm)
    rw [hq, ← mul_assoc, mul_comm (C (c (2 ^ κ + x))), mul_assoc,
      lowMsgF_vanF_mul (F := F) (κ := κ) (Nat.le_of_lt hκ)]
  have h3 : lowMsgF κ (msgPolyF κ (fun v ↦ c (Lvm6.Subfield32.Whir.bitsToNat v))) =
      fun v ↦ c (Lvm6.Subfield32.Whir.bitsToNat v) := by
    have := lowMsgF_msgPolyF_add (F := F) (κ := κ) (Nat.le_of_lt hκ)
      (fun v ↦ c (Lvm6.Subfield32.Whir.bitsToNat v)) 0
    rwa [mul_zero, add_zero] at this
  rw [h1, h2, h3, Pi.add_apply, Pi.zero_apply, add_zero]

/-- `Lvm.Nb.novelX Lvm6.Subfield32.point` equals `Lvm6.Subfield32.Whir.novel` for `x < 2^64`. -/
theorem subW_point (v : ℕ) : Lvm.Nb.subW Lvm6.Subfield32.point v = Lvm6.Subfield32.Whir.vanishing v := by
  rw [Lvm.Nb.subW, Lvm6.Subfield32.Whir.vanishing]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [sub_eq_add_neg, ← C_neg, CharTwo.neg_eq]

theorem normW_point (v : ℕ) : Lvm.Nb.normW Lvm6.Subfield32.point v = Lvm6.Subfield32.Whir.normVanishing v := by
  rw [Lvm.Nb.normW, Lvm6.Subfield32.Whir.normVanishing, subW_point]
  congr 3
  rw [Lvm6.Subfield32.Whir.vanishing, eval_prod, Lvm6.Subfield32.Whir.vanishingAt]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [eval_add, eval_X, eval_C]
  rfl

theorem novelX_point {x : ℕ} (hx : x < 2 ^ 64) :
    Lvm.Nb.novelX Lvm6.Subfield32.point x = Lvm6.Subfield32.Whir.novel x := by
  rw [Lvm.Nb.novelX_eq_bitProd Lvm6.Subfield32.point hx, Lvm.Nb.bitProd, Lvm.Nb.bitSel,
    Lvm6.Subfield32.Whir.novel]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact normW_point i
  · rfl

/-- **`WtEB32`**: Level-2 weights over `B32` novel basis (`lowMsgF` from `Subfield32`). -/
noncomputable def denEB32 {m : ℕ} (κ : ℕ) (Φ : List E2 → E2) : Tup E2 m →ₗ[E2] E2 where
  toFun U := ∑ u : Fin m → Bool, ∑ c : Fin κ → Bool, Φ (bl u ++ bl c) * lowMsgF κ (U u) c
  map_add' U V := by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a U := by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem denEB32_join {m : ℕ} (κ : ℕ) (Φ : List E2 → E2) (P G : Tup E2 m) :
    denEB32 (m := m + 1) κ Φ (joinT P G) =
      ∑ u : Fin m → Bool, ∑ c : Fin κ → Bool, (Φ (0 :: (bl u ++ bl c)) * lowMsgF κ (P u) c +
        Φ (1 :: (bl u ++ bl c)) * lowMsgF κ (G u) c) := by
  show (∑ v : Fin (m + 1) → Bool, ∑ c : Fin κ → Bool,
    Φ (bl v ++ bl c) * lowMsgF κ (joinT P G v) c) = _
  rw [Lvm6.Whir.sum_cube_succ (fun v ↦ ∑ c : Fin κ → Bool, Φ (bl v ++ bl c) * lowMsgF κ (joinT P G v) c),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [joinT_false, joinT_true, bl_cons, bl_cons]
  simp only [Bool.false_eq_true, ite_false, ite_true, List.cons_append]

theorem denEB32_fold {m : ℕ} (κ : ℕ) (Φ : List E2 → E2) (α : E2) :
    denEB32 (m := m) κ (foldTab Φ α) = foldFn (denEB32 (m := m + 1) κ Φ) α := by
  refine LinearMap.ext fun P ↦ ?_
  rw [foldFn_apply]
  have hl : (inlT P : Tup E2 (m + 1)) = joinT P 0 := rfl
  have hr : (inrT P : Tup E2 (m + 1)) = joinT 0 P := rfl
  rw [hl, hr, denEB32_join, denEB32_join]
  show (∑ u : Fin m → Bool, ∑ c : Fin κ → Bool,
    foldTab Φ α (bl u ++ bl c) * lowMsgF κ (P u) c) = _
  simp only [Pi.zero_apply, map_zero, Pi.zero_apply, mul_zero, add_zero, zero_add, Finset.mul_sum,
    ← Finset.sum_add_distrib, foldTab]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

noncomputable def WtEB32 : WtIface E2 where
  Wt _ := ℕ × (List E2 → E2)
  den w := denEB32 w.1 w.2
  wFold w α := (w.1, foldTab w.2 α)
  den_wFold w α := denEB32_fold w.1 w.2 α

/-- Admitted weights on `WtEB32`: `w.1 = κ` and `w.2` multiaffine on `m + κ` variables. -/
def wokEB32 (κ m : ℕ) (w : WtEB32.Wt (0 + m)) : Prop := w.1 = κ ∧ MA (m + κ) w.2

/-- **Hybrid L1 (`ptK`) -> L2 (`B32`) `TailIface`**: L1 evaluates on `Lvm6.Whir.domE h` (`K.ofBits`),
L2 evaluates on `Subfield32.Deployed.domE h'` (`Subfield32.point` in `B32`), and `key` extracts L2's
`B32`-novel-basis coefficients `lowMsgF κ'` while `φ` encodes them in L1's `ptK` novel basis `Lvm6.Whir.msgPolyF`. -/
noncomputable def phiL1toL2 (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) :
    Tup E2 (0 + ℓ') →ₗ[E2] Tup E2 0 where
  toFun U _ := Lvm6.Whir.msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U)
  map_add' U V := by funext r; simp
  map_smul' c U := by funext r; simp

theorem phiL1toL2_apply (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (U : Tup E2 (0 + ℓ'))
    (r : Fin 0 → Bool) :
    phiL1toL2 κ' ℓ' ko hκ U r = Lvm6.Whir.msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) := rfl

open Classical in
noncomputable def tailE2_L1toL2 (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    TailIface E2 (2 ^ h) (2 ^ h') (0 + ℓ') where
  dom := Lvm6.Whir.domE h hh
  dom' := domE h' hh'
  d := 2 ^ (ko + 1) - 1 + ℓ
  d' := 2 ^ κ' - 1 + ℓ'
  Msg := (Fin (ko + 1) → Bool) → E2
  msgDec := inferInstance
  key := keyE κ' ℓ' ko hκ
  φ := phiL1toL2 κ' ℓ' ko hκ
  φ_key U V hUV := by
    funext r
    show Lvm6.Whir.msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) = Lvm6.Whir.msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ V)
    rw [hUV]
  nh := ℓ
  hp hi := fun _ ↦ Lvm6.Whir.highF (ko + 1) ℓ hi
  cand_deg U hi _ := fun r ↦ by
    rw [Pi.add_apply, phiL1toL2_apply]
    exact Lvm6.Whir.natDegree_msg_high_le hko hℓ hℓ' _ hi
  ko := ko
  ood z := mleEval z ∘ₗ keyE κ' ℓ' ko hκ
  ood_key z U V hUV := by simp [hUV]
  δ := ko + 1
  ood_sep U V _ _ hk := by
    simp only [LinearMap.coe_comp, Function.comp_apply]
    exact card_mle_eq_le hk
  kq := kq
  t := t
  pos := posE2 h c (kq + 1) t hc ht
  card_pos S := by
    have := card_posE2 hc hch ht S
    rw [card_E2] at this ⊢
    exact this

/-- `WtE.den (ko + 1, Φ)` on `phiL1toL2 U` equals `WtEB32.den (κ', Φ) U`. -/
theorem denE_phiL1toL2 (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 ≤ 64)
    (Φ : List E2 → E2) (U : Tup E2 (0 + ℓ')) :
    Lvm6.Whir.denE (m := 0) (ko + 1) Φ (phiL1toL2 κ' ℓ' ko hκ U) =
      denEB32 (m := 0 + ℓ') κ' Φ U := by
  simp only [Lvm6.Whir.denE, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique, bl_zero,
    List.nil_append, phiL1toL2_apply, Lvm6.Whir.lowMsgF_msgPolyF hko]
  rw [← (Lvm6.Whir.splitE κ' ℓ' ko hκ).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hbl : bl (Lvm6.Whir.splitE κ' ℓ' ko hκ (u, c)) = bl u ++ bl c := by
    apply List.ext_getElem
    · simp [bl]; omega
    · intro i h1 h2
      simp only [bl, List.getElem_ofFn, Lvm6.Whir.splitE_apply]
      by_cases hi : i < 0 + ℓ'
      · rw [dite_eq_left hi, List.getElem_append_left (by simp; omega)]
        simp
      · rw [dite_eq_right hi, List.getElem_append_right (by simp; omega)]
        simp
  rw [hbl]
  congr 1
  simp [keyE, Lvm6.Whir.splitE, Equiv.arrowCongr_apply]

/-- Evaluation of `phiL1toL2 U` at L1 point `Lvm6.Whir.domE h x` equals `denEB32 κ' (colL (ko+1) x) U`. -/
theorem evx_phiL1toL2 (κ' ℓ' ko : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 ≤ 64) (h : ℕ)
    (hh : h ≤ 64) (x : Fin (2 ^ h)) (U : Tup E2 (0 + ℓ')) :
    evx (Lvm6.Whir.domE h hh) x (phiL1toL2 κ' ℓ' ko hκ U) =
      denEB32 (m := 0 + ℓ') κ' (Lvm6.Whir.colL (ko + 1) x) U := by
  have h1 : evx (Lvm6.Whir.domE h hh) x (phiL1toL2 κ' ℓ' ko hκ U) =
      ∑ w : Fin (ko + 1) → Bool, keyE κ' ℓ' ko hκ U w * Lvm6.Whir.colL (ko + 1) x (bl w) := by
    simp only [evx, LinearMap.coe_mk, AddHom.coe_mk, phiL1toL2_apply, Lvm6.Whir.msgPolyF,
      eval_finsetSum, eval_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [Lvm6.Whir.colL, Lvm6.Whir.prodL_bl]
    show (Polynomial.map (algebraMap K E2) (LeanVM.Protocol.Whir.novel (LeanVM.Protocol.Whir.bitsToNat w))).eval
        (algebraMap K E2 (K.ofBits x)) = _
    rw [eval_map, eval₂_at_apply, LeanVM.Protocol.Whir.eval_novel,
      LeanVM.Protocol.Whir.novelAt_bitsToNat hko, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hw : w i <;> simp [hw]
  rw [h1, ← denE_phiL1toL2 κ' ℓ' ko hκ hko]
  simp only [Lvm6.Whir.denE, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique, bl_zero,
    List.nil_append, phiL1toL2_apply, Lvm6.Whir.lowMsgF_msgPolyF hko]
  refine Finset.sum_congr rfl fun w _ ↦ mul_comm _ _

/-- **Verifier's no-OOD glue from L1 (`WtE`) to L2 (`WtEB32`)**: `w.2 + Σ_{k<t} λ^(k+1) · colL (ko+1) (ps k)`. -/
noncomputable def wGlue0_L1toL2 (κ' ko t h : ℕ) (w : Lvm6.Whir.WtE.Wt 0) (lam : E2)
    (ps : Fin t → Fin (2 ^ h)) : WtEB32.Wt (0 + (ko + 1 - κ')) :=
  (κ', fun y ↦ w.2 y + ∑ k : Fin t, lam ^ ((k : ℕ) + 1) * Lvm6.Whir.colL (ko + 1) (ps k) y)

theorem hglue0_L1toL2 {ko ℓ κ' ℓ' t h : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (w : Lvm6.Whir.WtE.Wt (0 + ℓ))
    (hw : Lvm6.Whir.wokE (ko + 1) ℓ w) (rs : List (Rnd E2)) (lam : E2) (ps : Fin t → Fin (2 ^ h)) :
    wokEB32 κ' ℓ' (κ', fun y ↦ (wFolds Lvm6.Whir.WtE ℓ rs w).2 y +
      ∑ k : Fin t, lam ^ ((k : ℕ) + 1) * Lvm6.Whir.colL (ko + 1) (ps k) y) := by
  refine ⟨rfl, ?_⟩
  have hn : ℓ' + κ' = ko + 1 := by omega
  rw [hn]
  exact MA_add (Lvm6.Whir.MA_wFolds ℓ (ko + 1) rs w hw.2)
    (MA_sum _ _ fun k _ ↦ MA_mul_const _ (Lvm6.Whir.MA_colL _ _))

/-- `denEB32` of the glued L2 weight equals `w(φ U) + Σ_{k<t} λ^(k+1) · (φ U)(domE h (ps k))`. -/
theorem den_wGlue0_L1toL2 {ko ℓ' κ' t h : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 ≤ 64)
    (hh : h ≤ 64) (w : Lvm6.Whir.WtE.Wt 0) (hw : w.1 = ko + 1) (lam : E2)
    (ps : Fin t → Fin (2 ^ h)) (U : Tup E2 (0 + ℓ')) :
    WtEB32.den (m := 0 + ℓ') (κ', fun y ↦ w.2 y +
        ∑ k : Fin t, lam ^ ((k : ℕ) + 1) * Lvm6.Whir.colL (ko + 1) (ps k) y) U =
      Lvm6.Whir.WtE.den w (phiL1toL2 κ' ℓ' ko hκ U) +
        ∑ k : Fin t, lam ^ ((k : ℕ) + 1) * evx (Lvm6.Whir.domE h hh) (ps k) (phiL1toL2 κ' ℓ' ko hκ U) := by
  show denEB32 κ' _ U = Lvm6.Whir.denE w.1 w.2 (phiL1toL2 κ' ℓ' ko hκ U) + _
  rw [hw, denE_phiL1toL2 κ' ℓ' ko hκ hko]
  simp only [evx_phiL1toL2 κ' ℓ' ko hκ hko h hh]
  simp only [denEB32, LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  have h1 :
      ∑ u : Fin (0 + ℓ') → Bool, ∑ c : Fin κ' → Bool, ∑ k : Fin t,
        lam ^ ((k : ℕ) + 1) * Lvm6.Whir.colL (ko + 1) (ps k) (bl u ++ bl c) * lowMsgF κ' (U u) c =
      ∑ u : Fin (0 + ℓ') → Bool, ∑ k : Fin t, ∑ c : Fin κ' → Bool,
        lam ^ ((k : ℕ) + 1) * (Lvm6.Whir.colL (ko + 1) (ps k) (bl u ++ bl c) * lowMsgF κ' (U u) c) :=
    Finset.sum_congr rfl fun u _ ↦ (Finset.sum_comm).trans <|
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [h1, Finset.sum_comm]

end Lvm6.Subfield32.Deployed
end
