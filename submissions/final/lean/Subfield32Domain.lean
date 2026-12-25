import LvmNovelBasis

section
-- Subfield32Basis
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
