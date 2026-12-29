import LvmNovelBasis

-- Subfield32Basis.lean
section
set_option autoImplicit false
namespace Lvm6.Subfield32
open LeanVM.Parameters
structure Shear where
  bit:Nat
  targets:Nat
  deriving DecidableEq,Repr
namespace Shear
def Good (s:Shear):Prop:=s.targets < 2^64∧s.targets.testBit s.bit=false
instance (s:Shear):Decidable s.Good:=inferInstanceAs (Decidable (_∧_))
def run (s:Shear) (a:Nat):Nat:=if a.testBit s.bit then a ^^^ s.targets else a
theorem invol (s:Shear) (hg:s.Good) (a:Nat):s.run (s.run a)=a:=by
  unfold run
  cases h:a.testBit s.bit <;> simp [h,Nat.testBit_xor,hg.2,Nat.xor_assoc]
theorem additive (s:Shear) (a b:Nat):s.run (a ^^^ b)=s.run a ^^^ s.run b:=by
  unfold run
  cases h:a.testBit s.bit <;> cases k:b.testBit s.bit <;> simp [h,k,Nat.testBit_xor]
  all_goals
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> cases s.targets.testBit i <;> decide
theorem bounded (s:Shear) (hg:s.Good) {a:Nat} (ha:a < 2^64):s.run a < 2^64:=by
  unfold run
  split
  · exact Nat.xor_lt_two_pow ha hg.1
  · exact ha
end Shear
def change:List Shear→Nat→Nat
  | [],a => a
  | s::ss,a => change ss (s.run a)
theorem change_inj {ss:List Shear} (hg : ∀ s∈ss,s.Good):Function.Injective (change ss):=by
  induction ss with
  | nil => exact fun _ _ eq => eq
  | cons s ss ih =>
    intro a b h
    have hs:=hg s (by simp)
    have h':s.run a=s.run b:=ih (fun v hv => hg v (by simp [hv])) h
    simpa [s.invol hs] using congrArg s.run h'
theorem change_xor (ss:List Shear) (a b:Nat):change ss (a ^^^ b)=change ss a ^^^ change ss b:=by
  induction ss generalizing a b with
  | nil => rfl
  | cons s ss ih => simp only [change,Shear.additive,ih]
theorem change_bounded {ss:List Shear} (hg : ∀ s∈ss,s.Good) {a:Nat} (ha:a < 2^64) :
    change ss a < 2^64:=by
  induction ss generalizing a with
  | nil => exact ha
  | cons s ss ih =>
    exact ih (fun v hv => hg v (by simp [hv])) (s.bounded (hg s (by simp)) ha)
end Lvm6.Subfield32
end

-- Subfield32Domain.lean
section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 80000000
namespace Lvm6.Subfield32
open LeanVM.Parameters
def gates:List Shear:=[
  ⟨63,0x12af9beef67bc658⟩,⟨62,0x3b3de32c87c7d66b⟩,⟨62,0x8000000000000000⟩,
  ⟨63,0x4000000000000000⟩,⟨62,0x8000000000000000⟩,⟨61,0x049bdf9582e01b65⟩,
  ⟨61,0x8000000000000000⟩,⟨63,0x2000000000000000⟩,⟨61,0x8000000000000000⟩,
  ⟨60,0x6656cfdeaf9196fc⟩,⟨59,0xa670d41b1fb2478e⟩,⟨59,0x1000000000000000⟩,
  ⟨60,0x0800000000000000⟩,⟨59,0x1000000000000000⟩,⟨58,0x708dc55ba0507ea2⟩,
  ⟨57,0x4093e687ae4d84d9⟩,⟨57,0x1000000000000000⟩,⟨60,0x0200000000000000⟩,
  ⟨57,0x1000000000000000⟩,⟨56,0xf0dbba3bfd2e0782⟩,⟨55,0x7004ec53905692b8⟩,
  ⟨54,0xc017202fabd95165⟩,⟨54,0x0200000000000000⟩,⟨57,0x0040000000000000⟩,
  ⟨54,0x0200000000000000⟩,⟨53,0x1e1fde10318d7d43⟩,⟨53,0x0080000000000000⟩,
  ⟨55,0x0020000000000000⟩,⟨53,0x0080000000000000⟩,⟨52,0xddcab3d824d03b03⟩,
  ⟨52,0x0020000000000000⟩,⟨53,0x0010000000000000⟩,⟨52,0x0020000000000000⟩,
  ⟨51,0xda06ac76e718df3f⟩,⟨51,0x0100000000000000⟩,⟨56,0x0008000000000000⟩,
  ⟨51,0x0100000000000000⟩,⟨50,0x6730924f4e0342d3⟩,⟨49,0x1111f5427a4e988e⟩,
  ⟨48,0x643af8ef942ff51e⟩,⟨47,0x5b71142b057933f5⟩,⟨46,0x336d38b9b2e15b51⟩,
  ⟨46,0x0000800000000000⟩,⟨47,0x0000400000000000⟩,⟨46,0x0000800000000000⟩,
  ⟨45,0x428c83552bbdd0f4⟩,⟨45,0x0000400000000000⟩,⟨46,0x0000200000000000⟩,
  ⟨45,0x0000400000000000⟩,⟨44,0x84d1490a3ab75ed7⟩,⟨43,0xeb31479b0152cbea⟩,
  ⟨42,0x4660f1a955f74db8⟩,⟨42,0x0000080000000000⟩,⟨43,0x0000040000000000⟩,
  ⟨42,0x0000080000000000⟩,⟨41,0x2120b9e6759acd7c⟩,⟨41,0x0000040000000000⟩,
  ⟨42,0x0000020000000000⟩,⟨41,0x0000040000000000⟩,⟨40,0xa0bc90378f63c51a⟩,
  ⟨39,0xe463a869f91f4107⟩,⟨38,0x167c4c217f7f3073⟩,⟨37,0xff47a1161defe440⟩,
  ⟨37,0x0000004000000000⟩,⟨38,0x0000002000000000⟩,⟨37,0x0000004000000000⟩,
  ⟨36,0x21143ae2608d1ab7⟩,⟨35,0xb7b0ef567f3a6778⟩,⟨34,0x196721220460cfef⟩,
  ⟨33,0x25f8b141b3faa2ef⟩,⟨33,0x0000002000000000⟩,⟨37,0x0000000200000000⟩,
  ⟨33,0x0000002000000000⟩,⟨32,0xf806cc64209b7f72⟩,⟨32,0x0000000200000000⟩,
  ⟨33,0x0000000100000000⟩,⟨32,0x0000000200000000⟩,⟨31,0xeb55548e2eb8fd33⟩,
  ⟨30,0x5fcdda7a1b3e30f8⟩,⟨30,0x0000000100000000⟩,⟨32,0x0000000040000000⟩,
  ⟨30,0x0000000100000000⟩,⟨29,0xf35117b55ed28961⟩,⟨28,0x1226616ccc8ba7ee⟩,
  ⟨28,0x0000000020000000⟩,⟨29,0x0000000010000000⟩,⟨28,0x0000000020000000⟩,
  ⟨27,0x47db9f5542597c6c⟩,⟨27,0x0000000020000000⟩,⟨29,0x0000000008000000⟩,
  ⟨27,0x0000000020000000⟩,⟨26,0x1aef05231192fcf4⟩,⟨25,0x0028abb751b2cf71⟩,
  ⟨25,0x0000000004000000⟩,⟨26,0x0000000002000000⟩,⟨25,0x0000000004000000⟩,
  ⟨24,0xfc6959c70009a196⟩,⟨24,0x0000000004000000⟩,⟨26,0x0000000001000000⟩,
  ⟨24,0x0000000004000000⟩,⟨23,0xad3bc36ba6541dba⟩,⟨23,0x0000000001000000⟩,
  ⟨24,0x0000000000800000⟩,⟨23,0x0000000001000000⟩,⟨22,0xeedc4d468333ade7⟩,
  ⟨22,0x0000000000800000⟩,⟨23,0x0000000000400000⟩,⟨22,0x0000000000800000⟩,
  ⟨21,0xe9e48c215fcf8371⟩,⟨20,0x4ad8070886ec2dfb⟩,⟨19,0x519f464174425f9b⟩,
  ⟨18,0xe3f01d136cf2f06f⟩,⟨18,0x0000000000080000⟩,⟨19,0x0000000000040000⟩,
  ⟨18,0x0000000000080000⟩,⟨17,0x51802c30ff08e5c7⟩,⟨17,0x0000000000040000⟩,
  ⟨18,0x0000000000020000⟩,⟨17,0x0000000000040000⟩,⟨16,0x1eb7ab909350613d⟩,
  ⟨15,0x4a2a61a3ad187e01⟩,⟨15,0x0000000000020000⟩,⟨17,0x0000000000008000⟩,
  ⟨15,0x0000000000020000⟩,⟨14,0xbc155d0fa48cade1⟩,⟨13,0x0d688647bf95d315⟩,
  ⟨12,0x04e2febc91f3e2b5⟩,⟨11,0xa54b5ecb964e0438⟩,⟨10,0x1d2db6f747a040ba⟩,
  ⟨10,0x0000000000002000⟩,⟨13,0x0000000000000400⟩,⟨10,0x0000000000002000⟩,
  ⟨9,0x0d5462c39713b04c⟩,⟨9,0x0000000000000800⟩,⟨11,0x0000000000000200⟩,
  ⟨9,0x0000000000000800⟩,⟨8,0xa540d14a0b64661e⟩,⟨7,0xee00e1bba9601633⟩,
  ⟨6,0xad24c1983a866400⟩,⟨6,0x0000000000000200⟩,⟨9,0x0000000000000040⟩,
  ⟨6,0x0000000000000200⟩,⟨5,0x55861414a2165416⟩,⟨5,0x0000000000000100⟩,
  ⟨8,0x0000000000000020⟩,⟨5,0x0000000000000100⟩,⟨4,0x58ac9a23d208ac41⟩,
  ⟨3,0x5c79d7311f0ac940⟩,⟨3,0x0000000000000010⟩,⟨4,0x0000000000000008⟩,
  ⟨3,0x0000000000000010⟩,⟨2,0x5d57376e5f9a7d02⟩,⟨2,0x0000000000000008⟩,
  ⟨3,0x0000000000000004⟩,⟨2,0x0000000000000008⟩,⟨1,0xb8c446ceee050a08⟩
]
theorem gates_good : ∀ s∈gates,s.Good:=by
  have hs:gates.all (fun s => decide s.Good)=true:=by decide
  intro s h
  exact of_decide_eq_true (List.all_eq_true.mp hs s h)
def encode (v:Nat):Nat:=change gates v
def point (v:Nat):K:=K.ofBits (encode v)
theorem encode_injective:Function.Injective encode:=change_inj gates_good
theorem encode_bounded {a:Nat} (h:a < 2^64):encode a < 2^64:=change_bounded gates_good h
theorem point_injOn:Set.InjOn point (Set.Iio (2^64)):=by
  intro a ha b hb h
  apply encode_injective
  exact LeanVM.Protocol.Whir.ofBits_injOn (encode_bounded ha) (encode_bounded hb) h
theorem point_xor (a b:Nat):point (a ^^^ b)=point a + point b:=by
  rw [point,encode,change_xor,LeanVM.Protocol.Whir.ofBits_xor]
  rfl
@[simp] theorem point_zero:point 0=0:=by
  have h:=point_xor 0 0
  rw [Nat.zero_xor] at h
  exact add_left_cancel ((add_zero (point 0)).trans h).symm
@[simp] theorem point_one:point 1=1:=by decide
def coordinates:Array Nat := #[
  0x0000000000000001,0xb8c446ceee050a0a,0xe59371a0b19f7702,0x5c79d7311f0ac950,
  0x58ac9a23d208ac45,0x507db9592f84844d,0xad24c1983a866600,0x5e15840fbae936c3,
  0xfcc2ab3699fc7c7d,0x199a05ca03006052,0xaf54807df1cabd91,0x5eb72afd85025c89,
  0xae2f2da36409dd9a,0xfb20ee9b22f7def3,0xe9584eecc4a45719,0x1e04433d5888d53b,
  0x4136253abfe763cc,0xa00c96c8f614b0f7,0x1dd8ddac15ac67a8,0x405b386955231e9e,
  0xfe07faf285508130,0x0bf4d53553e22d10,0xec0bb6c37bfb4031,0xb398486973503bc7,
  0xbf0c6b463a3ced69,0x1f51dad88c98fb65,0x05b339124a4e88f3,0x42ecedebb5f2ae41,
  0x4acae9d1a60e1a70,0xa125d8e2afb19a15,0x0d5c41f1e166752e,0x0b297761883bf096,
  0x0000000000000002,0x71888d9ddc0a140f,0xcb26e341633eee1f,0xb8f3ae623e1592a0,
  0xb1593447a411588a,0xa0fb72b25f09089a,0x5a498330750ccc1b,0xbc2b081f75d26d86,
  0xf985566d33f8f8e1,0x33340b940600c0a4,0x5ea900fbe3957b39,0xbd6e55fb0a04b912,
  0x5c5e5b46c813bb2f,0xf641dd3645efbdfd,0xd2b09dd98948ae29,0x3c08867ab111aa76,
  0x826c4a757fcec798,0x40192d91ec2961f5,0x3bb1bb582b58cf50,0x80b670d2aa463d3c,
  0xfc0ff5e50aa1027b,0x17e9aa6aa7c45a20,0xd8176d86f7f68079,0x673090d2e6a07795,
  0x7e18d68c7479dac9,0x3ea3b5b11931f6ca,0x0b667224949d11e6,0x85d9dbd76be55c82,
  0x9595d3a34c1c34e0,0x424bb1c55f633431,0x1ab883e3c2ccea5c,0x1652eec31077e12c
]
private theorem check_change (ss:List Shear) :
    change ss = List.rec (motive:=fun _ => Nat→Nat) (fun a => a)
      (fun s _ k a => k (Nat.xor a (Nat.mul (Nat.mod (Nat.shiftRight a s.bit) 2) s.targets))) ss:=by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    funext a
    rw [change,ih]
    have ha:s.run a=Nat.xor a (Nat.mul (Nat.mod (Nat.shiftRight a s.bit) 2) s.targets):=by
      change s.run a=a ^^^ (((a >>> s.bit)%2)*s.targets)
      simp only [Shear.run,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,
        Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (a/2^s.bit) with h|h <;> simp [h]
    rw [ha]
private theorem packed_product (m k t x : Nat) (ht : t < 2^64)
    (hm : (m >>> k) % 2^64 = 1)
    (hl : (m % 2^k)*(2^64-1) < 2^k) :
    (((x &&& m)*t) >>> k) % 2^64 = ((x >>> k)%2)*t := by
  have div (y : Nat) (h : (y % 2^k)*t < 2^k) : (y*t) >>> k = (y >>> k)*t := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    conv_lhs => lhs; lhs; rw [← Nat.mod_add_div y (2^k)]
    rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt h,Nat.zero_add]
  have low : (x &&& m)%2^k ≤ m%2^k := by rw [Nat.and_mod_two_pow]; exact Nat.and_le_right
  rw [div _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul low (Nat.le_sub_one_of_lt ht)) hl),
    Nat.shiftRight_and_distrib,Nat.mul_mod,Nat.and_mod_two_pow,hm,Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.mod_eq_of_lt ht]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h|h <;> simp [h] <;> exact ht
private theorem packed_change (ss : List Shear) (hg : ∀ s∈ss, s.Good) (hb : ∀ s∈ss, s.bit < 64)
    (m k : Nat) (hm : (m >>> k) % 2^64 = 1) (hl : (m % 2^k)*(2^64-1) < 2^k)
    (a : Nat) :
    change ss ((a >>> k)%2^64) =
      ((List.rec (motive:=fun _ => Nat→Nat) (fun z => z)
        (fun s _ f z => f (Nat.xor z (Nat.mul (Nat.land (Nat.shiftRight z s.bit) m) s.targets))) ss a) >>> k)%2^64 := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    rw [change,← ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
    apply congrArg (change ss)
    change s.run _ = ((a ^^^ (((a >>> s.bit) &&& m)*s.targets)) >>> k) % 2^64
    rw [Shear.run,Nat.testBit_mod_two_pow,decide_eq_true (hb s (by simp)),Bool.true_and,
      Nat.testBit_shiftRight,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow,
      packed_product _ _ _ _ (hg s (by simp)).1 hm hl,← Nat.shiftRight_add,Nat.add_comm s.bit k,
      ← Nat.decide_shiftRight_mod_two_eq_one]
    rcases Nat.mod_two_eq_zero_or_one (a >>> (k+s.bit)) with h|h <;> simp [h]
private theorem allBelow {n : Nat} {p : Nat → Bool}
    (h : Nat.rec (motive := fun _ => Bool) true (fun i b => b && p i) n = true)
    {i : Nat} (hi : i < n) : p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact ih hx hl
    · exact hy
theorem coordinates_exact : ∀ i:Fin 64,encode (2^i.val)=coordinates[i.val]! := by
  let m:Nat := 0x1000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
  let a:Nat := 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001
  let z:Nat := 0x1652eec31077e12c1ab883e3c2ccea5c424bb1c55f6334319595d3a34c1c34e085d9dbd76be55c820b667224949d11e63ea3b5b11931f6ca7e18d68c7479dac9673090d2e6a07795d8176d86f7f6807917e9aa6aa7c45a20fc0ff5e50aa1027b80b670d2aa463d3c3bb1bb582b58cf5040192d91ec2961f5826c4a757fcec7983c08867ab111aa76d2b09dd98948ae29f641dd3645efbdfd5c5e5b46c813bb2fbd6e55fb0a04b9125ea900fbe3957b3933340b940600c0a4f985566d33f8f8e1bc2b081f75d26d865a498330750ccc1ba0fb72b25f09089ab1593447a411588ab8f3ae623e1592a0cb26e341633eee1f71888d9ddc0a140f00000000000000020b297761883bf0960d5c41f1e166752ea125d8e2afb19a154acae9d1a60e1a7042ecedebb5f2ae4105b339124a4e88f31f51dad88c98fb65bf0c6b463a3ced69b398486973503bc7ec0bb6c37bfb40310bf4d53553e22d10fe07faf285508130405b386955231e9e1dd8ddac15ac67a8a00c96c8f614b0f74136253abfe763cc1e04433d5888d53be9584eecc4a45719fb20ee9b22f7def3ae2f2da36409dd9a5eb72afd85025c89af54807df1cabd91199a05ca03006052fcc2ab3699fc7c7d5e15840fbae936c3ad24c1983a866600507db9592f84844d58ac9a23d208ac455c79d7311f0ac950e59371a0b19f7702b8c446ceee050a0a0000000000000001
  have hb : ∀ s∈gates,s.bit < 64 :=
    fun s h => of_decide_eq_true (List.all_eq_true.mp
      (show gates.all (fun s => decide (s.bit < 64)) = true by decide +kernel) s h)
  let p := fun i:Nat =>
    let k:=Nat.mul 64 i
    Nat.beq (Nat.mod (Nat.shiftRight m k) 18446744073709551616) 1 &&
    Nat.ble (Nat.add (Nat.mul (Nat.mod m (Nat.shiftLeft 1 k)) 18446744073709551615) 1) (Nat.shiftLeft 1 k) &&
    Nat.beq (Nat.mod (Nat.shiftRight a k) 18446744073709551616) (Nat.shiftLeft 1 i) &&
    Nat.beq (Nat.mod (Nat.shiftRight z k) 18446744073709551616) coordinates.toList[i]!
  have chk : Nat.rec (motive := fun _ => Bool) true (fun i b => b && p i) 64 = true := by decide +kernel
  have h : ∀ i : Fin 64, let k := 64*i.val
    (m >>> k)%2^64 = 1 ∧ (m%2^k)*(2^64-1)<2^k ∧ (a >>> k)%2^64 = 2^i.val ∧
    (z >>> k)%2^64 = coordinates[i.val]! := by
    intro i
    have hh := allBelow (p:=p) chk i.isLt
    change (((Nat.beq _ 1 && Nat.ble ((m%(1 <<< (64*i.val)))*18446744073709551615+1) (1 <<< (64*i.val))) && Nat.beq _ (1 <<< i.val)) &&
      Nat.beq _ coordinates.toList[i.val]!) = true at hh
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Array.getElem!_toList,Nat.shiftLeft_eq,
      Nat.one_mul] at hh
    exact ⟨hh.1.1.1,hh.1.1.2,hh.1.2,hh.2⟩
  have e : List.rec (motive:=fun _ => Nat→Nat) (fun z => z)
      (fun s _ f z => f (Nat.xor z (Nat.mul (Nat.land (Nat.shiftRight z s.bit) m) s.targets))) gates a = z := by decide +kernel
  intro i
  obtain ⟨hm,hl,ha,hz⟩ := h i
  rw [encode,← ha,packed_change gates gates_good hb m _ hm hl,e,hz]
end Lvm6.Subfield32
end
