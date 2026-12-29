import PackedProbes
/- Adapted from EXECProgram.lean in the prior extractor development.
   The data below are certified only for the 64 individual basis bits
   used to generate the table. The equality is of XIR programs. -/
namespace Lvm6.Hybrid.Lut
open RecursionFast Lvm.X Quad.Tasks.Inner.Physical
open Quad.Tasks.OuterSetup.Geometry.EC Binary
open Decoder.Walk.Dense (eval32 wordGen)
set_option maxRecDepth 6000
set_option maxHeartbeats 650000
private def powers:Nat:=0x0b297761883bf0960d5c41f1e166752ea125d8e2afb19a154acae9d1a60e1a7042ecedebb5f2ae4105b339124a4e88f31f51dad88c98fb65bf0c6b463a3ced69b398486973503bc7ec0bb6c37bfb40310bf4d53553e22d10fe07faf285508130405b386955231e9e1dd8ddac15ac67a8a00c96c8f614b0f74136253abfe763cc1e04433d5888d53be9584eecc4a45719fb20ee9b22f7def3ae2f2da36409dd9a5eb72afd85025c89af54807df1cabd91199a05ca03006052fcc2ab3699fc7c7d5e15840fbae936c3ad24c1983a866600507db9592f84844d58ac9a23d208ac455c79d7311f0ac950e59371a0b19f7702b8c446ceee050a0a0000000000000001
private def entries:Nat:=0x249bdf9582e01b6592af9beef67bc6587b3de32c87c7d66b903c7d6958364281ffc4b71cde2d86cfbcc9553bcb79e411b6636454df428c586fa1462ccada4a14656d250aa3add14451d6e8a21a958a800d4ac540f255d3f0792ae9f8b9dcc00a5cee600556444e55f8fdb176aad7634786b427ff517e5011fb60be5462590c82312c86410e827117d49eaed7533817b5fa439d8653c46257fa3da77742ab215a215590ad13a29f7609d14fbbc69d2f9fb0910193435388f221a9c479d2dab7f5bab2cda654392795f9c30596bab018e45d580c72e6ec41e1a0a9b6ac897647f244bb23f96de0dc19e52ff850a075fb3c503afd9edad9f74e6d6cfba7ffbe0f3bac0091c169ed7d27e72928cf18fa098fdfa2929b3b2c6c5c1d96362e281dad3e140ed69fa0fb410e507da087d89ab36c6c4d59b627c3c197c03e769781e7be0e40f3df079e46f86a4f237c35f698679ba893a59142ad96102156cb08279bfe13c0126955ab738cc98666503839499a1bcf7b5b5160408ca1e3ffd00cd700d50e6b806a8707694a8403b4a54246ddc7f7f0b175a789775f3a44bbaf9da1b34c238306304dde69db926f34edc9675d348c33ae9a4646553b70232a9db8d17cfdee68be7ef7770489403b8244a0e0c8bd9670645ecb1dcf6ffbdd3821a1953b55de4a9daaefdc0ceaf5bdd9e3260000000200000001000000000000000000000001
private def powerAt (i:Nat):Nat:=(powers >>> (64*i)) % 2^64
private def coord (i n:Nat):Nat:=(entries >>> (64*n+32*i)) % 2^32
def direct (i:Fin 4) (a:Word):Word:=toWord (coord i.val (Nat.log2 a.toNat))
private def applyBasis (a:Nat):Nat→Nat
  | 0 => 0
  | n+1 => applyBasis a n ^^^ (if a.testBit n then powerAt n else 0)
private theorem digit_select (a n v:Nat) :
    (if a.testBit n then v else 0) = Nat.mul (Nat.mod (Nat.shiftRight a n) 2) v := by
  change (if a.testBit n then v else 0) = (a >>> n)%2*v
  rw [← Nat.decide_shiftRight_mod_two_eq_one]
  rcases Nat.mod_two_eq_zero_or_one (a >>> n) with h|h <;> simp [h]
private theorem basis_fold (a n:Nat) :
    applyBasis a n = Nat.rec (motive:=fun _ => Nat) 0
      (fun i x => Nat.xor x (Nat.mul (Nat.mod (Nat.shiftRight a i) 2) (powerAt i))) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [applyBasis,ih,digit_select]; rfl
private theorem basis_mul_fold (n a b:Nat) :
    product n a b = Nat.rec (motive:=fun _ => Nat → Nat → Nat)
      (fun _ _ => 0)
      (fun _ f x y => Nat.xor (Nat.mul (Nat.mod (Nat.shiftRight y 0) 2) x)
        (f (step x) (Nat.shiftRight y 1))) n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [product,ih,digit_select]; rfl
private theorem power_step : ∀ i:Fin 31,
    powerAt (i.val+1)=product 64 0xb8c446ceee050a0a (powerAt i.val):=by
  simp only [basis_mul_fold]
  decide +kernel
private theorem unit_check : ∀ i:Fin 64,
    applyBasis (coord 0 i.val) 32 ^^^ step (applyBasis (coord 1 i.val) 32)=2^i.val:=by
  simp only [basis_fold]
  decide +kernel
private theorem power_spec {i:Nat} (hi:i < 32) :
    word x (powerAt i)=generator^i:=by
  induction i with
  | zero =>
    rw [pow_zero,show powerAt 0=1 by decide +kernel,word_one]
  | succ i ih =>
    have he:powerAt (i+1)=product 64 0xb8c446ceee050a0a (powerAt i):=power_step ⟨i,by omega⟩
    rw [he,word_mul modulus_zero _ _ _ (show powerAt i < 2^64 from Nat.mod_lt _ (by decide)),
      ←generator_word,ih (by omega),pow_succ']
private theorem basis_spec {n:Nat} (hn:n≤32) (a:Nat) :
    word x (applyBasis a n) =
      ∑ i:Fin n,if a.testBit i.val then generator ^ i.val else 0:=by
  induction n with
  | zero => simp [applyBasis,word_zero]
  | succ n ih =>
    rw [applyBasis,word_xor,ih (by omega),Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    split <;> simp only [power_spec (show n < 32 by omega),word_zero]
theorem coord_decode (n:Nat) (hn:n < 64) :
    (direct 0 (toWord (2^n))).toNat < 2^32 ∧
    (direct 1 (toWord (2^n))).toNat < 2^32 ∧
    eval32 (direct 0 (toWord (2^n))) + x * eval32 (direct 1 (toWord (2^n))) =
      Machine.scalar (toWord (2^n)):=by
  have hc (i:Nat):coord i n < 2^32:=Nat.mod_lt _ (by decide)
  have ht (i:Fin 4):(direct i (toWord (2^n))).toNat=coord i.val n:=by
    rw [direct,toNat_toWord (Nat.pow_lt_pow_right (by decide) hn),Nat.log2_two_pow,
      toNat_toWord ((hc i.val).trans (by decide))]
  refine ⟨(ht 0).trans_lt (hc _),(ht 1).trans_lt (hc _),?_⟩
  have hu:applyBasis (coord 0 n) 32 ^^^ step (applyBasis (coord 1 n) 32)=2^n:=unit_check ⟨n,hn⟩
  rw [eval32,eval32,ht,ht,Machine.scalar_eq,toNat_toWord (Nat.pow_lt_pow_right (by decide) hn),
    ←hu,word_xor,word_step_mul modulus_zero,basis_spec le_rfl,basis_spec le_rfl,
    ←wordGen 32 _ (hc 0),←wordGen 32 _ (hc 1)]
  rfl
private theorem encode_nat (a:Word) (ha:a.toNat < 2^32) :
    encode32 (Quad.Tasks.Inner.Physical.lift ⟨a.toNat,ha⟩)=a:=by
  apply eval32_inj (encode32_lt _) ha
  rw [eval32_encode,lift_word]
  rfl
private theorem direct_pair (n:Nat) (hn:n < 64) :
    component 0 (toWord (2^n))=direct 0 (toWord (2^n)) ∧
    component 1 (toWord (2^n))=direct 1 (toWord (2^n)):=by
  let a:=toWord (2^n)
  let z:=Quad.Tasks.Inner.Physical.join (Machine.scalar a) 0
  obtain ⟨h0,h1,he⟩:=coord_decode n hn
  have hbase:joinBase (split z 0) (split z 1)=Machine.scalar a :=
    (join_injective (combine_split z)).1
  have hu:joinBase
      (Quad.Tasks.Inner.Physical.lift ⟨(direct 0 a).toNat,h0⟩)
      (Quad.Tasks.Inner.Physical.lift ⟨(direct 1 a).toNat,h1⟩)=Machine.scalar a:=by
    rw [joinBase,lift_word,lift_word]
    exact he
  obtain ⟨hc,hd⟩:=base_injective (hbase.trans hu.symm)
  exact ⟨(congrArg encode32 hc).trans (encode_nat _ h0),
         (congrArg encode32 hd).trans (encode_nat _ h1)⟩
theorem component_direct (i:Fin 4) (hi:i.val < 2) (n:Nat) (hn:n < 64) :
    component i (toWord (2^n))=direct i (toWord (2^n)):=by
  rcases (show i=0∨i=1 by omega) with rfl | rfl
  · exact (direct_pair n hn).1
  exact (direct_pair n hn).2
theorem table_direct (i:Fin 4) (hi:i.val < 2) (d a:Nat) :
    table (component i) d a=table (direct i) d a:=by
  suffices h : ∀ n≤64,partials (component i) d a n=partials (direct i) d a n from h 64 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partials,partials,ih (by omega),bit,bit,component_direct i hi n hn]
def limbExec (d a:Nat):List Prim :=
  table (direct 0) d a ++ table (direct 1) (d+1) a
def kernelExec (d a:Nat):XIR := .blk (limbExec d a ++ limbExec (d+2) (a+1))
theorem limb_exec (d a:Nat):limb d a=limbExec d a:=by
  unfold limb limbExec
  rw [table_direct 0 (by decide),table_direct 1 (by decide)]
theorem kernel_exec (d a:Nat):kernel d a=kernelExec d a:=by
  unfold kernel kernelExec
  rw [limb_exec,limb_exec]
end Lvm6.Hybrid.Lut
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Probes
open RecursionFast Lvm.X Lvm6.X
def stageExec (a b:Nat):XIR :=
  .seq (prod a 20) (.seq (Lut.kernelExec 40 32) (paint b 4))
def expandExec:XIR :=
  .seq (stageExec src 0) (.seq (stageExec (src+40) 4) (stageExec (src+80) 8))
def bodyExec:XIR := .seq expandExec inc
def irExec:XIR := .seq start (.loopK 199 102 18650 bodyExec)
theorem ir_exec:ir=irExec:=by
  simp only [ir,irExec,body,bodyExec,expand,expandExec,stage,stageExec,Lut.kernel_exec]
end Lvm6.Hybrid.Decoder.Walk.Dense.Probes
