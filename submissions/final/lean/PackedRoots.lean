import PackedBridge
import Subfield32Domain
namespace Quad.Tasks.V15.Restore
open RecursionFast Lvm
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
def short (u:UInt32):UInt64:=(Lvm6.Subfield32.encode u.toNat).toUInt64
theorem short_nat (u:UInt32):(short u).toNat=Lvm6.Subfield32.encode u.toNat:=by
  have bounded (x : Nat) (h : x < 2^64) : x.toUInt64.toNat = x :=
    Nat.mod_eq_of_lt h
  exact bounded _ (Lvm6.Subfield32.encode_bounded (lt_trans u.toNat_lt (by decide)))
structure Ratio where
  n:FK
  d:FK
def curveX:FK:=⟨0x1900b9493c6ad44c⟩
def curveY:FK:=⟨0xb7f337f2cee54221⟩
def beta:=curveY.sq + curveX * curveY + curveX.sq * curveX
def twice (a:Ratio):Ratio :=
  let n:=a.n.sq
  let d:=a.d.sq
  ⟨n.sq + beta * d.sq,n*d⟩
def adjacent (a b:Ratio):Ratio :=
  let t:=a.n * b.d
  let u:=a.d * b.n
  let d:=(t + u).sq
  ⟨curveX*d + t*u,d⟩
def roots:Array (FK × FK):=Id.run do
  let mut c:=beta
  let mut a := #[]
  for _ in [:16] do
    c:=FK.frob 31 c
    a:=a.push (c,FK.frob 31 c)
  return a
theorem short_xor (u v:UInt32):short (u ^^^ v)=short u ^^^ short v:=by
  apply UInt64.toNat_inj.mp
  simp only [short_nat,UInt64.toNat_xor,UInt32.toNat_xor,
    Lvm6.Subfield32.encode,Lvm6.Subfield32.change_xor]
theorem short_basis (i:Fin 32) :
    (short (2^i.val).toUInt32).toNat=Lvm6.Subfield32.coordinates[i.val]! := by
  rw [short_nat]
  change Lvm6.Subfield32.encode ((2^i.val) % 2^32)=_
  rw [Nat.mod_eq_of_lt]
  · exact Lvm6.Subfield32.coordinates_exact ⟨i.val,by omega⟩
  · exact Nat.pow_lt_pow_right (by decide) i.isLt
end Quad.Tasks.V15.Restore
section SourceSuffixCheckShort
namespace SuffixCheckBridge
open Lvm Quad.Tasks.Inner.Physical Quad.Tasks.OuterSetup.Geometry.EC Binary
open Quad.Tasks.V15.Restore
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
set_option autoImplicit false
theorem readBase_word (n:Nat) (h:n < 2^64) :
    readBase (word x n)=(⟨n.toUInt64⟩:FK):=by
  have h':=bits n 64 le_rfl
  rw [Nat.mod_eq_of_lt h] at h'
  rw [FK.eq_iff_toNat,h']
  exact (Nat.mod_eq_of_lt h).symm
theorem generator_powers (i:Fin 32) :
    ((⟨0xb8c446ceee050a0a⟩:FK)^i.val).val.toNat =
      Lvm6.Subfield32.coordinates[i.val]! := by
  have step : ∀ k:Fin 31, FK.mulN (Lvm6.Subfield32.coordinates[k.val]!) 0xb8c446ceee050a0a =
      Lvm6.Subfield32.coordinates[k.val+1]! := by decide +kernel
  obtain ⟨i,hi⟩ := i
  change ((⟨0xb8c446ceee050a0a⟩:FK)^i).val.toNat = Lvm6.Subfield32.coordinates[i]!
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, FK.mul_toNat, ih (Nat.lt_of_succ_lt hi)]
    exact step ⟨i,Nat.lt_of_succ_lt_succ hi⟩
theorem short_pow (i:Fin 32) :
    val (short (2^i.val).toUInt32).toFin=generator^i.val:=by
  apply readBase.injective
  rw [map_pow,generator_word,readBase_word _ (by decide),val_word,
    readBase_word _ (Fin.isLt _),FK.eq_iff_toNat]
  simp only [UInt64.toFin_val,short_basis]
  rw [← generator_powers i]
  exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)
theorem short_zero:val (short 0).toFin=0:=by
  have h:=val_xor (short 0) (short 0)
  rw [← short_xor,show (0:UInt32) ^^^ 0=0 by decide,CharTwo.add_self_eq_zero] at h
  exact h
theorem short_bits (n d:Nat) (hd:d≤32) :
    val (short (n % 2^d).toUInt32).toFin=word generator (n % 2^d):=by
  induction d with
  | zero => rw [pow_zero,Nat.mod_one,word_zero]; exact short_zero
  | succ d ih =>
    have hp:word generator (2^d)=generator^d:=by
      clear ih hd
      induction d with
      | zero => simp [word_one]
      | succ d h => rw [pow_succ',word_shift,h,pow_succ']
    rw [next_bits,word_xor,show ∀ a b:Nat,(a ^^^ b).toUInt32=a.toUInt32 ^^^ b.toUInt32 from UInt32.ofNat_xor,short_xor,val_xor,ih (by omega)]
    cases n.testBit d
    · simp only [Bool.false_eq_true,ite_false,word_zero]
      rw [show (0:Nat).toUInt32=0 by rfl,short_zero]
    · simp only [ite_true,hp]
      rw [short_pow ⟨d,by omega⟩]
theorem base_short (a:UInt32) :
    base ⟨short a⟩=embed (Quad.Tasks.Inner.Physical.lift a.toFin):=by
  have h:=short_bits a.toNat 32 le_rfl
  rw [Nat.mod_eq_of_lt a.toNat_lt] at h
  rw [base_word,lift_word]
  simpa only [UInt32.toFin_val,val_word,UInt64.toFin_val,Nat.toUInt32,UInt32.ofNat_toNat] using h
end
end SuffixCheckBridge
end SourceSuffixCheckShort
section SourceSuffixCheckCurve
namespace SuffixCheckBridge
open Lvm Quad.Tasks.Inner Quad.Tasks.Inner.Physical Quad.Tasks.OuterSetup.Geometry.EC
open Quad.Tasks.V15
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option autoImplicit false
theorem base_beta:base Restore.beta=Physical.beta:=by
  rw [base_word,show Restore.beta.val.toNat=Binary.beta by decide +kernel]
  rfl
theorem base_x_coordinate:base Restore.curveX=curve.x Physical.base:=by
  rw [base_word,baseX]
  rfl
theorem base_sq (x:FK):base x.sq=(base x)^2:=by
  rw [FK.sq_eq_mul,map_mul,pow_two]
def abscissa (i:Nat):=curve.x (i • Physical.base)
def represents (a:Restore.Ratio) (i:Nat):Prop :=
  base a.n=abscissa i * base a.d∧a.d≠0
theorem one_point:represents ⟨Restore.curveX,1⟩ 1:=by
  simp [represents,abscissa,base_x_coordinate]
theorem abscissa_ne {i:Nat} (h:0 < i) (h':2*i < 4294967296) :
    abscissa i≠0:=by
  intro hi
  have h0:=order.finite h (by omega)
  have h1:=curve.double_zero _ h0 hi
  apply order.finite (n:=2*i) (by omega) h'
  rw [mul_smul,two_smul,h1]
theorem doubled {a:Restore.Ratio} {i:Nat} (ha:represents a i)
    (h:0 < i) (h':2*i < 4294967296) :
    represents (Restore.twice a) (2*i):=by
  have hx:=abscissa_ne h h'
  have eq:abscissa i ^ 2 * abscissa (2*i)=abscissa i ^ 4 + Physical.beta:=by
    unfold abscissa
    rw [mul_smul,two_smul]
    exact tangent _ (order.finite h (by omega)) hx
  have hdn:=(map_ne_zero_iff base base.injective).mpr ha.2
  constructor
  · simp only [Restore.twice,base_sq,map_add,map_mul,base_beta,ha.1]
    linear_combination -(base a.d)^4 * eq
  · apply (map_ne_zero_iff base base.injective).mp
    simp only [Restore.twice,map_mul,base_sq,ha.1]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hx hdn)) (pow_ne_zero _ hdn)
end
end SuffixCheckBridge
end SourceSuffixCheckCurve
section SourceV15RestoreFactors
namespace Quad.Tasks.V15.Restore
open Lvm RecursionFast
open Inner.Physical (K)
open Inner.Physical.FFT (Regular fold shifts)
open SuffixCheckBridge (base base_sq base_beta)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
def twiddles (s:Nat→K):Nat→K→List K
  | 0,_ => []
  | d+1,z =>
    twiddles s d (Inner.Physical.FFT.fold (s d) z) ++ [z / (z + s d)]
theorem twiddles_length (s:Nat→K) (d:Nat) (z:K) :
    (twiddles s d z).length=d:=by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => simp only [twiddles,List.length_append,ih,List.length_singleton]
def chain:Nat→FK
  | 0 => beta
  | i+1 => FK.frob 31 (chain i)
def rootAt (i:Nat):=roots[i]?.getD (0,0)
private def rootFold (n:Nat) :=
  (List.range' 0 n).foldl (fun b _ =>
    (FK.frob 31 b.1,b.2.push (FK.frob 31 b.1,FK.frob 31 (FK.frob 31 b.1))))
    (beta,(#[]:Array (FK × FK)))
private theorem rootFold_prop (n:Nat) :
    (rootFold n).1=chain n∧(rootFold n).2.size=n ∧
    ∀ i,i < n→(rootFold n).2[i]? = some (chain (i+1),chain (i+2)):=by
  induction n with
  | zero => exact ⟨rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    have h:rootFold (n+1)=(FK.frob 31 (rootFold n).1,
        (rootFold n).2.push (FK.frob 31 (rootFold n).1,FK.frob 31 (FK.frob 31 (rootFold n).1))):=by
      rw [rootFold,List.range'_1_concat,List.foldl_append]
      rfl
    rw [h,ih.1]
    refine ⟨rfl,by simp [ih.2.1],?_⟩
    intro i hi
    rw [Array.getElem?_push,ih.2.1]
    by_cases he:i=n
    · subst i
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right he]
      exact ih.2.2 i (by omega)
theorem rootAt_spec (i:Nat) (hi:i < 16) :
    rootAt i=(chain (i+1),chain (i+2)):=by
  have he:roots=(rootFold 16).2:=by simp [roots,rootFold]
  rw [rootAt,he,(rootFold_prop 16).2.2 i (by omega)]
  rfl
theorem chain_image (i:Nat) (hi:i≤32) :
    base (chain i)=Inner.Physical.beta ^ (2^(32-i)):=by
  have hf:Inner.Physical.beta ^ (2^32)=Inner.Physical.beta :=
    OuterSetup.Geometry.EC.Binary.beta_fixed Inner.Physical.modulus_zero
  induction i with
  | zero => rw [chain,base_beta,Nat.sub_zero,hf]
  | succ i ih =>
    rw [chain,FK.frob_eq_pow,map_pow,ih (by omega),← pow_mul,← pow_add,
      show 32-i+31=32 + (32 - (i+1)) by omega,pow_add,pow_mul,hf]
def factorShift (d:Nat):=shifts Inner.Physical.beta 8 d
theorem rootAt_image (n j d:Nat) (hn:n≤16) (h:j+d+1=n) :
    base (rootAt j).1=((shifts Inner.Physical.beta n) d)^2∧base (rootAt j).2=(shifts Inner.Physical.beta n) d:=by
  rw [rootAt_spec j (by omega)]
  simp only [shifts,chain_image (j+1) (by omega),chain_image (j+2) (by omega),← pow_mul,
    ← pow_succ,show 32-(j+1)=(31-n+d)+1 by omega,show 32-(j+2)=31-n+d by omega]
  exact ⟨trivial,trivial⟩
def gain (x:Ratio) (j:Nat):FK:=x.n * (x.n + x.d*(rootAt j).2)⁻¹
def forward (x:Ratio) (j:Nat):Ratio :=
  ⟨x.n.sq + (rootAt j).1*x.d.sq,x.n*x.d⟩
def scan (x:Ratio) (j:Nat):Nat→List FK
  | 0 => []
  | d+1 => scan (forward x j) (j+1) d ++ [gain x j]
theorem scan_image (n:Nat) (hn:n≤16) (x:Ratio) (z:K) (j d:Nat) (h:j+d=n)
    (hr:Regular (shifts Inner.Physical.beta n) d z) (hx:base x.n=z * base x.d) (hd:x.d≠0) :
    (scan x j d).map base=twiddles (shifts Inner.Physical.beta n) d z:=by
  induction d generalizing j z x with
  | zero => rfl
  | succ d ih =>
    rw [Regular] at hr
    obtain ⟨gh,gs⟩:=rootAt_image n j d hn (by omega)
    have hd':base x.d≠0:=(map_ne_zero_iff base base.injective).mpr hd
    have hp:(forward x j).d≠0:=by
      apply (map_ne_zero_iff base base.injective).mp
      rw [forward,map_mul,hx]
      exact mul_ne_zero (mul_ne_zero hr.1 hd') hd'
    have hq:base (forward x j).n=fold ((shifts Inner.Physical.beta n) d) z * base (forward x j).d:=by
      simp only [forward,base_sq,map_mul,map_add,hx,gh,fold,OuterSetup.Geometry.EC.square_add]
      field_simp [hr.1]
    have hw:base (gain x j)=z / (z + (shifts Inner.Physical.beta n) d):=by
      rw [gain,map_mul,map_inv₀,map_add,map_mul,gs,hx,
        show z * base x.d + base x.d * (shifts Inner.Physical.beta n) d=(z + (shifts Inner.Physical.beta n) d)*base x.d by ring,
        ← div_eq_mul_inv,mul_div_mul_right _ _ hd']
    rw [scan,List.map_append,List.map_singleton,hw,ih _ _ _ (by omega) hr.2.2 hq hp,twiddles]
end
end Quad.Tasks.V15.Restore
end SourceV15RestoreFactors
section SourceSuffixCheckSite
namespace SuffixCheckBridge
open Lvm Quad.Tasks.Inner Quad.Tasks.Inner.Physical Quad.Tasks.OuterSetup.Geometry.EC
open Quad.Tasks.V15
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 750000
set_option autoImplicit false
theorem adjacent_identity {i:Nat} (hi:0 < i) (hi':2*i+1 < 4294967296) :
    abscissa (i+1) + abscissa i≠0 ∧
      (abscissa (i+1)+abscissa i)^2 * (abscissa (2*i+1)+curve.x Physical.base) =
        abscissa (i+1) * abscissa i:=by
  have ha:=order.finite (n:=i+1) (by omega) (by omega)
  have hb:=order.finite hi (by omega)
  have hx:abscissa (i+1)≠abscissa i:=by
    intro he
    rcases curve.equal _ _ ha hb he with h|h
    · have:=order.eq (i+1) i h
      omega
    · have:=order.finite (n:=i+1+i) (by omega) (by omega)
      apply this
      rw [add_nsmul,h,neg_add_cancel]
  have hn:abscissa (i+1) + abscissa i≠0 :=
    fun h => hx (add_right_cancel (h.trans (twice _).symm))
  refine ⟨hn,?_⟩
  have hh:=(chord_pair (curve.curve _ ha) (curve.curve _ hb) hn).1
  obtain ⟨h₁,h₂⟩:=curve.neg _ hb
  have hl:=curve.add _ _ ha (neg_ne_zero.mpr hb) (by rw [h₁]; exact hx)
  rw [h₁,h₂] at hl
  have hp:(i+1) • Physical.base + -(i • Physical.base)=Physical.base:=by
    rw [succ_nsmul,add_comm _ Physical.base,add_assoc,add_neg_cancel,add_zero]
  rw [hp] at hl
  unfold abscissa
  rw [show 2*i+1=i+1+i by omega,add_nsmul Physical.base (i+1) i,curve.add _ _ ha hb hx,hl]
  exact hh
theorem joined {a b:Restore.Ratio} {i:Nat} (ha:represents a i) (hb:represents b (i+1))
    (hi:0 < i) (hi':2*i+1 < 4294967296) :
    represents (Restore.adjacent a b) (2*i+1):=by
  obtain ⟨hne,he⟩:=adjacent_identity hi hi'
  have hda:=(map_ne_zero_iff base base.injective).mpr ha.2
  have hdb:=(map_ne_zero_iff base base.injective).mpr hb.2
  have hd:base (Restore.adjacent a b).d =
      (abscissa (i+1)+abscissa i)^2 * (base a.d * base b.d)^2:=by
    simp only [Restore.adjacent,base_sq,map_add,map_mul,ha.1,hb.1]
    ring
  constructor
  · rw [hd]
    simp only [Restore.adjacent,base_sq,map_add,map_mul,ha.1,hb.1,base_x_coordinate]
    have e:(abscissa (i+1)+abscissa i)^2 * abscissa (2*i+1) =
        abscissa (i+1)*abscissa i + (abscissa (i+1)+abscissa i)^2 * curve.x Physical.base:=by
      rw [← he,mul_add,add_assoc,twice,add_zero]
    linear_combination -(base a.d * base b.d)^2 * e
  · apply (map_ne_zero_iff base base.injective).mp
    rw [hd]
    exact mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ (mul_ne_zero hda hdb))
end
end SuffixCheckBridge
end SourceSuffixCheckSite
