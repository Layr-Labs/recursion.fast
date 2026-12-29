import PackedTransInner
section SourceFrontCheckMasks
namespace Quad.Recovery.Masks
open Finset
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 9000
variable {G I M:Type} [DecidableEq G] [Fintype I] {n:Nat}
theorem one (sel:I→Finset G) (w:I→Nat) (r:Nat)
    (balance : ∀ j,(∑ i,if j∈sel i then w i else 0)=r)
    (bad:Finset (G × Fin n)) (hb:bad.card * r < 2 * ∑ i,w i) :
    ∃ i,(bad.filter fun p => p.1∈sel i).card≤1:=by
  by_contra! h
  apply hb.not_ge
  calc
    _ = ∑ i,2 * w i:=mul_sum _ _ _
    _ ≤ ∑ i,(bad.filter fun p => p.1∈sel i).card * w i :=
      sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)
    _ = ∑ i,∑ p∈bad,if p.1∈sel i then w i else 0:=by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,sum_const,smul_eq_mul]
    _=_:=by rw [sum_comm]; simp only [balance,sum_const,smul_eq_mul]
def cols (sel:Finset G) (n:Nat):=sel ×ˢ (univ:Finset (Fin n))
def middle:Fin 5→Finset (Fin 7)
  | 0 => {0,1,2}
  | 1 => {4,5,6}
  | 2 => {3,5,6}
  | 3 => {3,4,6}
  | _ => {3,4,5}
def numbers:Fin 5→Nat:=fun i => if i=0 then 3 else 1
def last:Fin 3→Finset (Fin 3):=fun i => {i}
theorem middle_one (errs:Finset (Fin 7 × Fin 1728)) (h:errs.card≤4) :
    ∃ i,(errs.filter fun p => p.1∈middle i).card≤1:=by
  apply one middle numbers 3 (by decide +kernel)
  have : ∑ i,numbers i=7:=by decide +kernel
  omega
theorem last_one (errs:Finset (Fin 3 × Fin 348)) (h:errs.card≤5) :
    ∃ i,(errs.filter fun p => p.1∈last i).card≤1:=by
  apply one last (fun _ => 1) 1 (by decide +kernel)
  simp; omega
end Quad.Recovery.Masks
end SourceFrontCheckMasks
section SourceFrontCheckSyndrome
namespace Quad.Recovery.Masks
open Finset
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
variable {K I J X:Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype J]
    [AddCommGroup X] [Module K X]
structure Decoder (K I J X:Type) [Field K] [AddCommGroup X] [Module K X] where
  A:X →ₗ[K] (I→K)
  read:(I→K)→X
  test:(I→K) →ₗ[K] (J→K)
  valid : ∀ x,test (A x)=0
  exact : ∀ y,test y=0→A (read y)=y
variable (D:Decoder K I J X)
namespace Decoder
def ratio (r v:J→K) (j:J):Option K :=
  if v j≠0 ∧ ∀ k,r k * v j=r j * v k then some (r j / v j) else none
theorem ratio_sound {r v:J→K} {j:J} {e:K} (h:ratio r v j=some e) :
    r=e • v:=by
  obtain ⟨⟨hne,hv⟩,rfl⟩:=by simpa [ratio] using h
  funext k
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  exact (eq_div_iff hne).mpr (hv k)
theorem ratio_complete {r v:J→K} {j:J} {e:K} (hj:r j≠0) (hr:r=e • v) :
    ratio r v j=some e:=by
  have h : ∀ k,r k=e * v k:=fun k => congrFun hr k
  have hn:v j≠0:=fun h0 => hj (by rw [h,h0,mul_zero])
  have hp : ∀ k,r k * v j=r j * v k:=fun k => by rw [h,h j]; ring
  rw [ratio,ite_eq_left ⟨hn,hp⟩,h,mul_div_cancel_right₀ _ hn]
def column (i:I):J→K:=D.test (Pi.single i 1)
end Decoder
end Quad.Recovery.Masks
end SourceFrontCheckSyndrome
namespace Quad.Recovery.Masks
open Eliminate Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 6500
variable {K:Type} [Field K] [DecidableEq K] {g m z b k:Nat}
def point:(Fin g × Fin m) ↪ Site g where
  toFun p:=(p.1,p.2.val)
  inj':=fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Fin.ext (Prod.mk.inj h).2)
def errors (bad:Finset (Site g)):Finset (Fin g × Fin m) :=
  univ.filter fun p => point p∈bad
theorem errors_le (bad:Finset (Site g)) :
    (errors (m:=m) bad).card≤bad.card :=
  card_le_card_of_injOn point (fun _ hp => (mem_filter.mp hp).2) point.injective.injOn
end Quad.Recovery.Masks
section SourceFrontCheckMul
namespace Quad.Tasks.Inner.Physical.Machine
open RecursionFast Lvm.X Quad.Tasks.OuterSetup.Geometry.EC Binary
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
def scalar (a:Word):=val a.toFin
theorem scalar_eq (a:Word):scalar a=word x a.toNat:=rfl
theorem scalar_inj:Function.Injective scalar :=
  fun _ _ h => BitVec.eq_of_toNat_eq (congrArg Fin.val (val.injective h))
theorem scalar_zero:scalar 0=0:=word_zero x
theorem scalar_one:scalar 1=1:=word_one x
theorem scalar_xor (a b:Word):scalar (a ^^^ b)=scalar a + scalar b:=by
  rw [scalar_eq,scalar_eq,scalar_eq,BitVec.toNat_xor,word_xor]
private def part (n:Nat) (a b:Word):BitVec 128 :=
  Fin.foldl n (fun acc i => if a.getLsbD i then
    acc ^^^ (b.zeroExtend 128 <<< (i:Nat)) else acc) 0
private theorem part_succ (n:Nat) (a b:Word) :
    part (n+1) a b=if a.toNat.testBit n then
      part n a b ^^^ (b.zeroExtend 128 <<< n) else part n a b:=by
  rw [part,Fin.foldl_succ_last]
  rfl
private theorem shift (a n:Nat):word x (2^n*a)=x^n * word x a:=by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,word_shift,ih,pow_succ',mul_assoc]
private theorem nat_shift (b:Word) {n:Nat} (hn:n < 64) :
    (b.zeroExtend 128 <<< n).toNat=2^n*b.toNat:=by
  change (b.setWidth 128 <<< n).toNat=_
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.mod_eq_of_lt
    (b.isLt.trans_le (by decide:(2:Nat)^64≤2^128)),Nat.shiftLeft_eq,mul_comm]
  apply Nat.mod_eq_of_lt
  refine (Nat.mul_lt_mul_of_pos_left b.isLt (Nat.two_pow_pos n)).trans_le ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
private theorem part_eval {n:Nat} (hn:n≤64) (a b:Word) :
    word x (part n a b).toNat =
      (∑ i:Fin n,if a.toNat.testBit i.val then x^i.val else 0) * scalar b:=by
  induction n with
  | zero => simp [part,word_zero]
  | succ n ih =>
    rw [part_succ,Fin.sum_univ_castSucc,add_mul]
    simp only [Fin.val_castSucc,Fin.val_last]
    split
    · rw [BitVec.toNat_xor,nat_shift b hn,word_xor,shift,ih (by omega),scalar_eq]
    · rw [ih (by omega),zero_mul,add_zero]
theorem clmul_eval (a b:Word) :
    word x (clmul a b).toNat=scalar a * scalar b :=
  (part_eval (le_refl 64) a b).trans (by rw [← word_sum 64 a.toNat a.isLt,scalar_eq a])
theorem clmul_lt {a b:Word} {u v:Nat} (ha:a.toNat < 2^u) (hb:b.toNat < 2^v) :
    (clmul a b).toNat < 2^(u+v):=by
  suffices h : ∀ n≤64,(part n a b).toNat < 2^(u+v) from h 64 le_rfl
  intro n hn
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    rw [part_succ]
    split
    · rename_i h
      have hu:n < u:=by
        by_contra! hh
        rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) hh))] at h
        contradiction
      rw [BitVec.toNat_xor,nat_shift b hn]
      apply Nat.xor_lt_two_pow (ih (by omega))
      refine (Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos n)).trans_le ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact ih (by omega)
private theorem pieces (a:Nat):a=a % 2^64 ^^^ 2^64 * (a/2^64):=by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_mul,Nat.testBit_div_two_pow]
  by_cases hi:i < 64
  · simp [hi,show ¬ i≥64 by omega]
  · simp [hi,show i≥64 by omega,Nat.sub_add_cancel (show 64≤ i by omega)]
theorem reduction:x^64=scalar 0x1b:=by
  have h:=modulus_zero
  rw [show modulus=(2:Nat)^64*1 ^^^ 0x1b by decide,word_xor,shift,word_one,mul_one] at h
  apply add_right_cancel (b:=scalar 0x1b)
  rw [twice]
  exact h
abbrev lo:=XOp.clmul.eval
abbrev hi:=XOp.clmulh.eval
theorem halves (a b:Word) :
    scalar a * scalar b=scalar (lo a b) + scalar (hi a b) * scalar 0x1b:=by
  rw [← clmul_eval]
  have h:=(clmul a b).isLt
  have hh:(clmul a b).toNat / 2^64 < 2^64:=by omega
  conv_lhs => arg 2; rw [pieces (clmul a b).toNat]
  rw [word_xor,shift,reduction,mul_comm]
  simp only [lo,hi,XOp.eval,scalar_eq,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt hh]
def product (a b:Word):Word :=
  let t:=hi a b
  (lo a b ^^^ lo t 0x1b) ^^^ lo (hi t 0x1b) 0x1b
theorem scalar_product (a b:Word):scalar (product a b)=scalar a * scalar b:=by
  let t:=hi a b
  have h:=clmul_lt t.isLt (show (0x1b:Word).toNat < 2^5 by decide)
  have hu:(hi t 0x1b).toNat < 2^5:=by
    simp only [hi,XOp.eval,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    omega
  have hv:=clmul_lt hu (show (0x1b:Word).toNat < 2^5 by decide)
  have hl:hi (hi t 0x1b) 0x1b=0:=by
    apply BitVec.eq_of_toNat_eq
    change ((clmul (hi t 0x1b) 0x1b >>> 64).setWidth 64).toNat=0
    rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    omega
  rw [halves a b,halves t 0x1b,halves (hi t 0x1b) 0x1b,hl,scalar_zero,
    zero_mul,add_zero,product,scalar_xor,scalar_xor,add_assoc]
def mul (d a b:Nat):List Prim :=
  [.op .clmul 5 a b,.op .clmulh 6 a b,.op .clmul 7 6 cRed,.op .clmulh 8 6 cRed,
   .op .clmul 6 8 cRed,.op .xor 5 5 7,.op .xor d 5 6]
variable {M:Mem} {d a b:Nat}
theorem mul_wf (hd:4≤d):WF (.blk (mul d a b)):=by
  simp +decide [WF,mul,Prim.dst,hd]
theorem mul_cost (d a b t:Nat):Lvm.X.cost (.blk (mul d a b)) t=13:=rfl
theorem mul_size (d a b:Nat):sizeIR (.blk (mul d a b))=13:=rfl
theorem mul_keep {i:Nat} (hi:i < 5∨8 < i) (ne:d≠i) :
    rd (runPrims (mul d a b) M) i=rd M i:=by
  apply rd_runPrims_of_not_writes
  simp [mul,Prim.dst]
  omega
theorem mul_run (hM:Inv M) (hd:d < M.size) (ha:a≠5) (hb:b≠5) :
    rd (runPrims (mul d a b) M) d=product (rd M a) (rd M b):=by
  have hs:=hM.1
  unfold regs at hs
  have h5:5 < M.size:=by omega
  have h6:6 < M.size:=by omega
  have h7:7 < M.size:=by omega
  have h8:8 < M.size:=by omega
  have hr:rd M 2=0x1b:=hM.2 2 (by decide)
  simp [mul,runPrims,Prim.run,hd,h5,h6,h7,h8,Ne.symm ha,Ne.symm hb,cRed,hr]
  rfl
theorem mul_spec (hM:Inv M) (hd:d < M.size) (ha:a≠5) (hb:b≠5) :
    scalar (rd (runPrims (mul d a b) M) d)=scalar (rd M a) * scalar (rd M b):=by
  rw [mul_run hM hd ha hb,scalar_product]
end
end Quad.Tasks.Inner.Physical.Machine
end SourceFrontCheckMul
namespace Quad.Tasks.Inner.Physical.Machine
open RecursionFast Lvm.X Quad.Tasks.OuterSetup.Geometry.EC
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
def chain (a:Word):Nat→Word
  | 0 => 1
  | n+1 => product (product (chain a n) (chain a n)) a
def inverse (a:Word):=product (chain a 63) (chain a 63)
theorem scalar_chain (a:Word) (n:Nat):scalar (chain a n)=scalar a ^ (2^n-1):=by
  induction n with
  | zero => rw [chain,scalar_one]; simp
  | succ n ih =>
    have h:2^(n+1)-1=(2^n-1)+(2^n-1)+1:=by
      rw [pow_succ]
      have:=Nat.two_pow_pos n
      omega
    rw [chain,scalar_product,scalar_product,ih,h,pow_succ,pow_add]
theorem scalar_inverse (a:Word):scalar (inverse a)=(scalar a)⁻¹:=by
  rw [inverse,scalar_product,scalar_chain,← pow_add]
  by_cases h:scalar a=0
  · rw [h,zero_pow (by decide),inv_zero]
  apply mul_left_cancel₀ h
  rw [mul_inv_cancel₀ h]
  apply mul_left_cancel₀ h
  rw [← pow_succ',← pow_succ',mul_one,show 2^63-1+(2^63-1)+1+1=Fintype.card K by rw [card]; decide,
    fermat]
end
end Quad.Tasks.Inner.Physical.Machine
section SourceFrontCheckDot
namespace Quad.Tasks.Inner.Physical.Machine
open RecursionFast Lvm.X OuterSetup.Geometry.EC
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 7000
def acc (M:Mem):K:=scalar (rd M 5) + scalar (rd M 6) * scalar 0x1b
def mac (a b:Nat):List Prim :=
  [.op .clmul 7 a b,.op .xor 5 5 7,.op .clmulh 7 a b,.op .xor 6 6 7]
def reduce:List Prim :=
  [.op .clmul 7 6 cRed,.op .xor 5 5 7,.op .clmulh 8 6 cRed,
   .op .clmul 7 8 cRed,.op .xor 5 5 7]
variable {M:Mem} {a b i:Nat}
theorem mac_spec (hM:Inv M) (ha:9≤a) (hb:9≤b) :
    acc (runPrims (mac a b) M)=acc M + scalar (rd M a) * scalar (rd M b):=by
  have hs:256≤M.size:=hM.1
  have h5:5 < M.size:=by omega
  have h6:6 < M.size:=by omega
  have h7:7 < M.size:=by omega
  rw [halves]
  simp [mac,acc,runPrims,Prim.run,h5,h6,h7,show 5≠a by omega,show 7≠a by omega,
    show 5≠b by omega,show 7≠b by omega,XOp.eval,scalar_xor,lo,hi]
  ring
theorem reduce_aux (t:Word) :
    scalar (lo t 0x1b) + scalar (lo (hi t 0x1b) 0x1b)=scalar t * scalar 0x1b:=by
  have h:=clmul_lt t.isLt (show (0x1b:Word).toNat < 2^5 by decide)
  have hu:(hi t 0x1b).toNat < 2^5:=by
    simp only [hi,XOp.eval,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    omega
  have hv:=clmul_lt hu (show (0x1b:Word).toNat < 2^5 by decide)
  have hl:hi (hi t 0x1b) 0x1b=0:=by
    apply BitVec.eq_of_toNat_eq
    change ((clmul (hi t 0x1b) 0x1b >>> 64).setWidth 64).toNat=0
    rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    omega
  rw [halves t 0x1b,halves (hi t 0x1b) 0x1b,hl,scalar_zero,zero_mul,add_zero]
theorem reduce_spec (hM:Inv M) :
    scalar (rd (runPrims reduce M) 5)=acc M:=by
  have hs:256≤M.size:=hM.1
  have h5:5 < M.size:=by omega
  have h7:7 < M.size:=by omega
  have h8:8 < M.size:=by omega
  have hr:rd M 2=0x1b:=hM.2 2 (by decide)
  simp [reduce,runPrims,Prim.run,h5,h7,h8,cRed,hr,XOp.eval,scalar_xor]
  exact (add_assoc _ _ _).trans (congrArg (scalar (rd M 5) + ·) (reduce_aux _))
end
end Quad.Tasks.Inner.Physical.Machine
end SourceFrontCheckDot
section SourceFrontCheckDotRun
namespace Quad.Tasks.Inner.Physical.Machine
open RecursionFast Lvm.X OuterSetup.Geometry.EC
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 6000
def terms (a b:Nat→Nat):Nat→List Prim
  | 0 => []
  | j+1 => terms a b j ++ mac (a j) (b j)
def dotX (a b:Nat→Nat) (n:Nat):=XIR.blk (.const 6 0 :: (terms a b n ++ reduce))
variable {M:Mem} {a b:Nat→Nat} {i n:Nat}
theorem terms_length (a b:Nat→Nat) (n:Nat) :
    (terms a b n).length=4*n:=by
  induction n with
  | zero => rfl
  | succ n ih => rw [terms,List.length_append,ih,Nat.mul_succ]; rfl
theorem terms_write (p:Prim) (hp:p∈terms a b n) :
    5≤p.dst∧p.dst≤7:=by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_append.mp hp with h|h
    · exact ih h
    simp only [mac,List.mem_cons,List.not_mem_nil] at h
    rcases h with rfl|rfl|rfl|rfl|h <;> first | contradiction | simp [Prim.dst]
theorem terms_keep (M:Mem) (a b:Nat→Nat) (n i:Nat) (h:9≤ i) :
    rd (runPrims (terms a b n) M) i=rd M i:=by
  apply rd_runPrims_of_not_writes
  intro u hu
  have:=terms_write u hu
  omega
theorem terms_spec (hM:Inv M) (ha : ∀ i < n,9≤a i) (hb : ∀ i < n,9≤b i) :
    acc (runPrims (terms a b n) M) =
      acc M + ∑ j∈Finset.range n,scalar (rd M (a j)) * scalar (rd M (b j)):=by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have h:=inv_runPrims (ps:=terms a b n)
      (fun u hu => le_trans (by decide:4≤5) (terms_write u hu).1) hM
    have h₁:=ha n (Nat.lt_succ_self n)
    have h₂:=hb n (Nat.lt_succ_self n)
    rw [terms,runPrims_append,mac_spec h h₁ h₂,terms_keep _ _ _ _ _ h₁,terms_keep _ _ _ _ _ h₂,
      ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)),Finset.sum_range_succ,add_assoc]
theorem dotX_spec (I:Array Word) {s:St} (hM:Inv s.M)
    (ha : ∀ i < n,9≤a i) (hb : ∀ i < n,9≤b i) :
    scalar (rd (semXIR I (dotX a b n) s).M 5) =
      scalar (rd s.M 5) + ∑ j∈Finset.range n,scalar (rd s.M (a j)) * scalar (rd s.M (b j)):=by
  let M:=s.M.setIfInBounds 6 0
  have h₀:Inv M:=inv_runPrims (ps:=[.const 6 0]) (by simp +decide) hM
  have h₁:=inv_runPrims (ps:=terms a b n)
    (fun u hu => le_trans (by decide:4≤5) (terms_write u hu).1) h₀
  have hi:acc M=scalar (rd s.M 5):=by
    have hs:256≤s.M.size:=hM.1
    rw [acc,show rd M 6=0 from rd_set_self (by omega),scalar_zero,zero_mul,add_zero]
    rw [show rd M 5=_ from rd_set_ne (by decide:(6:Nat)≠5)]
  change scalar (rd (runPrims (terms a b n ++ reduce) M) 5)=_
  rw [runPrims_append,reduce_spec h₁,terms_spec h₀ ha hb,hi]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have:=ha j (Finset.mem_range.mp hj)
  have:=hb j (Finset.mem_range.mp hj)
  simp [M,show 6≠a j by omega,show 6≠b j by omega]
end
end Quad.Tasks.Inner.Physical.Machine
end SourceFrontCheckDotRun
section SourceFrontCheckTile
namespace Lvm6.Hybrid.Decoder.Walk.Accum
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder.Walk.Dense Quad.Tasks.Inner.Physical.Machine
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
def cellIn (dst:Nat):=XIR.seq (.load dst 27) (.blk [.op .add 27 27 cOne])
theorem cellIn_kernel {dst:Nat} (h:4≤dst) (h':dst < 199∨229 < dst) :
    Kernel (cellIn dst) 3 3:=by
  constructor
  · exact ⟨by simp [cellIn,WF,h,Prim.dst],fun _ _ _ => by simp [cellIn,BoundsOk],
      fun _ => rfl,fun _ => rfl,rfl⟩
  intro i hi hj; simp [cellIn,Writes,Prim.dst]; omega
def rowIn (src stride dst count:Nat) :=
  XIR.seq (.blk [.op .or 27 src src])
    (.seq (serial (fun i => cellIn (dst+i)) count)
      (.blk [.op .add src src stride]))
theorem rowIn_kernel {src stride dst count:Nat} (hs:4≤src) (h:src < 199)
    (hu:4≤dst) (hv:dst + count≤199∨229 < dst) :
    Kernel (rowIn src stride dst count) (1+((1+count*4)+1+1)+1)
      (1+((1+count*4)+1+1)+1):=by
  unfold rowIn
  refine (primitive _ ?_).seq ((serial_kernel (a:=3) (b:=3) ?_).seq (primitive _ ?_))
  · simp [Prim.dst]
  · intro j hj
    exact cellIn_kernel (by omega) (by omega)
  · simp [Prim.dst,hs,h]
def xreg (i:Nat):=64+i
def yreg (j i:Nat):=512+16*i+j
theorem dot_kernel (j:Nat):Kernel (dotX xreg (yreg j) 32) 267 267:=by
  let ps:=Prim.const 6 0 :: (terms xreg (yreg j) 32 ++ reduce)
  have hl:blkSteps ps.length=267:=by
    simp only [ps,List.length_cons,List.length_append,terms_length]; rfl
  rw [← hl]
  apply primitive
  intro u hu
  simp only [List.mem_cons,List.mem_append] at hu
  rcases hu with rfl|ht|hr
  · simp [Prim.dst]
  · have:=terms_write _ ht; omega
  · simp only [reduce,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp [Prim.dst]
def cellOut (j:Nat):XIR := .seq (.load 5 27) (.seq (dotX xreg (yreg j) 32)
  (.seq (.store 27 5) (.blk [.op .add 27 27 cOne])))
theorem cellOut_kernel (j:Nat):Kernel (cellOut j) 276 277:=by
  have hl:Kernel (.load 5 27) 1 1 :=
    ⟨⟨by simp [WF],fun _ _ _ => trivial,fun _ => rfl,fun _ => rfl,rfl⟩,
      fun i hi _ h => by change i=5 at h; omega⟩
  have hs:Kernel (.seq (.store 27 5) (.blk [.op .add 27 27 cOne])) 6 7:=by
    constructor
    · exact ⟨by simp +decide [WF],fun _ _ _ => by simp [BoundsOk],fun _ => rfl,fun _ => rfl,rfl⟩
    intro i hi _; simp [Writes,cTmp,Prim.dst];omega
  exact hl.seq ((dot_kernel j).seq hs)
def rowOut:XIR := .seq (rowIn 20 23 64 32) (.seq (.blk [.op .or 27 22 22])
    (.seq (serial cellOut 16) (.blk [.op .add 22 22 25])))
theorem rowOut_kernel:Kernel rowOut 4571 4587:=by
  have ha:Kernel (rowIn 20 23 64 32) 133 133 :=
    rowIn_kernel (by decide) (by decide) (by decide) (by decide)
  exact ha.seq ((primitive _ (by simp [Prim.dst])).seq
    ((serial_kernel (fun j _ => cellOut_kernel j)).seq (primitive _ (by simp [Prim.dst]))))
def right:=serial (fun i => rowIn 21 24 (yreg 0 i) 16) 32
theorem right_fixed:Fixed right 2241 0 2241 :=
  (serial_kernel (a:=69) (b:=69) (n:=32) (f:=fun i => rowIn 21 24 (yreg 0 i) 16) (fun i _ =>
    rowIn_kernel (by decide) (by decide) (by unfold yreg;omega) (by unfold yreg;omega))).toFixed
def panel:XIR := .seq right (.loopK 199 26 16 rowOut)
theorem panel_fixed:Fixed panel 75434 0 6840:=by
  have hl:Fixed (.loopK 199 26 16 rowOut) 73192 0 4598:=by
    refine ⟨⟨by decide,by decide,rowOut_kernel.clear _ (by decide) (by decide),rowOut_kernel.wf⟩,
      fun I t _ _ _ => rowOut_kernel.loops I t _,?_,?_,?_⟩
    · intro t; rw [cost,rowOut_kernel.cost_eq]; rfl
    · intro t; rw [outs,rowOut_kernel.outs_eq,Nat.mul_zero]
    · rw [sizeIR,rowOut_kernel.size_eq]
  exact right_fixed.seq hl
end Lvm6.Hybrid.Decoder.Walk.Accum
end SourceFrontCheckTile
section SourceFrontCheckDSL
namespace Lvm6.Hybrid.Decoder.Walk.Accum
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
inductive Op where
  | worker
  | load (d a:Nat)
  | store (a b:Nat)
  | block (ps:List Prim)
  | seq (p q:Op)
  | branch (i:Nat) (p q:Op)
  | repeatK (c n k:Nat) (p:Op)
namespace Op
def ir:Op→XIR
  | .worker => panel
  | .load d a => .load d a
  | .store a b => .store a b
  | .block ps => .blk ps
  | .seq p q => .seq p.ir q.ir
  | .branch i p q => .ite i p.ir q.ir
  | .repeatK c n k p => .loopK c n (toWord k) p.ir
def fuel:Op→Nat
  | .worker => 75434
  | .load .. => 1
  | .store .. => 4
  | .block ps => blkSteps ps.length
  | .seq p q => p.fuel + q.fuel + 1
  | .branch _ p q => max p.fuel q.fuel + 1
  | .repeatK _ _ k p => 8 + k*(p.fuel+3)
def size:Op→Nat
  | .worker => 6840
  | .load .. => 1
  | .store .. => 5
  | .block ps => blkSteps ps.length
  | .seq p q => p.size + q.size + 1
  | .branch _ p q => p.size + q.size + 1
  | .repeatK _ _ _ p => p.size+11
def available (d:Nat):Bool:=decide (4≤d∧(d < 200∨229 < d))
def check:Op→Nat→Bool
  | .worker,_ => true
  | .load d _,_ => available d
  | .store a _,_ => decide (a≠cTmp)
  | .block ps,_ => ps.all (fun p => available p.dst)
  | .seq p q,i | .branch _ p q,i => p.check i && q.check i
  | .repeatK c n k p,i =>
    decide (i≤c∧c≤229∧n≠c∧n≠cTmp∧k < 2^64) && p.check (c+1)
theorem worker_clear (i:Nat) (hi:200≤ i) (hj:i≤229) : ¬ Writes panel i:=by
  have h:Lvm6.Hybrid.Decoder.Walk.Dense.Kernel right 2241 2241 :=
    Lvm6.Hybrid.Decoder.Walk.Dense.serial_kernel (a:=69) (b:=69) (n:=32)
      (f:=fun i => rowIn 21 24 (yreg 0 i) 16) (fun i _ =>
        rowIn_kernel (by decide) (by decide) (by unfold yreg;omega) (by unfold yreg;omega))
  have hb:=h.clear i (by omega) hj
  have hr:=rowOut_kernel.clear i (by omega) hj
  simp only [panel,Writes,cTmp]
  simp only [hb,hr,show i≠199 by omega,show i≠4 by omega,false_or,not_false_eq_true]
structure Verified (p:Op) (base:Nat) extends Fixed p.ir p.fuel 0 p.size where
  clear : ∀ i,200≤ i→i < base → ¬ Writes p.ir i
theorem verify {p:Op} {base:Nat} (ha:200≤base) (hb:base≤230)
    (hc:p.check base):Verified p base:=by
  induction p generalizing base with
  | worker =>
    exact ⟨panel_fixed,fun i hi hj => worker_clear i hi (by omega)⟩
  | load d a =>
    simp only [check,available,decide_eq_true_eq] at hc
    exact ⟨⟨hc.1,fun _ _ _ => trivial,fun _ => rfl,fun _ => rfl,rfl⟩,
      fun i hi hj he => by change i=d at he; omega⟩
  | store a b =>
    simp only [check,decide_eq_true_eq] at hc
    exact ⟨⟨hc,fun _ _ _ => trivial,fun _ => rfl,fun _ => rfl,rfl⟩,
      fun i hi hj he => by change i=4 at he; omega⟩
  | block ps =>
    simp only [check,List.all_eq_true,available,decide_eq_true_eq] at hc
    exact ⟨⟨fun u hu => (hc u hu).1,fun _ _ _ => trivial,fun _ => rfl,fun _ => rfl,rfl⟩,
      fun i hi hj ⟨u,hu,he⟩ => by have:=hc u hu; omega⟩
  | seq p q hp hq =>
    simp only [check,Bool.and_eq_true] at hc
    have fp:=hp ha hb hc.1
    have fq:=hq ha hb hc.2
    exact ⟨fp.toFixed.seq fq.toFixed,fun i hi hj =>
      not_or.mpr ⟨fp.clear i hi hj,fq.clear i hi hj⟩⟩
  | branch c p q hp hq =>
    simp only [check,Bool.and_eq_true] at hc
    have fp:=hp ha hb hc.1
    have fq:=hq ha hb hc.2
    refine ⟨⟨⟨fp.wf,fq.wf⟩,?_,?_,?_,?_⟩,fun i hi hj =>
      not_or.mpr ⟨fp.clear i hi hj,fq.clear i hi hj⟩⟩
    · intro I t s; rw [ir,BoundsOk];split
      · exact fq.loops I t s
      · exact fp.loops I t s
    · intro t;rw [ir,cost,fp.cost_eq,fq.cost_eq,fuel]
    · intro t;rw [ir,outs,fp.outs_eq,fq.outs_eq];rfl
    · rw [ir,sizeIR,fp.size_eq,fq.size_eq,size]
  | repeatK c n k p hp =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hc,hmax,hne,hnt,hk⟩,h⟩:=hc
    have f:=hp (by omega) (by omega) h
    refine ⟨⟨⟨⟨by omega,hne,hnt⟩,by unfold regs;omega,f.clear _ (by omega) (by omega),f.wf⟩,
      fun I t _ _ _ => f.loops I t _,?_,?_,?_⟩,?_⟩
    · intro t;rw [ir,cost,toNat_toWord hk,f.cost_eq,fuel]
    · intro t;rw [ir,outs,f.outs_eq,Nat.mul_zero]
    · rw [ir,sizeIR,f.size_eq,size]
    · intro i hi hj
      simp only [ir,Writes,cTmp]
      exact not_or.mpr ⟨by omega,not_or.mpr ⟨by omega,f.clear _ hi (by omega)⟩⟩
theorem valid {p:Op} (h:p.check 200):Fixed p.ir p.fuel 0 p.size :=
  (verify le_rfl (by decide) h).toFixed
end Op
end Lvm6.Hybrid.Decoder.Walk.Accum
end SourceFrontCheckDSL
section SourceFrontCheckLast
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Last
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
def z0:Op := .block [.const 1100 18446744073709551615,.const 1101 1,.const 1102 0,.const 1103 288,.const 1104 32,.const 1105 16,.const 1106 256,.const 1107 352,.const 1108 8724152320,.const 1109 8724226048,.const 1110 8657043456,.const 1111 8590458880,.const 1112 8623489024,.const 1113 8606711808,.const 1114 0,.const 1115 0]
def z1:Op := .block [.const 1116 0]
def z2:Op := .block [.op .or 1117 1108 1108]
def z3:Op := .block [.const 1118 8657043456]
def z4:Op := .block [.const 1119 1,.op .eq 1120 1115 1119]
def z5:Op := .block [.const 1118 8657143680]
def z6:Op := .branch 1120 z5 z1
def z7:Op := .seq z4 z6
def z8:Op := .seq z3 z7
def z9:Op := .block [.const 1119 2,.op .eq 1120 1115 1119]
def z10:Op := .block [.const 1118 8657243904]
def z11:Op := .branch 1120 z10 z1
def z12:Op := .seq z9 z11
def z13:Op := .load 1121 1118
def z14:Op := .store 1117 1121
def z15:Op := .block [.op .add 1117 1117 1101,.op .add 1118 1118 1101]
def z16:Op := .seq z14 z15
def z17:Op := .seq z13 z16
def z18:Op := .repeatK 201 1100 100224 z17
def z19:Op := .seq z12 z18
def z20:Op := .seq z8 z19
def z21:Op := .store 1117 1102
def z22:Op := .block [.op .add 1117 1117 1101]
def z23:Op := .seq z21 z22
def z24:Op := .repeatK 201 1100 1152 z23
def z25:Op := .seq z20 z24
def z26:Op := .seq z2 z25
def z27:Op := .block [.op .or 1122 1108 1108,.const 1123 0,.const 1124 2,.const 1125 22,.const 1126 18]
def z28:Op := .block [.op .or 1127 1122 1122,.op .or 1128 1123 1123,.op .add 1129 1128 1104]
def z29:Op := .block [.op .or 1130 1122 1122,.op .or 1131 1122 1122,.op .sub 1132 1107 1123]
def z30:Op := .block [.op .add 1133 1131 1123]
def z31:Op := .load 1134 1133
def z32:Op := .seq z30 z31
def z33:Op := .block [.op .or 1130 1131 1131]
def z34:Op := .block [.const 1116 0]
def z35:Op := .branch 1134 z33 z34
def z36:Op := .block [.op .add 1131 1131 1103]
def z37:Op := .seq z35 z36
def z38:Op := .seq z32 z37
def z39:Op := .repeatK 203 1132 352 z38
def z40:Op := .seq z29 z39
def z41:Op := .block [.op .or 1131 1122 1122,.op .or 1135 1130 1130]
def z42:Op := .load 1134 1131
def z43:Op := .load 1136 1135
def z44:Op := .seq z42 z43
def z45:Op := .store 1131 1136
def z46:Op := .store 1135 1134
def z47:Op := .block [.op .add 1131 1131 1101,.op .add 1135 1135 1101]
def z48:Op := .seq z46 z47
def z49:Op := .seq z45 z48
def z50:Op := .seq z44 z49
def z51:Op := .repeatK 203 1100 288 z50
def z52:Op := .seq z41 z51
def z53:Op := .block [.op .add 1131 1122 1128,.op .add 1137 1127 1129,.op .sub 1132 1123 1128,.op .sub 1138 1103 1129]
def z54:Op := .load 1139 1131
def z55:Op := .block [.op .add 1131 1131 1101,.op .or 1135 1137 1137,.op .add 1140 1122 1129]
def z56:Op := .seq z54 z55
def z57:Op := .load 1141 1135
def z58:Op := .load 1142 1140
def z59:Op := .seq z57 z58
def z60:Op := .block [.op .clmul 5 1141 1139,.op .clmulh 6 1141 1139,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1141 5 6,.op .xor 1142 1142 1141]
def z61:Op := .store 1140 1142
def z62:Op := .block [.op .add 1135 1135 1101,.op .add 1140 1140 1101]
def z63:Op := .seq z61 z62
def z64:Op := .seq z60 z63
def z65:Op := .seq z59 z64
def z66:Op := .repeatK 204 1138 256 z65
def z67:Op := .block [.op .add 1137 1137 1103]
def z68:Op := .seq z66 z67
def z69:Op := .seq z56 z68
def z70:Op := .repeatK 203 1132 31 z69
def z71:Op := .seq z53 z70
def z72:Op := .seq z52 z71
def z73:Op := .seq z40 z72
def z74:Op := .block [.op .add 1131 1122 1123]
def z75:Op := .load 1134 1131
def z76:Op := .block [.const 1143 1]
def z77:Op := .block [.op .clmul 5 1143 1143,.op .clmulh 6 1143 1143,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1143 5 6,.op .clmul 5 1143 1134,.op .clmulh 6 1143 1134,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1143 5 6]
def z78:Op := .repeatK 203 1100 63 z77
def z79:Op := .block [.op .clmul 5 1143 1143,.op .clmulh 6 1143 1143,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1144 5 6]
def z80:Op := .seq z78 z79
def z81:Op := .seq z76 z80
def z82:Op := .seq z75 z81
def z83:Op := .seq z74 z82
def z84:Op := .store 1131 1144
def z85:Op := .block [.op .add 1131 1131 1101,.op .sub 1132 1103 1123,.op .sub 1132 1132 1101]
def z86:Op := .block [.op .clmul 5 1134 1144,.op .clmulh 6 1134 1144,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1134 5 6]
def z87:Op := .seq z42 z86
def z88:Op := .store 1131 1134
def z89:Op := .block [.op .add 1131 1131 1101]
def z90:Op := .seq z88 z89
def z91:Op := .seq z87 z90
def z92:Op := .repeatK 203 1132 287 z91
def z93:Op := .seq z85 z92
def z94:Op := .seq z84 z93
def z95:Op := .seq z83 z94
def z96:Op := .block [.op .add 1131 1122 1103,.op .sub 1132 1107 1123,.op .sub 1132 1132 1101,.op .sub 1145 1129 1123,.op .sub 1145 1145 1101]
def z97:Op := .block [.op .add 1135 1122 1123,.op .add 1135 1135 1101,.op .add 1140 1131 1123]
def z98:Op := .load 1139 1140
def z99:Op := .seq z97 z98
def z100:Op := .block [.op .add 1140 1140 1101]
def z101:Op := .repeatK 204 1145 31 z65
def z102:Op := .seq z101 z36
def z103:Op := .seq z100 z102
def z104:Op := .seq z99 z103
def z105:Op := .repeatK 203 1132 351 z104
def z106:Op := .seq z96 z105
def z107:Op := .block [.op .add 1122 1122 1103,.op .add 1123 1123 1101]
def z108:Op := .seq z106 z107
def z109:Op := .seq z95 z108
def z110:Op := .seq z73 z109
def z111:Op := .repeatK 202 1100 32 z110
def z112:Op := .seq z28 z111
def z113:Op := .block [.op .add 1146 1122 1128,.op .add 1147 1122 1129,.op .add 1148 1127 1129,.op .sub 1125 1125 1124,.op .sub 1126 1126 1124]
def z114:Op := .block [.op .or 23 1103 1103,.op .or 24 1103 1103,.op .or 25 1103 1103,.const 26 16,.op .or 1149 1148 1148,.op .or 1150 1147 1147,.const 1151 4608]
def z115:Op := .block [.op .or 1152 1146 1146,.op .or 1153 1150 1150]
def z116:Op := .block [.op .or 20 1152 1152,.op .or 21 1149 1149,.op .or 22 1153 1153]
def z117:Op := .worker
def z118:Op := .block [.op .add 1152 1152 1151,.op .add 1153 1153 1151]
def z119:Op := .seq z117 z118
def z120:Op := .seq z116 z119
def z121:Op := .repeatK 203 1125 20 z120
def z122:Op := .block [.op .add 1149 1149 1105,.op .add 1150 1150 1105]
def z123:Op := .seq z121 z122
def z124:Op := .seq z115 z123
def z125:Op := .repeatK 202 1126 16 z124
def z126:Op := .seq z114 z125
def z127:Op := .seq z113 z126
def z128:Op := .seq z112 z127
def z129:Op := .repeatK 201 1100 8 z128
def z130:Op := .seq z27 z129
def z131:Op := .seq z26 z130
def z132:Op := .block [.op .or 1122 1109 1109,.const 1123 256,.const 1125 6,.const 1126 16]
def z133:Op := .block [.op .sub 1128 1123 1104]
def z134:Op := .block [.op .sub 1122 1122 1103,.op .sub 1123 1123 1101,.op .add 1135 1122 1123]
def z135:Op := .load 1144 1135
def z136:Op := .seq z134 z135
def z137:Op := .block [.op .or 1131 1109 1109,.op .sub 1145 1123 1128]
def z138:Op := .load 1139 1133
def z139:Op := .block [.op .clmul 5 1139 1144,.op .clmulh 6 1139 1144,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1139 5 6]
def z140:Op := .seq z138 z139
def z141:Op := .seq z30 z140
def z142:Op := .store 1133 1139
def z143:Op := .block [.op .add 1140 1131 1128,.op .add 1135 1122 1128]
def z144:Op := .seq z142 z143
def z145:Op := .seq z144 z102
def z146:Op := .seq z141 z145
def z147:Op := .repeatK 203 1100 96 z146
def z148:Op := .seq z137 z147
def z149:Op := .seq z136 z148
def z150:Op := .repeatK 202 1100 32 z149
def z151:Op := .seq z133 z150
def z152:Op := .block [.op .add 1146 1109 1128,.op .sub 1126 1126 1124]
def z153:Op := .block [.op .or 23 1103 1103,.op .or 24 1103 1103,.op .or 25 1103 1103,.const 26 16,.op .or 1149 1122 1122,.op .or 1150 1109 1109,.const 1151 4608]
def z154:Op := .repeatK 203 1125 6 z120
def z155:Op := .seq z154 z122
def z156:Op := .seq z115 z155
def z157:Op := .repeatK 202 1126 14 z156
def z158:Op := .seq z153 z157
def z159:Op := .seq z152 z158
def z160:Op := .seq z151 z159
def z161:Op := .repeatK 201 1100 8 z160
def z162:Op := .seq z132 z161
def z163:Op := .block [.const 1154 0,.const 1155 0,.op .or 1140 1109 1109,.const 1156 0]
def z164:Op := .block [.op .add 1133 1140 1106,.const 1157 0]
def z165:Op := .load 1158 1133
def z166:Op := .block [.op .or 1154 1156 1156,.op .or 1155 1157 1157]
def z167:Op := .block [.const 1116 0]
def z168:Op := .branch 1158 z166 z167
def z169:Op := .block [.op .add 1133 1133 1101,.op .add 1157 1157 1101]
def z170:Op := .seq z168 z169
def z171:Op := .seq z165 z170
def z172:Op := .repeatK 202 1100 32 z171
def z173:Op := .block [.op .add 1140 1140 1103,.op .add 1156 1156 1101]
def z174:Op := .seq z172 z173
def z175:Op := .seq z164 z174
def z176:Op := .repeatK 201 1100 96 z175
def z177:Op := .seq z163 z176
def z178:Op := .block [.op .mul 1131 1154 1103,.op .add 1131 1131 1109,.op .add 1135 1131 1106,.op .add 1135 1135 1155]
def z179:Op := .load 1159 1135
def z180:Op := .seq z178 z179
def z181:Op := .block [.const 1160 0,.const 1161 0,.const 1162 256]
def z182:Op := .block [.op .add 1133 1131 1161]
def z183:Op := .load 1163 1133
def z184:Op := .block [.op .or 1164 1163 1163,.op .or 1140 1109 1109]
def z185:Op := .seq z183 z184
def z186:Op := .seq z182 z185
def z187:Op := .block [.op .add 1133 1140 1161]
def z188:Op := .block [.op .add 1133 1140 1106,.op .add 1133 1133 1155]
def z189:Op := .seq z165 z188
def z190:Op := .seq z187 z189
def z191:Op := .load 1165 1133
def z192:Op := .block [.op .clmul 5 1158 1159,.op .clmulh 6 1158 1159,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1166 5 6,.op .clmul 5 1165 1163,.op .clmulh 6 1165 1163,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1167 5 6,.op .xor 1168 1166 1167]
def z193:Op := .seq z191 z192
def z194:Op := .block [.const 1164 0]
def z195:Op := .branch 1168 z194 z167
def z196:Op := .block [.op .add 1140 1140 1103]
def z197:Op := .seq z195 z196
def z198:Op := .seq z193 z197
def z199:Op := .seq z190 z198
def z200:Op := .repeatK 202 1100 96 z199
def z201:Op := .block [.op .or 1162 1161 1161,.const 1160 1]
def z202:Op := .block [.const 1116 0]
def z203:Op := .branch 1164 z201 z202
def z204:Op := .block [.op .add 1161 1161 1101]
def z205:Op := .seq z203 z204
def z206:Op := .seq z200 z205
def z207:Op := .seq z186 z206
def z208:Op := .repeatK 201 1100 256 z207
def z209:Op := .seq z181 z208
def z210:Op := .seq z180 z209
def z211:Op := .seq z177 z210
def z212:Op := .block [.op .add 1135 1131 1162]
def z213:Op := .load 1169 1135
def z214:Op := .seq z212 z213
def z215:Op := .block [.const 1169 1]
def z216:Op := .branch 1160 z214 z215
def z217:Op := .block [.const 1143 1]
def z218:Op := .block [.op .clmul 5 1143 1143,.op .clmulh 6 1143 1143,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1143 5 6,.op .clmul 5 1143 1169,.op .clmulh 6 1143 1169,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1143 5 6]
def z219:Op := .repeatK 201 1100 63 z218
def z220:Op := .block [.op .clmul 5 1143 1143,.op .clmulh 6 1143 1143,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1170 5 6]
def z221:Op := .seq z219 z220
def z222:Op := .seq z217 z221
def z223:Op := .seq z216 z222
def z224:Op := .block [.op .add 1133 1131 1106,.op .or 1171 1113 1113]
def z225:Op := .load 1158 1133
def z226:Op := .block [.op .clmul 5 1158 1170,.op .clmulh 6 1158 1170,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1158 5 6]
def z227:Op := .seq z225 z226
def z228:Op := .store 1171 1158
def z229:Op := .block [.op .add 1171 1171 1101,.op .add 1133 1133 1101]
def z230:Op := .seq z228 z229
def z231:Op := .seq z227 z230
def z232:Op := .repeatK 201 1100 32 z231
def z233:Op := .seq z224 z232
def z234:Op := .seq z223 z233
def z235:Op := .block [.const 1172 1,.op .or 1140 1109 1109,.const 1156 0]
def z236:Op := .block [.op .add 1133 1140 1162]
def z237:Op := .load 1173 1133
def z238:Op := .seq z236 z237
def z239:Op := .block [.op .eq 1173 1156 1154]
def z240:Op := .branch 1160 z238 z239
def z241:Op := .block [.op .or 1171 1113 1113,.op .add 1133 1140 1106]
def z242:Op := .seq z240 z241
def z243:Op := .load 1158 1171
def z244:Op := .seq z243 z191
def z245:Op := .block [.op .clmul 5 1158 1173,.op .clmulh 6 1158 1173,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1158 5 6,.op .xor 1168 1158 1165]
def z246:Op := .block [.const 1172 0]
def z247:Op := .branch 1168 z246 z167
def z248:Op := .block [.op .add 1171 1171 1101,.op .add 1133 1133 1101]
def z249:Op := .seq z247 z248
def z250:Op := .seq z245 z249
def z251:Op := .seq z244 z250
def z252:Op := .repeatK 202 1100 32 z251
def z253:Op := .seq z252 z173
def z254:Op := .seq z242 z253
def z255:Op := .repeatK 201 1100 96 z254
def z256:Op := .seq z235 z255
def z257:Op := .seq z234 z256
def z258:Op := .seq z211 z257
def z259:Op := .block [.const 1156 0,.op .or 1140 1108 1108]
def z260:Op := .block [.op .or 1131 1140 1140,.op .or 1135 1112 1112,.op .eq 1174 1156 1162]
def z261:Op := .load 1136 1135
def z262:Op := .block [.op .clmul 5 1134 1136,.op .clmulh 6 1134 1136,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1175 5 6,.op .xor 1174 1174 1175,.op .add 1131 1131 1101,.op .add 1135 1135 1101]
def z263:Op := .seq z261 z262
def z264:Op := .seq z75 z263
def z265:Op := .repeatK 202 1156 255 z264
def z266:Op := .seq z260 z265
def z267:Op := .load 1144 1131
def z268:Op := .block [.op .clmul 5 1144 1174,.op .clmulh 6 1144 1174,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1139 5 6]
def z269:Op := .seq z267 z268
def z270:Op := .seq z266 z269
def z271:Op := .store 1135 1139
def z272:Op := .block [.op .add 1131 1140 1106,.op .or 1135 1113 1113]
def z273:Op := .seq z271 z272
def z274:Op := .load 1141 1135
def z275:Op := .load 1142 1131
def z276:Op := .seq z274 z275
def z277:Op := .block [.op .clmul 5 1141 1139,.op .clmulh 6 1141 1139,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1141 5 6,.op .xor 1142 1142 1141]
def z278:Op := .store 1131 1142
def z279:Op := .block [.op .add 1135 1135 1101,.op .add 1131 1131 1101]
def z280:Op := .seq z278 z279
def z281:Op := .seq z277 z280
def z282:Op := .seq z276 z281
def z283:Op := .repeatK 202 1104 32 z282
def z284:Op := .block [.op .add 1156 1156 1101,.op .add 1140 1140 1103]
def z285:Op := .seq z283 z284
def z286:Op := .seq z273 z285
def z287:Op := .seq z270 z286
def z288:Op := .repeatK 201 1100 256 z287
def z289:Op := .seq z259 z288
def z290:Op := .block [.op .or 1140 1109 1109,.const 1132 0,.const 1176 8590467072]
def z291:Op := .block [.op .sub 1140 1140 1103,.op .add 1133 1140 1106,.op .sub 1135 1133 1132,.op .or 1177 1176 1176]
def z292:Op := .load 1139 1135
def z293:Op := .block [.op .add 1135 1135 1101,.op .or 1131 1133 1133]
def z294:Op := .load 1141 1177
def z295:Op := .load 1142 1131
def z296:Op := .seq z294 z295
def z297:Op := .block [.op .clmul 5 1141 1139,.op .clmulh 6 1141 1139,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1141 5 6,.op .xor 1142 1142 1141]
def z298:Op := .store 1131 1142
def z299:Op := .block [.op .add 1177 1177 1101,.op .add 1131 1131 1101]
def z300:Op := .seq z298 z299
def z301:Op := .seq z297 z300
def z302:Op := .seq z296 z301
def z303:Op := .repeatK 203 1104 32 z302
def z304:Op := .seq z293 z303
def z305:Op := .seq z292 z304
def z306:Op := .repeatK 202 1132 255 z305
def z307:Op := .seq z291 z306
def z308:Op := .block [.op .sub 1176 1176 1104,.op .or 1117 1176 1176]
def z309:Op := .load 1121 1133
def z310:Op := .store 1117 1121
def z311:Op := .block [.op .add 1117 1117 1101,.op .add 1133 1133 1101]
def z312:Op := .seq z310 z311
def z313:Op := .seq z309 z312
def z314:Op := .repeatK 202 1100 32 z313
def z315:Op := .block [.op .add 1132 1132 1101]
def z316:Op := .seq z314 z315
def z317:Op := .seq z308 z316
def z318:Op := .seq z307 z317
def z319:Op := .repeatK 201 1100 256 z318
def z320:Op := .seq z290 z319
def z321:Op := .block [.const 1114 1]
def z322:Op := .seq z320 z321
def z323:Op := .seq z289 z322
def z324:Op := .branch 1172 z323 z1
def z325:Op := .seq z258 z324
def z326:Op := .seq z162 z325
def z327:Op := .seq z131 z326
def z328:Op := .branch 1114 z1 z327
def z329:Op := .block [.op .add 1115 1115 1101]
def z330:Op := .seq z328 z329
def z331:Op := .repeatK 200 1100 3 z330
def z332:Op := .seq z0 z331
def program:Op:=z332
theorem certified:Fixed program.ir 1486192702 0 14957:=by
  have hf:program.fuel=1486192702:=by decide +kernel
  have hs:program.size=14957:=by decide +kernel
  rw [← hf,← hs]
  exact Op.valid (by decide +kernel)
end Lvm6.Hybrid.Decoder.Walk.Accum.Last
end SourceFrontCheckLast
section SourceFrontCheckMiddle
namespace Lvm6.Hybrid.Decoder.Walk.Accum.Middle
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
def z0:Op := .block [.const 1100 18446744073709551615,.const 1101 1,.const 1102 0,.const 1103 4128,.const 1104 32,.const 1105 16,.const 1106 4096,.const 1107 5184,.const 1108 8724152320,.const 1109 8741060608,.const 1110 8657043456,.const 1111 8590458880,.const 1112 8623489024,.const 1113 8606711808,.const 1114 0,.const 1115 0]
def z1:Op := .block [.const 1116 0]
def z2:Op := .block [.op .or 1117 1108 1108]
def z3:Op := .block [.const 1118 8657043456]
def z4:Op := .block [.const 1119 1,.op .eq 1120 1115 1119]
def z5:Op := .block [.const 1118 8685576192]
def z6:Op := .branch 1120 z5 z1
def z7:Op := .seq z4 z6
def z8:Op := .block [.const 1119 2,.op .eq 1120 1115 1119]
def z9:Op := .block [.const 1118 8678443008]
def z10:Op := .branch 1120 z9 z1
def z11:Op := .seq z8 z10
def z12:Op := .seq z7 z11
def z13:Op := .seq z3 z12
def z14:Op := .block [.const 1119 3,.op .eq 1120 1115 1119]
def z15:Op := .seq z14 z10
def z16:Op := .block [.const 1119 4,.op .eq 1120 1115 1119]
def z17:Op := .seq z16 z10
def z18:Op := .load 1121 1118
def z19:Op := .store 1117 1121
def z20:Op := .block [.op .add 1117 1117 1101,.op .add 1118 1118 1101]
def z21:Op := .seq z19 z20
def z22:Op := .seq z18 z21
def z23:Op := .repeatK 201 1100 7133184 z22
def z24:Op := .seq z17 z23
def z25:Op := .seq z15 z24
def z26:Op := .seq z13 z25
def z27:Op := .seq z2 z26
def z28:Op := .block [.const 1118 8664176640]
def z29:Op := .block [.const 1118 8692709376]
def z30:Op := .branch 1120 z29 z1
def z31:Op := .seq z4 z30
def z32:Op := .seq z8 z30
def z33:Op := .seq z31 z32
def z34:Op := .seq z28 z33
def z35:Op := .seq z14 z6
def z36:Op := .seq z16 z6
def z37:Op := .seq z36 z23
def z38:Op := .seq z35 z37
def z39:Op := .seq z34 z38
def z40:Op := .block [.const 1118 8671309824]
def z41:Op := .block [.const 1118 8699842560]
def z42:Op := .branch 1120 z41 z1
def z43:Op := .seq z4 z42
def z44:Op := .seq z8 z42
def z45:Op := .seq z43 z44
def z46:Op := .seq z40 z45
def z47:Op := .seq z14 z42
def z48:Op := .seq z16 z30
def z49:Op := .seq z48 z23
def z50:Op := .seq z47 z49
def z51:Op := .seq z46 z50
def z52:Op := .seq z39 z51
def z53:Op := .seq z27 z52
def z54:Op := .block [.op .or 1122 1108 1108,.const 1123 0,.const 1124 2,.const 1125 324,.const 1126 258]
def z55:Op := .block [.op .or 1127 1122 1122,.op .or 1128 1123 1123,.op .add 1129 1128 1104]
def z56:Op := .block [.op .or 1130 1122 1122,.op .or 1131 1122 1122,.op .sub 1132 1107 1123]
def z57:Op := .block [.op .add 1133 1131 1123]
def z58:Op := .load 1134 1133
def z59:Op := .seq z57 z58
def z60:Op := .block [.op .or 1130 1131 1131]
def z61:Op := .block [.const 1116 0]
def z62:Op := .branch 1134 z60 z61
def z63:Op := .block [.op .add 1131 1131 1103]
def z64:Op := .seq z62 z63
def z65:Op := .seq z59 z64
def z66:Op := .repeatK 203 1132 5184 z65
def z67:Op := .seq z56 z66
def z68:Op := .block [.op .or 1131 1122 1122,.op .or 1135 1130 1130]
def z69:Op := .load 1134 1131
def z70:Op := .load 1136 1135
def z71:Op := .seq z69 z70
def z72:Op := .store 1131 1136
def z73:Op := .store 1135 1134
def z74:Op := .block [.op .add 1131 1131 1101,.op .add 1135 1135 1101]
def z75:Op := .seq z73 z74
def z76:Op := .seq z72 z75
def z77:Op := .seq z71 z76
def z78:Op := .repeatK 203 1100 4128 z77
def z79:Op := .seq z68 z78
def z80:Op := .block [.op .add 1131 1122 1128,.op .add 1137 1127 1129,.op .sub 1132 1123 1128,.op .sub 1138 1103 1129]
def z81:Op := .load 1139 1131
def z82:Op := .block [.op .add 1131 1131 1101,.op .or 1135 1137 1137,.op .add 1140 1122 1129]
def z83:Op := .seq z81 z82
def z84:Op := .load 1141 1135
def z85:Op := .load 1142 1140
def z86:Op := .seq z84 z85
def z87:Op := .block [.op .clmul 5 1141 1139,.op .clmulh 6 1141 1139,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1141 5 6,.op .xor 1142 1142 1141]
def z88:Op := .store 1140 1142
def z89:Op := .block [.op .add 1135 1135 1101,.op .add 1140 1140 1101]
def z90:Op := .seq z88 z89
def z91:Op := .seq z87 z90
def z92:Op := .seq z86 z91
def z93:Op := .repeatK 204 1138 4096 z92
def z94:Op := .block [.op .add 1137 1137 1103]
def z95:Op := .seq z93 z94
def z96:Op := .seq z83 z95
def z97:Op := .repeatK 203 1132 31 z96
def z98:Op := .seq z80 z97
def z99:Op := .seq z79 z98
def z100:Op := .seq z67 z99
def z101:Op := .block [.op .add 1131 1122 1123]
def z102:Op := .load 1134 1131
def z103:Op := .block [.const 1143 1]
def z104:Op := .block [.op .clmul 5 1143 1143,.op .clmulh 6 1143 1143,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1143 5 6,.op .clmul 5 1143 1134,.op .clmulh 6 1143 1134,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1143 5 6]
def z105:Op := .repeatK 203 1100 63 z104
def z106:Op := .block [.op .clmul 5 1143 1143,.op .clmulh 6 1143 1143,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1144 5 6]
def z107:Op := .seq z105 z106
def z108:Op := .seq z103 z107
def z109:Op := .seq z102 z108
def z110:Op := .seq z101 z109
def z111:Op := .store 1131 1144
def z112:Op := .block [.op .add 1131 1131 1101,.op .sub 1132 1103 1123,.op .sub 1132 1132 1101]
def z113:Op := .block [.op .clmul 5 1134 1144,.op .clmulh 6 1134 1144,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1134 5 6]
def z114:Op := .seq z69 z113
def z115:Op := .store 1131 1134
def z116:Op := .block [.op .add 1131 1131 1101]
def z117:Op := .seq z115 z116
def z118:Op := .seq z114 z117
def z119:Op := .repeatK 203 1132 4127 z118
def z120:Op := .seq z112 z119
def z121:Op := .seq z111 z120
def z122:Op := .seq z110 z121
def z123:Op := .block [.op .add 1131 1122 1103,.op .sub 1132 1107 1123,.op .sub 1132 1132 1101,.op .sub 1145 1129 1123,.op .sub 1145 1145 1101]
def z124:Op := .block [.op .add 1135 1122 1123,.op .add 1135 1135 1101,.op .add 1140 1131 1123]
def z125:Op := .load 1139 1140
def z126:Op := .seq z124 z125
def z127:Op := .block [.op .add 1140 1140 1101]
def z128:Op := .repeatK 204 1145 31 z92
def z129:Op := .seq z128 z63
def z130:Op := .seq z127 z129
def z131:Op := .seq z126 z130
def z132:Op := .repeatK 203 1132 5183 z131
def z133:Op := .seq z123 z132
def z134:Op := .block [.op .add 1122 1122 1103,.op .add 1123 1123 1101]
def z135:Op := .seq z133 z134
def z136:Op := .seq z122 z135
def z137:Op := .seq z100 z136
def z138:Op := .repeatK 202 1100 32 z137
def z139:Op := .seq z55 z138
def z140:Op := .block [.op .add 1146 1122 1128,.op .add 1147 1122 1129,.op .add 1148 1127 1129,.op .sub 1125 1125 1124,.op .sub 1126 1126 1124]
def z141:Op := .block [.op .or 23 1103 1103,.op .or 24 1103 1103,.op .or 25 1103 1103,.const 26 16,.op .or 1149 1148 1148,.op .or 1150 1147 1147,.const 1151 66048]
def z142:Op := .block [.op .or 1152 1146 1146,.op .or 1153 1150 1150]
def z143:Op := .block [.op .or 20 1152 1152,.op .or 21 1149 1149,.op .or 22 1153 1153]
def z144:Op := .worker
def z145:Op := .block [.op .add 1152 1152 1151,.op .add 1153 1153 1151]
def z146:Op := .seq z144 z145
def z147:Op := .seq z143 z146
def z148:Op := .repeatK 203 1125 322 z147
def z149:Op := .block [.op .add 1149 1149 1105,.op .add 1150 1150 1105]
def z150:Op := .seq z148 z149
def z151:Op := .seq z142 z150
def z152:Op := .repeatK 202 1126 256 z151
def z153:Op := .seq z141 z152
def z154:Op := .seq z140 z153
def z155:Op := .seq z139 z154
def z156:Op := .repeatK 201 1100 32 z155
def z157:Op := .seq z54 z156
def z158:Op := .repeatK 203 1125 258 z147
def z159:Op := .seq z158 z149
def z160:Op := .seq z142 z159
def z161:Op := .repeatK 202 1126 192 z160
def z162:Op := .seq z141 z161
def z163:Op := .seq z140 z162
def z164:Op := .seq z139 z163
def z165:Op := .repeatK 201 1100 32 z164
def z166:Op := .repeatK 203 1125 194 z147
def z167:Op := .seq z166 z149
def z168:Op := .seq z142 z167
def z169:Op := .repeatK 202 1126 128 z168
def z170:Op := .seq z141 z169
def z171:Op := .seq z140 z170
def z172:Op := .seq z139 z171
def z173:Op := .repeatK 201 1100 32 z172
def z174:Op := .repeatK 203 1125 130 z147
def z175:Op := .seq z174 z149
def z176:Op := .seq z142 z175
def z177:Op := .repeatK 202 1126 64 z176
def z178:Op := .seq z141 z177
def z179:Op := .seq z140 z178
def z180:Op := .seq z139 z179
def z181:Op := .repeatK 201 1100 32 z180
def z182:Op := .seq z173 z181
def z183:Op := .seq z165 z182
def z184:Op := .seq z157 z183
def z185:Op := .seq z53 z184
def z186:Op := .block [.op .or 1122 1109 1109,.const 1123 4096,.const 1125 68,.const 1126 256]
def z187:Op := .block [.op .sub 1128 1123 1104]
def z188:Op := .block [.op .sub 1122 1122 1103,.op .sub 1123 1123 1101,.op .add 1135 1122 1123]
def z189:Op := .load 1144 1135
def z190:Op := .seq z188 z189
def z191:Op := .block [.op .or 1131 1109 1109,.op .sub 1145 1123 1128]
def z192:Op := .load 1139 1133
def z193:Op := .block [.op .clmul 5 1139 1144,.op .clmulh 6 1139 1144,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1139 5 6]
def z194:Op := .seq z192 z193
def z195:Op := .seq z57 z194
def z196:Op := .store 1133 1139
def z197:Op := .block [.op .add 1140 1131 1128,.op .add 1135 1122 1128]
def z198:Op := .seq z196 z197
def z199:Op := .seq z198 z129
def z200:Op := .seq z195 z199
def z201:Op := .repeatK 203 1100 1088 z200
def z202:Op := .seq z191 z201
def z203:Op := .seq z190 z202
def z204:Op := .repeatK 202 1100 32 z203
def z205:Op := .seq z187 z204
def z206:Op := .block [.op .add 1146 1109 1128,.op .sub 1126 1126 1124]
def z207:Op := .block [.op .or 23 1103 1103,.op .or 24 1103 1103,.op .or 25 1103 1103,.const 26 16,.op .or 1149 1122 1122,.op .or 1150 1109 1109,.const 1151 66048]
def z208:Op := .repeatK 203 1125 68 z147
def z209:Op := .seq z208 z149
def z210:Op := .seq z142 z209
def z211:Op := .repeatK 202 1126 254 z210
def z212:Op := .seq z207 z211
def z213:Op := .seq z206 z212
def z214:Op := .seq z205 z213
def z215:Op := .repeatK 201 1100 64 z214
def z216:Op := .repeatK 202 1126 126 z210
def z217:Op := .seq z207 z216
def z218:Op := .seq z206 z217
def z219:Op := .seq z205 z218
def z220:Op := .repeatK 201 1100 64 z219
def z221:Op := .seq z215 z220
def z222:Op := .seq z186 z221
def z223:Op := .block [.const 1154 0,.const 1155 0,.op .or 1140 1109 1109,.const 1156 0]
def z224:Op := .block [.op .add 1133 1140 1106,.const 1157 0]
def z225:Op := .load 1158 1133
def z226:Op := .block [.op .or 1154 1156 1156,.op .or 1155 1157 1157]
def z227:Op := .block [.const 1116 0]
def z228:Op := .branch 1158 z226 z227
def z229:Op := .block [.op .add 1133 1133 1101,.op .add 1157 1157 1101]
def z230:Op := .seq z228 z229
def z231:Op := .seq z225 z230
def z232:Op := .repeatK 202 1100 32 z231
def z233:Op := .block [.op .add 1140 1140 1103,.op .add 1156 1156 1101]
def z234:Op := .seq z232 z233
def z235:Op := .seq z224 z234
def z236:Op := .repeatK 201 1100 1088 z235
def z237:Op := .seq z223 z236
def z238:Op := .block [.op .mul 1131 1154 1103,.op .add 1131 1131 1109,.op .add 1135 1131 1106,.op .add 1135 1135 1155]
def z239:Op := .load 1159 1135
def z240:Op := .seq z238 z239
def z241:Op := .block [.const 1160 0,.const 1161 0,.const 1162 4096]
def z242:Op := .block [.op .add 1133 1131 1161]
def z243:Op := .load 1163 1133
def z244:Op := .block [.op .or 1164 1163 1163,.op .or 1140 1109 1109]
def z245:Op := .seq z243 z244
def z246:Op := .seq z242 z245
def z247:Op := .block [.op .add 1133 1140 1161]
def z248:Op := .block [.op .add 1133 1140 1106,.op .add 1133 1133 1155]
def z249:Op := .seq z225 z248
def z250:Op := .seq z247 z249
def z251:Op := .load 1165 1133
def z252:Op := .block [.op .clmul 5 1158 1159,.op .clmulh 6 1158 1159,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1166 5 6,.op .clmul 5 1165 1163,.op .clmulh 6 1165 1163,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1167 5 6,.op .xor 1168 1166 1167]
def z253:Op := .seq z251 z252
def z254:Op := .block [.const 1164 0]
def z255:Op := .branch 1168 z254 z227
def z256:Op := .block [.op .add 1140 1140 1103]
def z257:Op := .seq z255 z256
def z258:Op := .seq z253 z257
def z259:Op := .seq z250 z258
def z260:Op := .repeatK 202 1100 1088 z259
def z261:Op := .block [.op .or 1162 1161 1161,.const 1160 1]
def z262:Op := .block [.const 1116 0]
def z263:Op := .branch 1164 z261 z262
def z264:Op := .block [.op .add 1161 1161 1101]
def z265:Op := .seq z263 z264
def z266:Op := .seq z260 z265
def z267:Op := .seq z246 z266
def z268:Op := .repeatK 201 1100 4096 z267
def z269:Op := .seq z241 z268
def z270:Op := .seq z240 z269
def z271:Op := .seq z237 z270
def z272:Op := .block [.op .add 1135 1131 1162]
def z273:Op := .load 1169 1135
def z274:Op := .seq z272 z273
def z275:Op := .block [.const 1169 1]
def z276:Op := .branch 1160 z274 z275
def z277:Op := .block [.const 1143 1]
def z278:Op := .block [.op .clmul 5 1143 1143,.op .clmulh 6 1143 1143,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1143 5 6,.op .clmul 5 1143 1169,.op .clmulh 6 1143 1169,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1143 5 6]
def z279:Op := .repeatK 201 1100 63 z278
def z280:Op := .block [.op .clmul 5 1143 1143,.op .clmulh 6 1143 1143,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1170 5 6]
def z281:Op := .seq z279 z280
def z282:Op := .seq z277 z281
def z283:Op := .seq z276 z282
def z284:Op := .block [.op .add 1133 1131 1106,.op .or 1171 1113 1113]
def z285:Op := .load 1158 1133
def z286:Op := .block [.op .clmul 5 1158 1170,.op .clmulh 6 1158 1170,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1158 5 6]
def z287:Op := .seq z285 z286
def z288:Op := .store 1171 1158
def z289:Op := .block [.op .add 1171 1171 1101,.op .add 1133 1133 1101]
def z290:Op := .seq z288 z289
def z291:Op := .seq z287 z290
def z292:Op := .repeatK 201 1100 32 z291
def z293:Op := .seq z284 z292
def z294:Op := .seq z283 z293
def z295:Op := .block [.const 1172 1,.op .or 1140 1109 1109,.const 1156 0]
def z296:Op := .block [.op .add 1133 1140 1162]
def z297:Op := .load 1173 1133
def z298:Op := .seq z296 z297
def z299:Op := .block [.op .eq 1173 1156 1154]
def z300:Op := .branch 1160 z298 z299
def z301:Op := .block [.op .or 1171 1113 1113,.op .add 1133 1140 1106]
def z302:Op := .seq z300 z301
def z303:Op := .load 1158 1171
def z304:Op := .seq z303 z251
def z305:Op := .block [.op .clmul 5 1158 1173,.op .clmulh 6 1158 1173,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1158 5 6,.op .xor 1168 1158 1165]
def z306:Op := .block [.const 1172 0]
def z307:Op := .branch 1168 z306 z227
def z308:Op := .block [.op .add 1171 1171 1101,.op .add 1133 1133 1101]
def z309:Op := .seq z307 z308
def z310:Op := .seq z305 z309
def z311:Op := .seq z304 z310
def z312:Op := .repeatK 202 1100 32 z311
def z313:Op := .seq z312 z233
def z314:Op := .seq z302 z313
def z315:Op := .repeatK 201 1100 1088 z314
def z316:Op := .seq z295 z315
def z317:Op := .seq z294 z316
def z318:Op := .seq z271 z317
def z319:Op := .block [.const 1156 0,.op .or 1140 1108 1108]
def z320:Op := .block [.op .or 1131 1140 1140,.op .or 1135 1112 1112,.op .eq 1174 1156 1162]
def z321:Op := .load 1136 1135
def z322:Op := .block [.op .clmul 5 1134 1136,.op .clmulh 6 1134 1136,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1175 5 6,.op .xor 1174 1174 1175,.op .add 1131 1131 1101,.op .add 1135 1135 1101]
def z323:Op := .seq z321 z322
def z324:Op := .seq z102 z323
def z325:Op := .repeatK 202 1156 4095 z324
def z326:Op := .seq z320 z325
def z327:Op := .load 1144 1131
def z328:Op := .block [.op .clmul 5 1144 1174,.op .clmulh 6 1144 1174,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1139 5 6]
def z329:Op := .seq z327 z328
def z330:Op := .seq z326 z329
def z331:Op := .store 1135 1139
def z332:Op := .block [.op .add 1131 1140 1106,.op .or 1135 1113 1113]
def z333:Op := .seq z331 z332
def z334:Op := .load 1141 1135
def z335:Op := .load 1142 1131
def z336:Op := .seq z334 z335
def z337:Op := .block [.op .clmul 5 1141 1139,.op .clmulh 6 1141 1139,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1141 5 6,.op .xor 1142 1142 1141]
def z338:Op := .store 1131 1142
def z339:Op := .block [.op .add 1135 1135 1101,.op .add 1131 1131 1101]
def z340:Op := .seq z338 z339
def z341:Op := .seq z337 z340
def z342:Op := .seq z336 z341
def z343:Op := .repeatK 202 1104 32 z342
def z344:Op := .block [.op .add 1156 1156 1101,.op .add 1140 1140 1103]
def z345:Op := .seq z343 z344
def z346:Op := .seq z333 z345
def z347:Op := .seq z330 z346
def z348:Op := .repeatK 201 1100 4096 z347
def z349:Op := .seq z319 z348
def z350:Op := .block [.op .or 1140 1109 1109,.const 1132 0,.const 1176 8590589952]
def z351:Op := .block [.op .sub 1140 1140 1103,.op .add 1133 1140 1106,.op .sub 1135 1133 1132,.op .or 1177 1176 1176]
def z352:Op := .load 1139 1135
def z353:Op := .block [.op .add 1135 1135 1101,.op .or 1131 1133 1133]
def z354:Op := .load 1141 1177
def z355:Op := .load 1142 1131
def z356:Op := .seq z354 z355
def z357:Op := .block [.op .clmul 5 1141 1139,.op .clmulh 6 1141 1139,.op .clmul 7 6 2,.op .clmulh 8 6 2,.op .clmul 6 8 2,.op .xor 5 5 7,.op .xor 1141 5 6,.op .xor 1142 1142 1141]
def z358:Op := .store 1131 1142
def z359:Op := .block [.op .add 1177 1177 1101,.op .add 1131 1131 1101]
def z360:Op := .seq z358 z359
def z361:Op := .seq z357 z360
def z362:Op := .seq z356 z361
def z363:Op := .repeatK 203 1104 32 z362
def z364:Op := .seq z353 z363
def z365:Op := .seq z352 z364
def z366:Op := .repeatK 202 1132 4095 z365
def z367:Op := .seq z351 z366
def z368:Op := .block [.op .sub 1176 1176 1104,.op .or 1117 1176 1176]
def z369:Op := .load 1121 1133
def z370:Op := .store 1117 1121
def z371:Op := .block [.op .add 1117 1117 1101,.op .add 1133 1133 1101]
def z372:Op := .seq z370 z371
def z373:Op := .seq z369 z372
def z374:Op := .repeatK 202 1100 32 z373
def z375:Op := .block [.op .add 1132 1132 1101]
def z376:Op := .seq z374 z375
def z377:Op := .seq z368 z376
def z378:Op := .seq z367 z377
def z379:Op := .repeatK 201 1100 4096 z378
def z380:Op := .seq z350 z379
def z381:Op := .block [.const 1114 1]
def z382:Op := .seq z380 z381
def z383:Op := .seq z349 z382
def z384:Op := .branch 1172 z383 z1
def z385:Op := .seq z318 z384
def z386:Op := .seq z222 z385
def z387:Op := .seq z185 z386
def z388:Op := .branch 1114 z1 z387
def z389:Op := .block [.op .add 1115 1115 1101]
def z390:Op := .seq z388 z389
def z391:Op := .repeatK 200 1100 5 z390
def z392:Op := .seq z0 z391
def program:Op:=z392
theorem certified:Fixed program.ir 2918782905365 0 43832:=by
  have hf:program.fuel=2918782905365:=by decide +kernel
  have hs:program.size=43832:=by decide +kernel
  rw [← hf,← hs]
  exact Op.valid (by decide +kernel)
end Lvm6.Hybrid.Decoder.Walk.Accum.Middle
end SourceFrontCheckMiddle
section SourceFrontCheckInner
namespace Lvm6.Hybrid.Decoder.Walk.Accum
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
def avoid (d:Nat):Bool:=decide (d < 190∨198 < d)
def avoids:XIR→Bool
  | .blk ps => ps.all (fun p => avoid p.dst)
  | .load d _ => avoid d
  | .store _ _ => true
  | .input d _ => avoid d
  | .out _ => true
  | .seq p q | .ite _ p q => avoids p && avoids q
  | .loopK c _ _ p | .loopT c _ _ p => avoid c && avoids p
theorem avoids_clear {p:XIR} (h:avoids p=true) (i:Nat) (hi:190≤ i)
    (hj:i≤198) : ¬ Writes p i:=by
  induction p <;> simp only [avoids,avoid,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Writes,cTmp] at *
  · rintro ⟨u,hu,he⟩
    have:=h u hu
    omega
  · omega
  · omega
  · omega
  · exact id
  · rename_i ih iq; exact not_or.mpr ⟨ih h.1,iq h.2⟩
  · rename_i ih iq; exact not_or.mpr ⟨ih h.1,iq h.2⟩
  · rename_i ih; exact not_or.mpr ⟨by omega,not_or.mpr ⟨by omega,ih h.2⟩⟩
  · rename_i ih; exact not_or.mpr ⟨by omega,ih h.2⟩
abbrev solveMiddle:=Middle.program.ir
abbrev solveLast:=Last.program.ir
theorem Middle.clear (i:Nat) (hi:190≤ i) (hj:i≤198) : ¬ Writes solveMiddle i :=
  avoids_clear (p:=solveMiddle) (by decide +kernel) i hi hj
theorem Last.clear (i:Nat) (hi:190≤ i) (hj:i≤198) : ¬ Writes solveLast i :=
  avoids_clear (p:=solveLast) (by decide +kernel) i hi hj
end Lvm6.Hybrid.Decoder.Walk.Accum
end SourceFrontCheckInner
