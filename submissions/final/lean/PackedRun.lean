import PackedField
import Lvm6XDescSbL
import Lvm6FDSemBase
import Lvm6XBOut
import LvmXLoop
namespace Lvm6.Hybrid.Decoder
open RecursionFast Lvm.X
structure Fixed (p:XIR) (fuel words size:Nat):Prop where
  wf:WF p
  loops : ∀ I t s,BoundsOk I t p s
  cost_eq : ∀ t,cost p t=fuel
  outs_eq : ∀ t,outs p t=words
  size_eq:sizeIR p=size
theorem Fixed.seq {p q:XIR} {a b c d e f:Nat} (hp:Fixed p a b c) (hq:Fixed q d e f) :
    Fixed (.seq p q) (a+d+1) (b+e) (c+f+1) :=
  ⟨⟨hp.wf,hq.wf⟩,fun I t s => ⟨hp.loops I t s,hq.loops I t _⟩,
    fun t => by rw [cost,hp.cost_eq,hq.cost_eq],
    fun t => by rw [outs,hp.outs_eq,hq.outs_eq],
    by rw [sizeIR,hp.size_eq,hq.size_eq]⟩
end Lvm6.Hybrid.Decoder
section SourceHybridDecoderTile
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
structure Kernel (p:XIR) (a b:Nat) extends Fixed p a 0 b where
  clear : ∀ i,199≤ i→i≤229 → ¬ Writes p i
variable {p q:XIR} {a b c d n:Nat}
theorem Kernel.seq (hp:Kernel p a b) (hq:Kernel q c d) :
    Kernel (.seq p q) (a+c+1) (b+d+1) :=
  ⟨hp.toFixed.seq hq.toFixed,fun i hi hj => not_or.mpr ⟨hp.clear i hi hj,hq.clear i hi hj⟩⟩
theorem primitive (xs:List Prim) (hw : ∀ u∈xs,4≤u.dst∧(u.dst < 199∨229 < u.dst)) :
    Kernel (.blk xs) (blkSteps xs.length) (blkSteps xs.length) :=
  ⟨⟨fun u hu => (hw u hu).1,fun _ _ _ => trivial,fun _ => rfl,fun _ => rfl,rfl⟩,
   fun i hi hj ⟨u,hu,h⟩ => by have:=(hw u hu).2; omega⟩
def serial (f:Nat→XIR):Nat→XIR
  | 0 => .blk []
  | j+1 => .seq (serial f j) (f j)
theorem serial_kernel {f:Nat→XIR} (h : ∀ j < n,Kernel (f j) a b) :
    Kernel (serial f n) (1+n*(a+1)) (1+n*(b+1)):=by
  induction n with
  | zero =>
    simp only [serial,zero_mul,add_zero]
    exact primitive [] (by simp)
  | succ n ih =>
    rw [serial]
    have hq:=(ih fun j hj => h j (by omega)).seq (h n (by omega))
    rw [Nat.succ_mul,Nat.succ_mul]
    simpa only [Nat.add_assoc] using hq
def unpack (u:Nat):XIR :=
  .seq (.load 19 20) (.blk [.op .and u 19 17,.op .shr (u+1) 19 16,.op .add 20 20 cOne])
theorem unpack_kernel {u:Nat} (hu:4≤u) (hu':u+1 < 199∨229 < u) :
    Kernel (unpack u) 7 7:=by
  refine Kernel.seq (a:=1) (b:=1) (c:=5) (d:=5) ?_ ?_
  · exact ⟨⟨by simp [WF],fun _ _ _ => trivial,fun _ => rfl,fun _ => rfl,rfl⟩,
      fun i hi hj h => by change i=19 at h; omega⟩
  · apply primitive
    simp [Prim.dst,cOne];omega
def unpackRow (src stride base count:Nat) :=
  XIR.seq (.blk [.op .or 20 src src])
    (.seq (serial (fun i => unpack (base+2*i)) count)
      (.blk [.op .add src src stride]))
theorem unpackRow_kernel {src stride base count:Nat} (hs:4≤src) (h:src < 199)
    (hu:4≤base) (hv:base + 2*count≤199∨229 < base) :
    Kernel (unpackRow src stride base count) (1+((1+count*8)+1+1)+1)
      (1+((1+count*8)+1+1)+1):=by
  unfold unpackRow
  refine (primitive _ ?_).seq ((serial_kernel (a:=7) (b:=7) ?_).seq (primitive _ ?_))
  · simp [Prim.dst]
  · intro j hj
    exact unpack_kernel (by omega) (by omega)
  · simp [Prim.dst,hs,h]
def Breg (i j:Nat):=512 + 32*i + j
def Areg (i:Nat):=64 + i
def tailDot (dst j:Nat):Nat→List Prim
  | 0 => [.op .clmul dst (Areg 0) (Breg 0 j)]
  | i+1 => tailDot dst j i ++
    [.op .clmul 19 (Areg (i+1)) (Breg (i+1) j),.op .xor dst dst 19]
def reduction (dst:Nat):List Prim :=
  [.op .shr 19 dst 12,.op .clmul 19 19 15,.op .shr 19 19 13,
   .op .clmul 19 19 14,.op .xor dst dst 19]
def dot (dst j:Nat):=XIR.blk (tailDot dst j 63 ++ reduction dst)
theorem tail_len (dst j n:Nat):(tailDot dst j n).length=1+2*n:=by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tailDot,List.length_append,ih,List.length_cons,List.length_nil];omega
theorem tail_dst (dst j n:Nat) : ∀ u∈tailDot dst j n,u.dst=dst∨u.dst=19:=by
  induction n with
  | zero => simp [tailDot,Prim.dst]
  | succ n ih =>
    intro u hu
    rw [tailDot,List.mem_append] at hu
    rcases hu with hu|hu
    · exact ih u hu
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl <;> simp [Prim.dst]
theorem dot_kernel {dst j:Nat} (hd:4≤dst) (he:dst < 199) :
    Kernel (dot dst j) 263 263:=by
  have h:blkSteps (tailDot dst j 63 ++ reduction dst).length=263:=by
    rw [List.length_append,tail_len];rfl
  unfold dot
  rw [← h]
  apply primitive
  intro u hu
  rw [List.mem_append] at hu
  rcases hu with hu|hu
  · have:=tail_dst dst j 63 u hu; omega
  · simp only [reduction,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> simp [Prim.dst,hd,he]
def addPair:XIR :=
  .seq (.load 19 20)
    (.seq (.blk [.op .shl 18 18 16,.op .xor 18 18 21,.op .xor 19 19 18])
      (.seq (.store 20 19) (.blk [.op .add 20 20 cOne])))
def pair (j:Nat):XIR := .seq (dot 21 (2*j)) (.seq (dot 18 (2*j+1)) addPair)
def Arow:=unpackRow 6 9 64 32
def Brow (j:Nat):=unpackRow 7 10 (Breg j 0) 16
def row:XIR :=
  .seq Arow (.seq (.blk [.op .or 20 8 8])
    (.seq (serial pair 16) (.blk [.op .add 8 8 11])))
def pre:XIR := .blk [.const 12 31,.const 13 33,.const 14 0x1a7bf2cb9,
    .const 15 0x1d5971e68,.const 16 32,.const 17 0xffffffff]
def tile:XIR := .seq pre (.seq (serial Brow 64) (.loopK 199 16 32 row))
theorem addPair_kernel:Kernel addPair 14 15:=by
  constructor
  · exact ⟨by simp +decide [addPair,WF,cOne],
      fun _ _ _ => by simp [addPair,BoundsOk],fun _ => rfl,fun _ => rfl,rfl⟩
  · intro i hi hj; simp [addPair,Writes,cTmp,Prim.dst];omega
theorem pair_kernel (j:Nat):Kernel (pair j) 542 543 :=
  (dot_kernel (by decide) (by decide)).seq ((dot_kernel (by decide) (by decide)).seq addPair_kernel)
theorem row_kernel:Kernel row 8955 8971:=by
  have ha:Kernel Arow 261 261:=unpackRow_kernel (by decide) (by decide) (by decide) (by decide)
  exact ha.seq ((primitive _ (by simp [Prim.dst])).seq
    ((serial_kernel (fun j _ => pair_kernel j)).seq (primitive _ (by simp [Prim.dst]))))
theorem fixed_tile:Fixed tile 295254 0 17572:=by
  have hw:Kernel pre 11 11:=primitive _ (by simp [Prim.dst])
  have hb:Kernel (serial Brow 64) 8577 8577 :=
    serial_kernel (a:=133) (b:=133) (n:=64) (f:=Brow) (fun j _ =>
      unpackRow_kernel (src:=7) (base:=Breg j 0) (stride:=10) (count:=16)
        (by decide) (by decide) (by unfold Breg; omega) (by unfold Breg; omega))
  have hl:Fixed (.loopK 199 16 32 row) 286664 0 8982:=by
    refine ⟨⟨by decide,by decide,row_kernel.clear _ (by decide) (by decide),row_kernel.wf⟩,
      fun I n _ _ _ => row_kernel.loops I n _,?_,?_,?_⟩
    · intro n; rw [cost,row_kernel.cost_eq]; rfl
    · intro n; rw [outs,row_kernel.outs_eq,Nat.mul_zero]
    · rw [sizeIR,row_kernel.size_eq]
  exact hw.toFixed.seq (hb.toFixed.seq hl)
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderTile
section SourceHybridDecoderF32
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Quad.Tasks.Inner.Physical Quad.Tasks.OuterSetup.Geometry.EC Binary
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
def rawMul (a b:Word):=XOp.clmul.eval a b
def reduce32 (a:Word):Word :=
  a ^^^ rawMul (rawMul (a >>> 31) 0x1d5971e68 >>> 33) 0x1a7bf2cb9
private def part (n:Nat) (a b:Word):BitVec 128 :=
  Fin.foldl n (fun acc i => if a.getLsbD i then
    acc ^^^ (b.zeroExtend 128 <<< (i:Nat)) else acc) 0
private theorem part_succ (n:Nat) (a b:Word) :
    part (n+1) a b=if a.toNat.testBit n then
      part n a b ^^^ (b.zeroExtend 128 <<< n) else part n a b:=by
  rw [part,Fin.foldl_succ_last]
  rfl
private theorem nat_shift (b:Word) {n:Nat} (hn:n < 64) :
    (b.zeroExtend 128 <<< n).toNat=2^n*b.toNat:=by
  change (b.setWidth 128 <<< n).toNat=_
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,Nat.mod_eq_of_lt
    (b.isLt.trans_le (by decide:(2:Nat)^64≤2^128)),Nat.shiftLeft_eq,mul_comm]
  apply Nat.mod_eq_of_lt
  refine (Nat.mul_lt_mul_of_pos_left b.isLt (Nat.two_pow_pos n)).trans_le ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
private theorem part_xor (a b c:Word) (n:Nat) :
    part n (a ^^^ b) c=part n a c ^^^ part n b c:=by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    rw [part_succ,part_succ,part_succ,ih,BitVec.toNat_xor,Nat.testBit_xor]
    cases a.toNat.testBit n <;> cases b.toNat.testBit n <;>
      simp only [Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false,ite_true,
        Bool.false_eq_true,ite_false]
    · rw [BitVec.xor_assoc]
    · rw [BitVec.xor_assoc,BitVec.xor_assoc,BitVec.xor_comm (c.zeroExtend 128 <<< n)]
    · rw [BitVec.xor_assoc,BitVec.xor_comm (c.zeroExtend 128 <<< n),
        BitVec.xor_assoc (part n b c),BitVec.xor_self,BitVec.xor_zero]
theorem raw_xor (a b c:Word) :
    rawMul (a ^^^ b) c=rawMul a c ^^^ rawMul b c:=by
  change (part 64 (a ^^^ b) c).setWidth 64 =
    (part 64 a c).setWidth 64 ^^^ (part 64 b c).setWidth 64
  rw [part_xor,BitVec.setWidth_xor]
theorem shr_xor (a b:Word) (n:Nat):(a ^^^ b) >>> n=(a >>> n) ^^^ (b >>> n):=by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_shiftRight,Nat.testBit_xor]
theorem reduce_xor (a b:Word):reduce32 (a ^^^ b)=reduce32 a ^^^ reduce32 b:=by
  rw [reduce32,shr_xor,raw_xor,shr_xor,raw_xor,reduce32,reduce32]
  rw [BitVec.xor_assoc,BitVec.xor_assoc,← BitVec.xor_assoc b,BitVec.xor_comm b,BitVec.xor_assoc]
private theorem zero_reduce : reduce32 0=0:=by
  have h:=reduce_xor 0 0
  rw [BitVec.xor_self,BitVec.xor_self] at h
  exact h
private theorem unitRed : ∀ i:Fin 63,(reduce32 (toWord (2^i.val))).toNat < 2^32:=by
  intro i
  by_cases hi:i.val < 31
  · have hs:2^i.val < (2:Nat)^31:=Nat.pow_lt_pow_right (by decide) hi
    have h64:2^i.val < (2:Nat)^64:=hs.trans (by decide)
    have hz:toWord (2^i.val) >>> 31=(0:Word):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,toNat_toWord h64,Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hs
    have h0:rawMul (rawMul 0 0x1d5971e68 >>> 33) 0x1a7bf2cb9=0:=by
      have h:=zero_reduce
      rw [reduce32,show ∀ w:Word,0 ^^^ w=w from fun _ => BitVec.zero_xor] at h
      exact h
    rw [reduce32,hz,h0,show ∀ w:Word,w ^^^ 0=w from fun _ => BitVec.xor_zero,toNat_toWord h64]
    exact hs.trans (by decide)

  · let calcMul (a b n:Nat) := Nat.rec (motive:=fun _ => Nat) 0
      (fun i acc => if a.testBit i then acc ^^^ (2^i*b) else acc) n
    have step (a b:Word) (n:Nat) (hn:n≤64) :
        (part n a b).toNat=calcMul a.toNat b.toNat n:=by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [part_succ]
        change _=if a.toNat.testBit n then
          calcMul a.toNat b.toNat n ^^^ (2^n*b.toNat) else calcMul a.toNat b.toNat n
        split
        · rw [BitVec.toNat_xor,nat_shift b hn,ih (Nat.le_of_succ_le hn)]
        · exact ih (Nat.le_of_succ_le hn)
    have mul (a b:Word) :
        (rawMul a b).toNat=calcMul a.toNat b.toNat 64 % 2^64:=by
      change ((part 64 a b).setWidth 64).toNat=_
      rw [BitVec.toNat_setWidth,step a b 64 le_rfl]
    have high : ∀ j:Fin 32,(reduce32 (toWord (2^(31+j.val)))).toNat < 2^32:=by
      simp only [reduce32,BitVec.toNat_xor,mul,BitVec.toNat_ushiftRight]
      unfold calcMul
      decide +kernel
    have hh:=high ⟨i.val-31,by omega⟩
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using hh
private def lower (a:Word) (n:Nat):=toWord (a.toNat % 2^n)
private theorem lower_succ (a:Word) {n:Nat} (hn:n < 63) :
    lower a (n+1)=lower a n ^^^ if a.toNat.testBit n then toWord (2^n) else 0:=by
  have h:2^n < (2:Nat)^64:=Nat.pow_lt_pow_right (by decide) (by omega)
  have hg:2^(n+1) < (2:Nat)^64:=Nat.pow_lt_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [lower,lower,BitVec.toNat_xor,
    toNat_toWord ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans hg),
    toNat_toWord ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans h)]
  apply Nat.eq_of_testBit_eq
  intro i
  split <;> rename_i hh <;>
    simp only [toNat_toWord h,Nat.testBit_mod_two_pow,Nat.testBit_xor,
      Nat.testBit_two_pow]
  all_goals
    by_cases hi:i=n
    · subst i; simp [hh]
    · simp [show i < n+1↔i<n by omega,Ne.symm hi]
theorem reduced_bound {a:Word} (ha:a.toNat < 2^63):(reduce32 a).toNat < 2^32:=by
  have hz:(reduce32 0).toNat < 2^32:=by rw [zero_reduce];decide
  have aux : ∀ n≤63,(reduce32 (lower a n)).toNat < 2^32:=by
    intro n hn
    induction n with
    | zero => change (reduce32 (toWord (a.toNat % 1))).toNat < 2^32; rw [Nat.mod_one]; exact hz
    | succ n ih =>
      rw [lower_succ _ hn,reduce_xor,BitVec.toNat_xor]
      apply Nat.xor_lt_two_pow (ih (by omega))
      split
      · exact unitRed ⟨n,hn⟩
      · exact hz
  have h:lower a 63=a:=by
    apply BitVec.eq_of_toNat_eq
    rw [lower,Nat.mod_eq_of_lt ha,toNat_toWord a.isLt]
  exact h ▸ aux 63 le_rfl
noncomputable section
def eval32 (a:Word):=word generator a.toNat
theorem eval32_xor (a b:Word):eval32 (a ^^^ b)=eval32 a + eval32 b:=by
  rw [eval32,eval32,eval32,BitVec.toNat_xor,word_xor]
theorem wordGen (d a:Nat) (ha:a < 2^d) :
    word generator a = ∑ i:Fin d,if a.testBit i.val then generator^i.val else 0:=by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at ha
    simp [show a=0 by omega,word_zero]
  | succ d ih =>
    have h:a >>> 1 < 2^d:=by
      rw [Nat.shiftRight_eq_div_pow,pow_one,Nat.div_lt_iff_lt_mul (by decide)]
      rwa [pow_succ] at ha
    rw [word_step,ih _ h,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,Nat.testBit_shiftRight,pow_succ',mul_ite,mul_zero,
      Nat.add_comm 1]
private theorem shift (a n:Nat):word generator (2^n*a)=generator^n * word generator a:=by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,word_shift,ih,pow_succ',mul_assoc]
private theorem part_eval {n:Nat} (hn:n≤64) (a b:Word) :
    word generator (part n a b).toNat =
      (∑ i:Fin n,if a.toNat.testBit i.val then generator^i.val else 0) * eval32 b:=by
  induction n with
  | zero => simp [part,word_zero]
  | succ n ih =>
    rw [part_succ,Fin.sum_univ_castSucc,add_mul]
    simp only [Fin.val_castSucc,Fin.val_last]
    split
    · rw [BitVec.toNat_xor,nat_shift b hn,word_xor,shift,ih (by omega),eval32]
    · rw [ih (by omega),zero_mul,add_zero]
theorem clmul_eval (a b:Word) :
    word generator (clmul a b).toNat=eval32 a * eval32 b :=
  (part_eval (le_refl 64) a b).trans (by rw [← wordGen 64 a.toNat a.isLt]; rfl)
theorem clmul_degree {a b:Word} {u v:Nat} (ha:a.toNat < 2^u) (hb:b.toNat < 2^v) :
    (clmul a b).toNat < 2^(u+v-1):=by
  suffices h : ∀ n≤64,(part n a b).toNat < 2^(u+v-1) from h 64 le_rfl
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
theorem raw_degree {a b:Word} {u v:Nat} (ha:a.toNat < 2^u) (hb:b.toNat < 2^v)
    (hu:u+v≤65) :
    (rawMul a b).toNat < 2^(u+v-1)∧eval32 (rawMul a b)=eval32 a * eval32 b:=by
  have h:=clmul_degree ha hb
  have h64:=h.trans_le (Nat.pow_le_pow_right (by decide:0 < (2:Nat))
    (by omega:u+v-1≤64))
  have hm:(rawMul a b).toNat=(clmul a b).toNat:=by
    rw [rawMul,XOp.eval,BitVec.toNat_setWidth,Nat.mod_eq_of_lt h64]
  exact ⟨hm.symm ▸ h,by rw [eval32,hm,clmul_eval]⟩
private def substitute:Nat→Nat→Nat
  | 0,_ => 0
  | n+1,a => (if a.testBit 0 then 1 else 0) ^^^
    product 64 (substitute n (a >>> 1)) 0xb8c446ceee050a0a
private theorem substitute_sound (n a:Nat) (ha:a < 2^n) :
    word generator a=word x (substitute n a):=by
  induction n generalizing a with
  | zero =>
    rw [pow_zero] at ha
    rw [show a=0 by omega,substitute,word_zero,word_zero]
  | succ n ih =>
    have hh:a >>> 1 < 2^n:=by
      rw [Nat.shiftRight_eq_div_pow,pow_one,Nat.div_lt_iff_lt_mul (by decide)]
      rwa [pow_succ] at ha
    rw [word_step,substitute,word_xor,word_mul modulus_zero _ _ _ (by decide),
      ih _ hh,← generator_word,mul_comm]
    split <;> simp only [word_zero,word_one]
theorem generator_polynomial:eval32 0x1a7bf2cb9=0:=by
  change word generator 0x1a7bf2cb9=0
  rw [substitute_sound 33 _ (by decide),
    show substitute 33 0x1a7bf2cb9=0 by decide +kernel,word_zero]
theorem reduce_value (a:Word):eval32 (reduce32 a)=eval32 a:=by
  have h (z:Word):(z >>> 33).toNat < 2^31:=by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have:=z.isLt
    omega
  rw [reduce32,eval32_xor,(raw_degree (h _) (show (0x1a7bf2cb9:Word).toNat < 2^33 by decide)
    (by decide)).2,generator_polynomial,mul_zero,add_zero]
theorem mul_correct {a b:Word} (ha:a.toNat < 2^32) (hb:b.toNat < 2^32) :
    (reduce32 (rawMul a b)).toNat < 2^32 ∧
    eval32 (reduce32 (rawMul a b))=eval32 a * eval32 b:=by
  obtain ⟨hw,hm⟩:=raw_degree ha hb (by decide)
  exact ⟨reduced_bound hw,(reduce_value _).trans hm⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderF32
section SourceHybridDecoderDot
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Quad.Tasks.Inner.Physical Quad.Tasks.OuterSetup.Geometry.EC Binary
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
def term (M:Mem) (j i:Nat):=rawMul (rd M (Areg i)) (rd M (Breg i j))
def accum (M:Mem) (j:Nat):Nat→Word
  | 0 => term M j 0
  | i+1 => accum M j i ^^^ term M j (i+1)
variable {M:Mem} {s:St} {j n d:Nat}
theorem tail_frame {i:Nat} (hi:i≠d) (ht:i≠19) :
    rd (runPrims (tailDot d j n) M) i=rd M i :=
  rd_runPrims_of_not_writes (fun p hp => by have:=tail_dst d j n p hp; omega) M
theorem tail_run (hm:22≤M.size) (hd:d=18∨d=21) :
    rd (runPrims (tailDot d j n) M) d=accum M j n:=by
  induction n with
  | zero =>
    simp only [tailDot,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by omega:d < M.size)]
    rfl
  | succ n ih =>
    rw [tailDot,runPrims_append]
    have ha:Areg (n+1)≠d∧Areg (n+1)≠19:=by unfold Areg; omega
    have hb:Breg (n+1) j≠d∧Breg (n+1) j≠19:=by unfold Breg; omega
    simp only [runPrims_cons,runPrims_nil,Prim.run]
    simp (disch:=first | decide | ((try simp only [size_set,size_runPrims]); omega))
      only [rd_set_self,rd_set_ne,tail_frame ha.1 ha.2,tail_frame hb.1 hb.2,ih]
    rfl
def Prepared (M:Mem):Prop :=
  22≤M.size∧rd M 12=31∧rd M 13=33∧rd M 14=0x1a7bf2cb9∧rd M 15=0x1d5971e68
theorem after_tail (h:Prepared M) (hd:d=18∨d=21) :
    Prepared (runPrims (tailDot d j n) M):=by
  unfold Prepared
  simp (disch:=omega) only [size_runPrims,tail_frame]
  exact h
theorem reduce_run (h:Prepared M) (hd:d=18∨d=21) :
    rd (runPrims (reduction d) M) d=reduce32 (rd M d):=by
  obtain ⟨hm,h12,h13,h14,h15⟩:=h
  simp only [reduction,runPrims_cons,runPrims_nil,Prim.run]
  simp (disch:=first | decide | ((try simp only [size_set]); omega))
    only [rd_set_self,rd_set_ne,h12,h13,h14,h15]
  rfl
attribute [local irreducible] tailDot
theorem dot_run (I:Array Word) (h:Prepared s.M) (hd:d=18∨d=21) :
    rd (semXIR I (dot d j) s).M d=reduce32 (accum s.M j 63):=by
  rw [dot,semXIR]
  rw [runPrims_append,reduce_run (after_tail h hd) hd,tail_run h.1 hd]
noncomputable section
def Fits (M:Mem) (j n:Nat):Prop := ∀ i≤n,
  (rd M (Areg i)).toNat < 2^32∧(rd M (Breg i j)).toNat < 2^32
theorem accum_correct (h:Fits M j n) :
    (accum M j n).toNat < 2^63 ∧
    eval32 (accum M j n) =
      ∑ i:Fin (n+1),eval32 (rd M (Areg i.val)) * eval32 (rd M (Breg i.val j)):=by
  induction n with
  | zero =>
    rw [accum,term,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    exact raw_degree (u:=32) (v:=32) (a:=rd M (Areg 0)) (b:=rd M (Breg 0 j))
      (h 0 le_rfl).1 (h 0 le_rfl).2 (by decide)
  | succ n ih =>
    obtain ⟨hw,he⟩:=ih fun i hi => h i (by omega)
    obtain ⟨ht,hv⟩:=raw_degree (u:=32) (v:=32) (h (n+1) le_rfl).1 (h (n+1) le_rfl).2 (by decide)
    rw [accum,term,eval32_xor,Fin.sum_univ_castSucc,he,hv,BitVec.toNat_xor]
    exact ⟨Nat.xor_lt_two_pow hw ht,rfl⟩
theorem dot_correct (I:Array Word) (h:Prepared s.M) (hd:d=18∨d=21)
    (hf:Fits s.M j 63) :
    let out:=rd (semXIR I (dot d j) s).M d
    out.toNat < 2^32∧eval32 out =
      ∑ i:Fin 64,eval32 (rd s.M (Areg i.val)) * eval32 (rd s.M (Breg i.val j)):=by
  dsimp only
  rw [dot_run I h hd,reduce_value]
  obtain ⟨hb,hv⟩:=accum_correct hf
  exact ⟨reduced_bound hb,hv⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderDot
section SourceHybridDecoderAlgebra
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open Quad Quad.Outer Quad.Probe Quad.Compress Quad.Parity
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
abbrev Vec (H:Type) (k:Nat):=Fin k→H
variable {H:Type} [Field H] {n k c d:Nat}
structure Panel (H:Type) [Field H] (k c:Nat) where
  lower:Vec H k ≃ₗ[H] Vec H k
  upper:Vec H k ≃ₗ[H] Vec H k
  dummy:Vec H c →ₗ[H] Vec H k
  take:Vec H k →ₗ[H] Vec H c
  held:Vec H k →ₗ[H] Vec H c
  pivot:Vec H c ≃ₗ[H] Vec H c
  inserts : ∀ a,take (dummy a)=a
  pivot_eq : ∀ a,held (upper.symm (lower.symm (dummy a)))=pivot a
namespace Panel
variable (P:Panel H k c)
def top:=P.upper.trans P.lower
def keep (y:Vec H k):=y - P.dummy (P.take y)
def directions (a:Vec H c):=P.top.symm (P.dummy a)
def base (x:Vec H k):=P.keep (P.top x) + P.dummy (P.held x)
def solution (y:Vec H k) :=
  let trial:=P.top.symm (P.keep y)
  trial + P.directions (P.pivot.symm (P.take y - P.held trial))
theorem keep_add (x:Vec H k) (a:Vec H c):P.keep (x + P.dummy a)=P.keep x:=by
  rw [keep,map_add,P.inserts,map_add,add_sub_add_right_eq_sub,keep]
theorem keep_take (x:Vec H k):P.take (P.keep x)=0:=by
  rw [keep,map_sub,P.inserts,sub_self]
theorem keep_keep (x:Vec H k):P.keep (P.keep x)=P.keep x:=by
  change P.keep x - P.dummy (P.take (P.keep x))=_
  rw [P.keep_take,map_zero,sub_zero]
theorem held_dir (a:Vec H c):P.held (P.directions a)=P.pivot a :=
  P.pivot_eq a
theorem base_solution (y:Vec H k):P.base (P.solution y)=y:=by
  let x:=P.top.symm (P.keep y)
  let a:=P.pivot.symm (P.take y-P.held x)
  have hw:P.top (x+P.directions a)=P.keep y + P.dummy a:=by
    rw [map_add,directions,LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.apply_symm_apply]
  have hc:P.held (x+P.directions a)=P.take y:=by
    rw [map_add,P.held_dir]
    dsimp only [a]
    rw [LinearEquiv.apply_symm_apply,add_sub_cancel]
  change P.keep (P.top (x+P.directions a)) + P.dummy (P.held (x+P.directions a))=y
  rw [hw,hc,P.keep_add,P.keep_keep,keep,sub_add_cancel]
theorem solution_base (x:Vec H k):P.solution (P.base x)=x:=by
  let a:=P.take (P.top x)
  have hk:P.top.symm (P.keep (P.base x))=x - P.directions a:=by
    rw [base,P.keep_add,P.keep_keep,keep,map_sub,LinearEquiv.symm_apply_apply]
    rfl
  have ht:P.take (P.base x)=P.held x:=by
    rw [base,map_add,P.keep_take,P.inserts,zero_add]
  unfold solution
  dsimp only
  rw [hk,ht,map_sub P.held,P.held_dir,sub_sub_cancel,LinearEquiv.symm_apply_apply,sub_add_cancel]
def inverse:Vec H k →ₗ[H] Vec H k where
  toFun:=P.solution
  map_add' a b:=by
    apply (Function.LeftInverse.injective P.solution_base)
    rw [P.base_solution]
    simp only [base,keep,map_add]
    have ha:=P.base_solution a
    have hb:=P.base_solution b
    unfold base keep at ha hb
    rw [add_sub_add_comm,add_add_add_comm,ha,hb]
  map_smul' a b:=by
    apply (Function.LeftInverse.injective P.solution_base)
    rw [P.base_solution]
    have hb:=P.base_solution b
    simp only [base,keep,map_smul] at hb ⊢
    simp only [RingHom.id_apply,← smul_sub,← smul_add,hb]
def plan (E:Vec H k →ₗ[H] Vec H n) (row:Fin k→Fin n)
    (slot:(Fin d→Bool)→Option (Fin n)) (hrow : ∀ x i,E x (row i)=P.base x i)
    (cover : ∀ j,(∃ i,row i=j) ∨ ∃ b,slot b=some j) :
    Plan H k n d where
  enc:=E
  row:=row
  inv:=P.inverse
  left:=fun x => by
    change P.solution _=_
    rw [show (fun i => E x (row i))=P.base x from funext (hrow x),solution_base]
  right:=fun y i => by
    rw [hrow]
    exact congrFun (P.base_solution y) i
  slot:=slot
  covers:=cover
end Panel
theorem parity_unique (P:Plan H k n d) {D D':Fin n→Col H 12}
    (h : ∀ x,syn D (P.enc x)=0) (h' : ∀ x,syn D' (P.enc x)=0)
    (hoff : ∀ j,(∀ i,P.row i≠j)→D j=D' j) :
    ∀ y,syn D y=syn D' y:=by
  intro y
  let z:=P.enc (Quad.Parity.unpack P y)
  have hz:syn D z=0:=h _
  have hz':syn D' z=0:=h' _
  funext i
  have eq:syn D (y-z) i=syn D' (y-z) i:=by
    unfold syn
    apply Finset.sum_congr rfl
    intro j _
    by_cases ha : ∀ k,P.row k≠j
    · rw [hoff _ ha]
    · push Not at ha
      obtain ⟨r,rfl⟩:=ha
      have he:z (P.row r)=y (P.row r):=P.right _ r
      simp [he]
  have hze:=congrFun hz i
  have hze':=congrFun hz' i
  simp only [syn,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Pi.zero_apply] at eq hze hze'
  simpa only [syn,hze,hze',sub_zero] using eq
end
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderAlgebra
section SourceHybridDecoderWorker
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
def readB:=serial Brow 64
theorem readB_fixed:Fixed readB 8577 0 8577 :=
  (serial_kernel (a:=133) (b:=133) (n:=64) (f:=Brow) (fun j _ =>
    unpackRow_kernel (src:=7) (base:=Breg j 0) (stride:=10) (count:=16)
        (by decide) (by decide) (by unfold Breg; omega) (by unfold Breg; omega))).toFixed
theorem pre_fixed:Fixed pre 11 0 11:=(primitive _ (by simp [Prim.dst])).toFixed
def rows (n:Nat):=XIR.loopK 199 23 (toWord n) row
theorem rows_fixed {n:Nat} (h:n < 2^64) :
    Fixed (rows n) (8+n*8958) 0 8982:=by
  refine ⟨⟨by decide,by decide,row_kernel.clear _ (by decide) (by decide),row_kernel.wf⟩,
    fun I k _ _ _ => row_kernel.loops I k _,?_,?_,?_⟩
  · intro k; rw [rows,cost,toNat_toWord h,row_kernel.cost_eq]
  · intro k; rw [rows,outs,row_kernel.outs_eq,Nat.mul_zero]
  · rw [rows,sizeIR,row_kernel.size_eq]
def startup:XIR := .seq pre (.seq readB (rows 12))
def worker:=XIR.ite 24 startup (rows 13)
theorem worker_fixed:Fixed worker 116463 0 26555:=by
  have hf:Fixed startup 116094 0 17572 :=
    pre_fixed.seq (readB_fixed.seq (rows_fixed (by decide)))
  have hr:Fixed (rows 13) 116462 0 8982:=rows_fixed (by decide)
  refine ⟨⟨hf.wf,hr.wf⟩,?_,?_,?_,?_⟩
  · intro I t s; rw [worker,BoundsOk]; split
    · exact hr.loops I t s
    · exact hf.loops I t s
  · intro t; rw [worker,cost,hf.cost_eq,hr.cost_eq]; rfl
  · intro t; rw [worker,outs,hf.outs_eq,hr.outs_eq]; rfl
  · rw [worker,sizeIR,hf.size_eq,hr.size_eq]
def beginStrip:XIR := .blk [.const 23 12,.const 24 1]
def continueStrip (r:Nat):XIR := .blk [.const 23 (toWord r),.const 24 0]
def strip:XIR := .seq beginStrip (.seq worker (.seq (continueStrip 13)
    (.seq worker (.seq worker (.seq worker worker)))))
theorem strip_fixed:Fixed strip 582327 0 132787:=by
  have hb:Fixed beginStrip 3 0 3:=(primitive _ (by simp [Prim.dst])).toFixed
  have hc:Fixed (continueStrip 13) 3 0 3:=(primitive _ (by simp [Prim.dst])).toFixed
  exact hb.seq (worker_fixed.seq (hc.seq
    (worker_fixed.seq (worker_fixed.seq (worker_fixed.seq worker_fixed)))))
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderWorker
section SourceHybridDecoderDSL
namespace Lvm6.Hybrid.Decoder.Walk.Dense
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
  | .worker => Dense.worker
  | .load d a => .load d a
  | .store a b => .store a b
  | .block ps => .blk ps
  | .seq p q => .seq p.ir q.ir
  | .branch i p q => .ite i p.ir q.ir
  | .repeatK c n k p => .loopK c n (toWord k) p.ir
def fuel:Op→Nat
  | .worker => 116463
  | .load .. => 1
  | .store .. => 4
  | .block ps => blkSteps ps.length
  | .seq p q => p.fuel + q.fuel + 1
  | .branch _ p q => max p.fuel q.fuel + 1
  | .repeatK _ _ k p => 8 + k*(p.fuel+3)
def size:Op→Nat
  | .worker => 26555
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
theorem worker_clear (i:Nat) (hi:200≤ i) (hj:i≤229) : ¬ Writes Dense.worker i:=by
  have h:Kernel readB 8577 8577 :=
    serial_kernel (a:=133) (b:=133) (n:=64) (f:=Brow) (fun j _ =>
      unpackRow_kernel (src:=7) (base:=Breg j 0) (stride:=10) (count:=16)
        (by decide) (by decide) (by unfold Breg; omega) (by unfold Breg; omega))
  have hp:Kernel pre 11 11:=primitive _ (by simp [Prim.dst])
  have hb:=h.clear i (by omega) hj
  have hr:=row_kernel.clear i (by omega) hj
  have hpre:=hp.clear i (by omega) hj
  simp only [Dense.worker,startup,rows,Writes,cTmp]
  simp only [hpre,hb,hr,show i≠199 by omega,show i≠4 by omega,false_or,not_false_eq_true]
structure Verified (p:Op) (base:Nat) extends Fixed p.ir p.fuel 0 p.size where
  clear : ∀ i,200≤ i→i < base → ¬ Writes p.ir i
theorem verify {p:Op} {base:Nat} (ha:200≤base) (hb:base≤230)
    (hc:p.check base):Verified p base:=by
  induction p generalizing base with
  | worker =>
    exact ⟨worker_fixed,fun i hi hj => worker_clear i hi (by omega)⟩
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
private theorem checked_fixed (p:Op) {f z:Nat}
    (h:p.check 200=true ∧ p.fuel=f ∧ p.size=z) : Fixed p.ir f 0 z:=by
  rw [← h.2.1,← h.2.2]
  exact valid h.1
end Op
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderDSL
section SourceHybridDecoderSolve
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Solve
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
def z0:Op := .seq (.store 6027 6080) (.block [.op .add 6080 6080 3006,.op .add 6027 6027 3006,.op .sub 6085 6085 3006])
def z1:Op := .seq (.block [.op .add 6326 6326 3006]) (.seq (.store 6326 3015) (.block [.op .sub 6321 6321 3006]))
def z2:Op := .seq (.seq (.block [.op .add 6326 6328 5237]) (.seq (.load 6327 6326) (.block [.op .and 6327 6327 3017]))) (.seq (.seq (.store 6326 6327) (.block [.const 6321 10])) (.seq (.repeatK 202 6321 10 z1) (.block [.op .add 6328 6328 6116,.op .sub 6330 6330 3006])))
def z3:Op := .seq (.store 6322 3015) (.block [.op .add 6322 6322 3006,.op .sub 6323 6323 3006])
def z4:Op := .seq (.seq (.block [.op .xor 5000 5001 3015,.const 6012 2,.op .add 5004 5000 5209]) (.store 5004 3015)) (.seq (.block [.op .add 5004 5004 3006]) (.store 5004 3015))
def z5:Op := .block [.op .xor 6017 6017 3015]
def z6:Op := .block [.const 5086 1,.op .mul 5080 5070 5008,.op .add 5080 5080 5071,.op .add 5080 5080 5035,.op .sub 5083 5008 5232,.op .mul 5081 5070 5008,.op .add 5081 5081 5071,.op .add 5081 5081 5038,.op .sub 5084 5008 5232,.op .mul 5082 5070 5015,.op .add 5082 5082 5071,.op .add 5082 5082 5012,.op .sub 5085 5015 5232,.const 5093 1,.op .mul 5087 5070 6072,.op .add 5087 5087 5071,.op .add 5087 5087 5039,.op .sub 5090 6072 5232,.op .mul 5088 5070 6072,.op .add 5088 5088 5071,.op .add 5088 5088 5042,.op .sub 5091 6072 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5020,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6068,.op .add 5094 5094 5071,.op .add 5094 5094 5043,.op .sub 5097 6068 5232,.op .mul 5095 5070 6068,.op .add 5095 5095 5071,.op .add 5095 5095 5046,.op .sub 5098 6068 5232,.op .mul 5096 5070 6068,.op .add 5096 5096 5071,.op .add 5096 5096 5046,.op .sub 5099 6068 5232,.op .xor 5110 5012 3015,.op .xor 5111 5020 3015,.op .xor 5112 5043 3015,.op .xor 5113 5015 3015,.op .xor 5114 5015 3015,.op .xor 5115 6068 3015]
def z7:Op := .block [.const 5086 1,.op .mul 5080 5070 6068,.op .add 5080 5080 5071,.op .add 5080 5080 5043,.op .sub 5083 6068 5232,.op .mul 5081 5070 6068,.op .add 5081 5081 5071,.op .add 5081 5081 5046,.op .sub 5084 6068 5232,.op .mul 5082 5070 6068,.op .add 5082 5082 5071,.op .add 5082 5082 5046,.op .sub 5085 6068 5232,.const 5093 1,.op .mul 5087 5070 5008,.op .add 5087 5087 5071,.op .add 5087 5087 5037,.op .sub 5090 5008 5232,.op .mul 5088 5070 5008,.op .add 5088 5088 5071,.op .add 5088 5088 5038,.op .sub 5091 5008 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5012,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6068,.op .add 5094 5094 5071,.op .add 5094 5094 6325,.op .sub 5097 6068 5232,.op .mul 5095 5070 6068,.op .add 5095 5095 5071,.op .add 5095 5095 5046,.op .sub 5098 6068 5232,.op .mul 5096 5070 6068,.op .add 5096 5096 5071,.op .add 5096 5096 5046,.op .sub 5099 6068 5232,.op .xor 5110 5012 3015,.op .xor 5111 5039 3015,.op .xor 5112 6325 3015,.op .xor 5113 5015 3015,.op .xor 5114 6072 3015,.op .xor 5115 6068 3015]
def z8:Op := .block [.const 5086 1,.op .mul 5080 5070 6068,.op .add 5080 5080 5071,.op .add 5080 5080 6325,.op .sub 5083 6068 5232,.op .mul 5081 5070 6068,.op .add 5081 5081 5071,.op .add 5081 5081 5046,.op .sub 5084 6068 5232,.op .mul 5082 5070 6068,.op .add 5082 5082 5071,.op .add 5082 5082 5046,.op .sub 5085 6068 5232,.const 5093 1,.op .mul 5087 5070 6072,.op .add 5087 5087 5071,.op .add 5087 5087 5040,.op .sub 5090 6072 5232,.op .mul 5088 5070 6072,.op .add 5088 5088 5071,.op .add 5088 5088 5042,.op .sub 5091 6072 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5020,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6068,.op .add 5094 5094 5071,.op .add 5094 5094 5044,.op .sub 5097 6068 5232,.op .mul 5095 5070 6068,.op .add 5095 5095 5071,.op .add 5095 5095 5046,.op .sub 5098 6068 5232,.op .mul 5096 5070 6068,.op .add 5096 5096 5071,.op .add 5096 5096 5046,.op .sub 5099 6068 5232,.op .xor 5110 5035 3015,.op .xor 5111 5020 3015,.op .xor 5112 5044 3015,.op .xor 5113 5008 3015,.op .xor 5114 5015 3015,.op .xor 5115 6068 3015]
def z9:Op := .block [.const 5086 1,.op .mul 5080 5070 6068,.op .add 5080 5080 5071,.op .add 5080 5080 5044,.op .sub 5083 6068 5232,.op .mul 5081 5070 6068,.op .add 5081 5081 5071,.op .add 5081 5081 5046,.op .sub 5084 6068 5232,.op .mul 5082 5070 6068,.op .add 5082 5082 5071,.op .add 5082 5082 5046,.op .sub 5085 6068 5232,.const 5093 1,.op .mul 5087 5070 6072,.op .add 5087 5087 5071,.op .add 5087 5087 5041,.op .sub 5090 6072 5232,.op .mul 5088 5070 6072,.op .add 5088 5088 5071,.op .add 5088 5088 5039,.op .sub 5091 6072 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5020,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6068,.op .add 5094 5094 5071,.op .add 5094 5094 5043,.op .sub 5097 6068 5232,.op .mul 5095 5070 6068,.op .add 5095 5095 5071,.op .add 5095 5095 6325,.op .sub 5098 6068 5232,.op .mul 5096 5070 6068,.op .add 5096 5096 5071,.op .add 5096 5096 6325,.op .sub 5099 6068 5232,.op .xor 5110 5038 3015,.op .xor 5111 5020 3015,.op .xor 5112 5043 3015,.op .xor 5113 5008 3015,.op .xor 5114 5015 3015,.op .xor 5115 6068 3015]
def z10:Op := .block [.const 5086 1,.op .mul 5080 5070 6068,.op .add 5080 5080 5071,.op .add 5080 5080 5043,.op .sub 5083 6068 5232,.op .mul 5081 5070 6068,.op .add 5081 5081 5071,.op .add 5081 5081 6325,.op .sub 5084 6068 5232,.op .mul 5082 5070 6068,.op .add 5082 5082 5071,.op .add 5082 5082 6325,.op .sub 5085 6068 5232,.const 5093 1,.op .mul 5087 5070 5008,.op .add 5087 5087 5071,.op .add 5087 5087 5035,.op .sub 5090 5008 5232,.op .mul 5088 5070 5008,.op .add 5088 5088 5071,.op .add 5088 5088 5036,.op .sub 5091 5008 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5012,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6068,.op .add 5094 5094 5071,.op .add 5094 5094 5043,.op .sub 5097 6068 5232,.op .mul 5095 5070 6068,.op .add 5095 5095 5071,.op .add 5095 5095 5044,.op .sub 5098 6068 5232,.op .mul 5096 5070 6068,.op .add 5096 5096 5071,.op .add 5096 5096 5044,.op .sub 5099 6068 5232,.op .xor 5110 5012 3015,.op .xor 5111 5042 3015,.op .xor 5112 5043 3015,.op .xor 5113 5015 3015,.op .xor 5114 6072 3015,.op .xor 5115 6068 3015]
def z11:Op := .block [.const 5086 1,.op .mul 5080 5070 6068,.op .add 5080 5080 5071,.op .add 5080 5080 5043,.op .sub 5083 6068 5232,.op .mul 5081 5070 6068,.op .add 5081 5081 5071,.op .add 5081 5081 5044,.op .sub 5084 6068 5232,.op .mul 5082 5070 6068,.op .add 5082 5082 5071,.op .add 5082 5082 5044,.op .sub 5085 6068 5232,.const 5093 1,.op .mul 5087 5070 5008,.op .add 5087 5087 5071,.op .add 5087 5087 5037,.op .sub 5090 5008 5232,.op .mul 5088 5070 5008,.op .add 5088 5088 5071,.op .add 5088 5088 5035,.op .sub 5091 5008 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5012,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6072,.op .add 5094 5094 5071,.op .add 5094 5094 5039,.op .sub 5097 6072 5232,.op .mul 5095 5070 6072,.op .add 5095 5095 5071,.op .add 5095 5095 5040,.op .sub 5098 6072 5232,.op .mul 5096 5070 5015,.op .add 5096 5096 5071,.op .add 5096 5096 5020,.op .sub 5099 5015 5232,.op .xor 5110 5012 3015,.op .xor 5111 5020 3015,.op .xor 5112 5046 3015,.op .xor 5113 5015 3015,.op .xor 5114 5015 3015,.op .xor 5115 6068 3015]
def z12:Op := .block [.const 5086 1,.op .mul 5080 5070 5008,.op .add 5080 5080 5071,.op .add 5080 5080 5036,.op .sub 5083 5008 5232,.op .mul 5081 5070 5008,.op .add 5081 5081 5071,.op .add 5081 5081 5038,.op .sub 5084 5008 5232,.op .mul 5082 5070 5015,.op .add 5082 5082 5071,.op .add 5082 5082 5012,.op .sub 5085 5015 5232,.const 5093 1,.op .mul 5087 5070 6072,.op .add 5087 5087 5071,.op .add 5087 5087 5041,.op .sub 5090 6072 5232,.op .mul 5088 5070 6072,.op .add 5088 5088 5071,.op .add 5088 5088 5042,.op .sub 5091 6072 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5020,.op .sub 5092 5015 5232,.const 5100 0,.op .xor 5110 5012 3015,.op .xor 5111 5020 3015,.op .xor 5112 5043 3015,.op .xor 5113 5015 3015,.op .xor 5114 5015 3015,.op .xor 5115 6068 3015]
def z13:Op := .seq (.block [.op .eq 5003 5013 5205]) (.branch 5003 z11 z12)
def z14:Op := .seq (.block [.op .eq 5003 5013 5204]) (.branch 5003 z10 z13)
def z15:Op := .seq (.block [.op .eq 5003 5013 5203]) (.branch 5003 z9 z14)
def z16:Op := .seq (.block [.op .eq 5003 5013 5202]) (.branch 5003 z8 z15)
def z17:Op := .seq (.block [.op .eq 5003 5013 5201]) (.branch 5003 z7 z16)
def z18:Op := .seq (.seq (.load 6069 5080) (.load 5031 5081)) (.seq (.block [.op .xor 6069 6069 5031]) (.seq (.store 5082 6069) (.block [.op .add 5080 5080 3006,.op .add 5081 5081 3006,.op .add 5082 5082 3006])))
def z19:Op := .seq (.seq (.seq (.seq (.seq (z18) (z18)) (.seq (z18) (z18))) (.seq (.seq (z18) (z18)) (.seq (z18) (z18)))) (.seq (.seq (.seq (z18) (z18)) (.seq (z18) (z18))) (.seq (.seq (z18) (z18)) (.seq (z18) (z18))))) (.seq (.seq (.seq (.seq (z18) (z18)) (.seq (z18) (z18))) (.seq (.seq (z18) (z18)) (.seq (z18) (z18)))) (.seq (.seq (.seq (z18) (z18)) (.seq (z18) (z18))) (.seq (.seq (z18) (z18)) (.seq (z18) (.seq (z18) (.block [.op .add 5080 5080 5083,.op .add 5081 5081 5084,.op .add 5082 5082 5085]))))))
def z20:Op := .repeatK 201 5264 64 z19
def z21:Op := .seq (.seq (.load 6069 5087) (.load 5031 5088)) (.seq (.block [.op .xor 6069 6069 5031]) (.seq (.store 5089 6069) (.block [.op .add 5087 5087 3006,.op .add 5088 5088 3006,.op .add 5089 5089 3006])))
def z22:Op := .seq (.seq (.seq (.seq (.seq (z21) (z21)) (.seq (z21) (z21))) (.seq (.seq (z21) (z21)) (.seq (z21) (z21)))) (.seq (.seq (.seq (z21) (z21)) (.seq (z21) (z21))) (.seq (.seq (z21) (z21)) (.seq (z21) (z21))))) (.seq (.seq (.seq (.seq (z21) (z21)) (.seq (z21) (z21))) (.seq (.seq (z21) (z21)) (.seq (z21) (z21)))) (.seq (.seq (.seq (z21) (z21)) (.seq (z21) (z21))) (.seq (.seq (z21) (z21)) (.seq (z21) (.seq (z21) (.block [.op .add 5087 5087 5090,.op .add 5088 5088 5091,.op .add 5089 5089 5092]))))))
def z23:Op := .repeatK 201 5264 64 z22
def z24:Op := .seq (.seq (.load 6069 5094) (.load 5031 5095)) (.seq (.block [.op .xor 6069 6069 5031]) (.seq (.store 5096 6069) (.block [.op .add 5094 5094 3006,.op .add 5095 5095 3006,.op .add 5096 5096 3006])))
def z25:Op := .seq (.seq (.seq (.seq (.seq (z24) (z24)) (.seq (z24) (z24))) (.seq (.seq (z24) (z24)) (.seq (z24) (z24)))) (.seq (.seq (.seq (z24) (z24)) (.seq (z24) (z24))) (.seq (.seq (z24) (z24)) (.seq (z24) (z24))))) (.seq (.seq (.seq (.seq (z24) (z24)) (.seq (z24) (z24))) (.seq (.seq (z24) (z24)) (.seq (z24) (z24)))) (.seq (.seq (.seq (z24) (z24)) (.seq (z24) (z24))) (.seq (.seq (z24) (z24)) (.seq (z24) (.seq (z24) (.block [.op .add 5094 5094 5097,.op .add 5095 5095 5098,.op .add 5096 5096 5099]))))))
def z26:Op := .repeatK 201 5264 64 z25
def z27:Op := .block [.const 5071 0,.op .add 5070 5070 5264]
def z28:Op := .seq (.seq (.block [.op .add 5004 5000 5207,.op .add 5004 5004 3006,.op .add 5013 5013 3006]) (.seq (.store 5004 5013) (.block [.op .add 5004 5004 3006]))) (.seq (.seq (.store 5004 3015) (.block [.op .add 5004 5004 3006])) (.seq (.store 5004 3015) (.block [.op .add 5000 5000 5212])))
def z29:Op := .seq (.seq (.seq (.seq (.block [.op .eq 5003 5013 5206]) (.seq (.branch 5003 z5 z28) (.block [.op .xor 5004 5000 3015]))) (.seq (.store 5004 5110) (.seq (.block [.op .add 5004 5004 3006]) (.store 5004 5111)))) (.seq (.seq (.block [.op .add 5004 5004 3006]) (.seq (.store 5004 5112) (.block [.op .add 5004 5004 3006]))) (.seq (.store 5004 5113) (.seq (.block [.op .add 5004 5004 3006]) (.store 5004 5114))))) (.seq (.seq (.seq (.block [.op .add 5004 5004 3006]) (.seq (.store 5004 5115) (.block [.op .add 5004 5004 3006]))) (.seq (.store 5004 5014) (.seq (.block [.op .add 5004 5004 3006]) (.store 5004 5021)))) (.seq (.seq (.block [.op .add 5004 5004 3006]) (.seq (.store 5004 3015) (.block [.op .add 5004 5004 3006]))) (.seq (.seq (.store 5004 3015) (.block [.op .add 5004 5004 3006])) (.seq (.store 5004 3015) (.block [.op .add 5004 5004 3006])))))
def z30:Op := .seq (.seq (.block [.op .add 5004 5000 5209]) (.store 5004 5070)) (.seq (.block [.op .add 5004 5004 3006]) (.store 5004 5071))
def z31:Op := .seq (.seq (.seq (.block [.op .shr 5014 5011 3006,.op .shr 5015 5014 3006,.op .mul 5016 5015 5014,.op .add 5020 5012 5016,.op .add 5021 5020 5016,.op .xor 5035 5005 3015,.op .add 5036 5005 5015,.op .mul 5016 5008 5014,.op .add 5037 5005 5016,.op .add 5038 5037 5015,.op .xor 5039 5006 3015,.op .add 5040 5006 5015,.op .mul 5016 6072 5014,.op .add 5041 5006 5016,.op .add 5042 5041 5015,.op .xor 5043 5007 3015,.op .add 5044 5007 5015,.op .mul 5016 6068 5014,.op .add 6325 5007 5016,.op .add 5046 6325 5015,.op .eq 5003 5013 5200]) (.branch 5003 z6 z17)) (.seq (.branch 5086 z20 z5) (.branch 5093 z23 z5))) (.seq (.seq (.branch 5100 z26 z5) (.block [.op .add 5071 5071 5232,.op .eq 5003 5071 5015])) (.seq (.branch 5003 z27 z5) (.seq (.block [.op .eq 5003 5070 5014]) (.branch 5003 z29 z30))))
def z32:Op := .block [.op .xor 5074 5013 3015,.const 5073 0]
def z33:Op := .block [.op .sub 5074 5013 5205,.const 5073 16]
def z34:Op := .block [.op .xor 6 5005 3015,.op .add 7 5006 5073,.op .add 8 5007 5073,.op .xor 9 5008 3015,.op .xor 10 6072 3015,.op .xor 11 6068 3015,.const 23 12]
def z35:Op := .block [.const 23 13]
def z36:Op := .block [.const 23 7,.const 5075 1]
def z37:Op := .block [.const 5075 0]
def z38:Op := .seq (.block [.op .eq 5003 5013 5202]) (.branch 5003 z36 z37)
def z39:Op := .block [.op .eq 5075 5013 5209]
def z40:Op := .block [.const 6012 0]
def z41:Op := .block [.op .sub 5000 5000 5212]
def z42:Op := .seq (.block [.op .eq 5003 5000 5001]) (.branch 5003 z40 z41)
def z43:Op := .seq (.block [.op .add 5013 5013 3006,.op .add 5004 5000 5208]) (.store 5004 5013)
def z44:Op := .seq (.seq (.seq (.block [.op .ltu 5003 5013 5205]) (.branch 5003 z32 z33)) (.seq (.block [.op .eq 24 5074 3015]) (.branch 24 z34 z35))) (.seq (.seq (.block [.op .eq 5003 5011 3015]) (.branch 5003 z38 z39)) (.seq (.worker) (.branch 5075 z42 z43)))
def z45:Op := .seq (.seq (.seq (.seq (.block [.op .eq 5003 6012 3006]) (.seq (.branch 5003 z4 z5) (.block [.op .xor 5004 5000 3015]))) (.seq (.load 5005 5004) (.seq (.block [.op .add 5004 5004 3006]) (.load 5006 5004)))) (.seq (.seq (.block [.op .add 5004 5004 3006]) (.seq (.load 5007 5004) (.block [.op .add 5004 5004 3006]))) (.seq (.seq (.load 5008 5004) (.block [.op .add 5004 5004 3006])) (.seq (.load 6072 5004) (.block [.op .add 5004 5004 3006]))))) (.seq (.seq (.seq (.load 6068 5004) (.seq (.block [.op .add 5004 5004 3006]) (.load 5011 5004))) (.seq (.block [.op .add 5004 5004 3006]) (.seq (.load 5012 5004) (.block [.op .add 5004 5004 3006])))) (.seq (.seq (.load 5013 5004) (.seq (.block [.op .add 5004 5004 3006]) (.load 5070 5004))) (.seq (.seq (.block [.op .add 5004 5004 3006]) (.load 5071 5004)) (.seq (.block [.op .add 5004 5004 3006,.op .ltu 5003 5264 5011]) (.branch 5003 z31 z44)))))
def z46:Op := .block [.const 5150 5,.const 6048 0]
def z47:Op := .block [.op .sub 6033 6001 6041,.op .and 6043 6080 3006,.op .shl 6043 6043 5205,.op .mul 6046 6041 6040,.op .add 6046 6046 6000,.op .shr 6052 6041 3006,.op .add 6046 6046 6052,.op .xor 6049 6041 3015,.op .xor 6047 6046 3015,.op .xor 6048 6033 3015,.const 5150 1,.op .xor 5120 6001 3015,.op .xor 5121 6001 3015,.op .add 5122 6004 6041]
def z48:Op := .seq (.block [.op .xor 6041 6020 3015,.const 6080 0,.const 6085 64]) (.branch 6023 z46 z47)
def z49:Op := .seq (.seq (.seq (.seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)) (.seq (.block [.op .add 6010 6010 5208,.op .xor 6027 6010 3015]) (.store 6027 3006))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6020)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6021) (.block [.op .add 6027 6027 3006]))))) (.seq (.seq (.seq (.store 6027 6038) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))))
def z50:Op := .seq (.seq (.seq (.seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)) (.seq (.block [.op .mul 6034 6015 6040,.op .add 6034 6034 6000,.op .shr 6052 6020 3006,.op .add 6034 6034 6052,.op .mul 6035 6020 6040,.op .add 6035 6035 6000,.op .shr 6052 6021 3006,.op .add 6035 6035 6052,.op .mul 6036 6015 6040,.op .add 6036 6036 6000,.op .shr 6052 6021 3006,.op .add 6036 6036 6052,.op .xor 6027 5001 3015]) (.seq (.store 6027 6034) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6035) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6036) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6040))))) (.seq (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6040)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6040) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6038) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6008))) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006,.const 6012 1])))))
def z51:Op := .seq (.seq (.seq (.seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)) (.seq (.block [.op .add 6010 6010 5208,.op .xor 6027 6010 3015]) (.store 6027 3006))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6015)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6021) (.block [.op .add 6027 6027 3006]))))) (.seq (.seq (.seq (.store 6027 6038) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))))
def z52:Op := .seq (.seq (.seq (.seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)) (.seq (.block [.op .add 6010 6010 5208,.op .xor 6027 6010 3015]) (.store 6027 3006))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6020)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6016) (.block [.op .add 6027 6027 3006]))))) (.seq (.seq (.seq (.store 6027 6038) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))))
def z53:Op := .seq (.seq (.seq (.seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)) (.seq (.block [.op .mul 6034 6015 6040,.op .add 6034 6034 6000,.op .shr 6052 6020 3006,.op .add 6034 6034 6052,.op .mul 6035 6020 6040,.op .add 6035 6035 6000,.op .shr 6052 6016 3006,.op .add 6035 6035 6052,.op .mul 6036 6015 6040,.op .add 6036 6036 6000,.op .shr 6052 6016 3006,.op .add 6036 6036 6052,.op .xor 6027 5001 3015]) (.seq (.store 6027 6034) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6035) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6036) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6040))))) (.seq (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6040)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6040) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6038) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6008))) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006,.const 6012 1])))))
def z54:Op := .seq (.seq (.seq (.seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)) (.seq (.block [.op .add 6010 6010 5208,.op .xor 6027 6010 3015]) (.store 6027 3006))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6015)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6016) (.block [.op .add 6027 6027 3006]))))) (.seq (.seq (.seq (.store 6027 6038) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))))
def z55:Op := .block [.op .ltu 6011 6024 6010,.op .sub 6010 6010 5208]
def z56:Op := .seq (.block [.op .eq 6018 6019 5205]) (.branch 6018 z54 z55)
def z57:Op := .seq (.block [.op .eq 6018 6019 5204]) (.branch 6018 z53 z56)
def z58:Op := .seq (.block [.op .eq 6018 6019 5203]) (.branch 6018 z52 z57)
def z59:Op := .seq (.block [.op .eq 6018 6019 5202]) (.branch 6018 z51 z58)
def z60:Op := .seq (.block [.op .eq 6018 6019 5201]) (.branch 6018 z50 z59)
def z61:Op := .seq (.block [.op .eq 6018 6019 5200]) (.branch 6018 z49 z60)
def z62:Op := .seq (.seq (.seq (.seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)) (.seq (.block [.op .add 6010 6010 5208,.op .xor 6027 6010 3015]) (.store 6027 3015))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6020)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006]))))) (.seq (.seq (.seq (.store 6027 6038) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))))
def z63:Op := .seq (.seq (.seq (.seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)) (.seq (.block [.op .add 6010 6010 5208,.op .xor 6027 6010 3015]) (.store 6027 3006))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6020)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6015) (.block [.op .add 6027 6027 3006]))))) (.seq (.seq (.seq (.store 6027 6038) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))))
def z64:Op := .seq (.seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)) (.seq (.block [.op .add 6027 6010 5205]) (.store 6027 6015))
def z65:Op := .block [.op .shr 6028 6028 3006,.op .ltu 6018 6032 6028]
def z66:Op := .branch 6018 z65 z5
def z67:Op := .block [.op .add 6019 6019 3006]
def z68:Op := .seq (.block [.const 6030 0,.op .add 6029 6029 6028,.op .eq 6018 6029 6001]) (.branch 6018 z67 z5)
def z69:Op := .seq (.block [.const 6031 0,.op .add 6030 6030 6028,.op .eq 6018 6030 6038]) (.branch 6018 z68 z5)
def z70:Op := .seq (.seq (.seq (.seq (.block [.op .sub 6032 6001 6029,.op .xor 6028 6038 3015,.op .ltu 6018 6032 6028,.const 5157 9]) (.seq (.repeatK 201 5157 9 z66) (.block [.op .add 6013 6020 6030,.op .add 6014 6015 6031,.op .mul 6034 6029 6040,.op .add 6034 6034 6000,.op .shr 6052 6013 3006,.op .add 6034 6034 6052,.op .mul 6035 6013 6040,.op .add 6035 6035 6000,.op .shr 6052 6014 3006,.op .add 6035 6035 6052,.op .mul 6036 6029 6040,.op .add 6036 6036 6000,.op .shr 6052 6014 3006,.op .add 6036 6036 6052,.op .xor 6027 5001 3015]))) (.seq (.seq (.store 6027 6034) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6035) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.seq (.store 6027 6036) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6040) (.block [.op .add 6027 6027 3006]))) (.seq (.seq (.store 6027 6040) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6040) (.block [.op .add 6027 6027 3006]))))) (.seq (.seq (.seq (.seq (.store 6027 6028) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6008) (.block [.op .add 6027 6027 3006]))) (.seq (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006,.const 6012 1,.op .add 6031 6031 6028,.op .eq 6018 6031 6038])) (.seq (.branch 6018 z69 z5) (.block [.op .add 6027 6010 5204,.op .xor 6027 6027 3015])))) (.seq (.seq (.seq (.store 6027 6019) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6029) (.block [.op .add 6027 6027 3006]))) (.seq (.seq (.store 6027 6030) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6031) (.block [.op .add 6027 6027 3006])))))
def z71:Op := .seq (.seq (.seq (.seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)) (.seq (.block [.op .add 6010 6010 5208,.op .xor 6027 6010 3015]) (.store 6027 3015))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6015)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006]))))) (.seq (.seq (.seq (.store 6027 6038) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))))
def z72:Op := .seq (.block [.op .eq 6018 6019 5204]) (.branch 6018 z71 z55)
def z73:Op := .seq (.block [.op .eq 6018 6019 5203]) (.branch 6018 z70 z72)
def z74:Op := .seq (.block [.op .eq 6018 6019 5202]) (.branch 6018 z64 z73)
def z75:Op := .seq (.block [.op .eq 6018 6019 5201]) (.branch 6018 z63 z74)
def z76:Op := .seq (.block [.op .eq 6018 6019 5200]) (.branch 6018 z62 z75)
def z77:Op := .branch 6023 z61 z76
def z78:Op := .seq (.seq (.seq (.seq (.block [.op .xor 6027 6010 3015]) (.load 6023 6027)) (.seq (.block [.op .add 6027 6027 3006]) (.load 6020 6027))) (.seq (.seq (.block [.op .add 6027 6027 3006]) (.load 6021 6027)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.load 6022 6027) (.block [.op .add 6027 6027 3006]))))) (.seq (.seq (.seq (.load 6019 6027) (.block [.op .add 6027 6027 3006])) (.seq (.load 6029 6027) (.block [.op .add 6027 6027 3006]))) (.seq (.seq (.load 6030 6027) (.block [.op .add 6027 6027 3006])) (.seq (.load 6031 6027) (.seq (.block [.op .add 6027 6027 3006,.const 6012 0,.op .shr 6038 6022 3006,.op .add 6015 6020 6038,.op .add 6016 6021 6038,.op .eq 6018 6022 5264]) (.branch 6018 z48 z77)))))
def z79:Op := .block [.op .xor 5121 6049 3015,.op .xor 5120 5123 3015]
def z80:Op := .branch 5124 z79 z5
def z81:Op := .seq (.seq (.load 6018 6047) (.seq (.block [.op .shr 6018 6018 6043,.op .and 6018 6018 3017]) (.load 5123 5122))) (.seq (.block [.op .ltu 5124 5123 5120]) (.seq (.branch 6018 z80 z5) (.block [.op .add 5122 5122 3006,.op .add 6049 6049 3006,.op .add 6047 6047 6040,.op .sub 6048 6048 3006])))
def z82:Op := .block [.op .xor 6049 6041 3015,.op .xor 6047 6046 3015,.op .xor 6048 6033 3015,.const 5150 2]
def z83:Op := .seq (.seq (.block [.op .add 6034 6004 6041,.op .add 6035 6004 6049]) (.seq (.load 6060 6034) (.load 6061 6035))) (.seq (.store 6034 6061) (.seq (.store 6035 6060) (.block [.op .mul 6034 6041 6040,.op .add 6034 6034 6000,.op .mul 6035 6049 6040,.op .add 6035 6035 6000,.op .xor 6056 6040 3015,.const 5150 3])))
def z84:Op := .seq (.block [.op .xor 6049 5121 3015,.op .eq 6018 6049 6001]) (.branch 6018 z82 z83)
def z85:Op := .seq (.repeatK 201 6048 4096 z81) (.branch 6048 z5 z84)
def z86:Op := .block [.const 6048 0]
def z87:Op := .block [.op .add 6049 6049 3006,.op .add 6047 6047 6040,.op .sub 6048 6048 3006]
def z88:Op := .seq (.seq (.block [.op .add 6052 6004 6049]) (.load 6052 6052)) (.seq (.block [.op .ltu 6018 6052 6003,.op .eq 6018 6018 3015]) (.branch 6018 z86 z87))
def z89:Op := .branch 6048 z88 z5
def z90:Op := .block [.const 6007 1,.const 6011 0]
def z91:Op := .seq (.seq (.seq (.block [.op .add 6052 6005 6006,.op .add 6053 6004 6049]) (.load 6053 6053)) (.seq (.store 6052 6053) (.seq (.block [.op .add 6006 6006 3006,.op .shl 6052 3006 6043]) (.store 6047 6052)))) (.seq (.seq (.block [.op .add 6034 6004 6041,.op .add 6035 6004 6049]) (.seq (.load 6060 6034) (.load 6061 6035))) (.seq (.store 6034 6061) (.seq (.store 6035 6060) (.block [.op .mul 6034 6041 6040,.op .add 6034 6034 6000,.op .mul 6035 6049 6040,.op .add 6035 6035 6000,.op .xor 6056 6040 3015,.const 5150 3]))))
def z92:Op := .seq (.block [.op .eq 6018 6049 6001]) (.branch 6018 z90 z91)
def z93:Op := .seq (.repeatK 201 6048 4096 z89) (.branch 6048 z5 z92)
def z94:Op := .seq (.seq (.load 6060 6034) (.load 6061 6035)) (.seq (.store 6034 6061) (.seq (.store 6035 6060) (.block [.op .add 6034 6034 3006,.op .add 6035 6035 3006,.op .sub 6056 6056 3006])))
def z95:Op := .block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .clmul 6072 6072 6050,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .sub 6056 6056 3006]
def z96:Op := .seq (.seq (.load 6050 6046) (.block [.op .shr 6050 6050 6043,.op .and 6050 6050 3017,.op .xor 6072 6050 3015,.const 6056 30])) (.seq (.repeatK 201 6056 30 z95) (.block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .sub 6081 5263 6080,.op .sub 6048 6033 3006,.op .add 6057 6046 6040,.const 5150 4]))
def z97:Op := .seq (.repeatK 201 6056 4096 z94) (.branch 6056 z5 z96)
def z98:Op := .seq (.seq (.load 6065 6060) (.seq (.block [.op .shr 6065 6065 6063,.op .and 6065 6065 3017,.op .clmul 6067 6062 6065,.op .shr 6066 6067 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6067 6067 6066,.op .shl 6068 6067 6063]) (.load 6069 6061))) (.seq (.block [.op .xor 6069 6069 6068]) (.seq (.store 6061 6069) (.block [.op .shr 6070 6063 5205,.op .add 6060 6060 6070,.op .add 6061 6061 6070,.op .xor 6063 6063 3016,.op .sub 6073 6073 3006])))
def z99:Op := .seq (.seq (.block [.op .xor 6063 6043 3015,.op .xor 6060 6046 3015,.op .xor 6061 6057 3015,.op .xor 6073 6081 3015]) (.seq (.load 6064 6061) (.block [.op .shr 6065 6064 6063,.op .and 6065 6065 3017,.op .clmul 6062 6072 6065,.op .shr 6066 6062 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6062 6062 6066,.op .xor 6068 6062 6065,.op .shl 6068 6068 6063,.op .xor 6064 6064 6068]))) (.seq (.seq (.store 6061 6064) (.block [.op .shr 6070 6063 5205,.op .add 6060 6060 6070,.op .add 6061 6061 6070,.op .xor 6063 6063 3016])) (.seq (.repeatK 202 6073 31 z98) (.block [.op .add 6057 6057 6040,.op .sub 6048 6048 3006])))
def z100:Op := .repeatK 201 6048 80 z99
def z101:Op := .seq (.seq (.block [.op .xor 6063 6043 3015,.op .xor 6060 6046 3015,.op .xor 6061 6057 3015,.op .xor 6073 6081 3015]) (.seq (.load 6064 6061) (.block [.op .shr 6065 6064 6063,.op .and 6065 6065 3017,.op .clmul 6062 6072 6065,.op .shr 6066 6062 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6062 6062 6066,.op .xor 6068 6062 6065,.op .shl 6068 6068 6063,.op .xor 6064 6064 6068]))) (.seq (.seq (.store 6061 6064) (.block [.op .shr 6070 6063 5205,.op .add 6060 6060 6070,.op .add 6061 6061 6070,.op .xor 6063 6063 3016])) (.seq (.repeatK 202 6073 63 z98) (.block [.op .add 6057 6057 6040,.op .sub 6048 6048 3006])))
def z102:Op := .repeatK 201 6048 40 z101
def z103:Op := .block [.const 5150 0,.op .ltu 6011 6024 6010,.op .sub 6010 6010 5208]
def z104:Op := .seq (.block [.op .add 6041 6041 3006,.op .add 6080 6080 3006,.op .sub 6085 6085 3006]) (.branch 6085 z47 z103)
def z105:Op := .seq (.block [.op .ltu 5151 6081 5232]) (.seq (.branch 5151 z100 z102) (.branch 6048 z5 z104))
def z106:Op := .block [.op .and 6043 6080 3006,.op .shl 6043 6043 5205,.op .mul 6046 6041 6040,.op .add 6046 6046 6000,.op .shr 6052 6021 3006,.op .add 6046 6046 6052,.op .mul 6047 6041 6040,.op .add 6047 6047 6000,.op .shr 6052 6041 3006,.op .add 6047 6047 6052,.op .sub 6048 5263 6080,.op .add 6057 6046 6040,.op .add 6047 6047 6040]
def z107:Op := .seq (.seq (.load 6062 6047) (.block [.op .shr 6062 6062 6043,.op .and 6062 6062 3017,.op .xor 6060 6046 3015,.op .xor 6061 6057 3015,.const 6063 0,.const 6073 64])) (.seq (.repeatK 202 6073 64 z98) (.block [.op .add 6057 6057 6040,.op .add 6047 6047 6040,.op .sub 6048 6048 3006]))
def z108:Op := .seq (.block [.op .add 6041 6041 3006,.op .add 6080 6080 3006,.op .sub 6085 6085 3006]) (.branch 6085 z5 z103)
def z109:Op := .seq (.branch 6048 z5 z106) (.seq (.repeatK 201 6048 40 z107) (.branch 6048 z5 z108))
def z110:Op := .seq (.block [.op .eq 5003 5150 5204]) (.branch 5003 z105 z109)
def z111:Op := .seq (.block [.op .eq 5003 5150 5203]) (.branch 5003 z97 z110)
def z112:Op := .seq (.block [.op .eq 5003 5150 5202]) (.branch 5003 z93 z111)
def z113:Op := .seq (.block [.op .eq 5003 5150 5201]) (.branch 5003 z85 z112)
def z114:Op := .seq (.block [.op .eq 5003 5150 5200]) (.branch 5003 z78 z113)
def z115:Op := .branch 6012 z45 z114
def z116:Op := .branch 6011 z115 z5
def z117:Op := .block [.const 6011 0]
def z118:Op := .seq (.load 6118 6114) (.seq (.store 6120 6118) (.block [.op .add 6114 6114 3006,.op .add 6120 6120 3006,.op .sub 6121 6121 3006]))
def z119:Op := .seq (.seq (.block [.op .shr 6119 6115 3006,.op .add 6119 6119 5238,.op .add 6119 6119 6113,.op .and 6043 6115 3006,.op .shl 6043 6043 5205,.op .shl 6118 3006 6043]) (.load 6120 6119)) (.seq (.block [.op .xor 6120 6120 6118]) (.seq (.store 6119 6120) (.block [.op .add 6115 6115 3006])))
def z120:Op := .seq (.seq (.load 6120 6027) (.block [.op .add 6027 6027 3006,.op .ltu 6018 6120 6003,.op .mul 6114 6120 6116,.op .add 6114 6114 6100,.const 6121 48,.op .xor 6120 6113 3015])) (.seq (.repeatK 202 6121 48 z118) (.seq (.branch 6018 z5 z119) (.block [.op .add 6113 6113 6116,.op .sub 6123 6123 3006])))
def z121:Op := .seq (.block [.const 6011 1,.const 6102 1,.const 6103 0,.const 6104 0,.const 6106 0,.const 6107 0,.const 6105 0,.const 6116 48,.const 6117 32,.const 6115 0,.op .xor 6113 6101 3015,.op .xor 6123 6002 3015,.op .xor 6027 6004 3015]) (.repeatK 201 6123 65536 z120)
def z122:Op := .block [.op .sub 6108 6120 6103,.op .sub 6109 6120 6104]
def z123:Op := .block [.op .xor 6108 6103 3015,.op .xor 6109 6104 3015]
def z124:Op := .seq (.block [.const 6012 0,.op .sub 6120 6002 5264]) (.seq (.branch 6105 z122 z123) (.block [.op .eq 6018 6103 6104]))
def z125:Op := .block [.const 6018 0]
def z126:Op := .block [.op .sub 6110 3015 6040,.op .sub 6111 3015 6116,.op .add 6041 6108 5263,.op .sub 6041 6041 6080]
def z127:Op := .block [.op .xor 6110 6040 3015,.op .xor 6111 6116 3015,.op .add 6041 6108 6080]
def z128:Op := .seq (.seq (.load 6064 6061) (.block [.op .shr 6065 6064 6063,.op .and 6065 6065 3017,.op .clmul 6062 6072 6065,.op .shr 6066 6062 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6062 6062 6066,.op .xor 6068 6062 6065,.op .shl 6068 6068 6063,.op .xor 6064 6064 6068])) (.seq (.store 6061 6064) (.block [.op .shr 6070 6063 5205,.op .add 6061 6061 6070,.op .xor 6063 6063 3016,.op .sub 6073 6073 3006]))
def z129:Op := .seq (.seq (.load 6050 6047) (.block [.op .shr 6050 6050 6043,.op .and 6050 6050 3017,.op .xor 6072 6050 3015,.const 6056 30])) (.seq (.repeatK 201 6056 30 z95) (.seq (.block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .xor 6061 6046 3015,.const 6063 0,.const 6073 96]) (.repeatK 201 6073 96 z128)))
def z130:Op := .seq (.seq (.branch 6105 z126 z127) (.block [.op .and 6043 6041 3006,.op .shl 6043 6043 5205,.op .mul 6047 6041 6040,.op .add 6047 6047 6000,.op .shr 6052 6041 3006,.op .add 6047 6047 6052,.op .mul 6046 6041 6116,.op .add 6046 6046 6101])) (.seq (.branch 6105 z129 z5) (.block [.op .xor 6057 6046 3015,.op .sub 6048 5263 6080]))
def z131:Op := .seq (.seq (.block [.op .add 6047 6047 6110,.op .add 6057 6057 6111]) (.load 6062 6047)) (.seq (.block [.op .shr 6062 6062 6043,.op .and 6062 6062 3017,.op .xor 6060 6046 3015,.op .xor 6061 6057 3015,.const 6063 0,.const 6073 96]) (.seq (.repeatK 202 6073 96 z98) (.block [.op .sub 6048 6048 3006])))
def z132:Op := .block [.const 6102 2,.const 6011 1,.const 6012 0,.const 6303 0,.const 6304 0,.const 6307 0,.const 6306 1,.op .xor 6301 6001 3015,.op .xor 6302 6309 3015,.op .xor 6300 6311 3015]
def z133:Op := .block [.const 6105 1,.const 6103 0]
def z134:Op := .branch 6105 z132 z133
def z135:Op := .seq (.block [.const 6080 0,.const 6104 0,.op .add 6103 6103 5264,.op .eq 6018 6103 6002]) (.branch 6018 z134 z5)
def z136:Op := .seq (.block [.op .add 6080 6080 3006,.op .eq 6018 6080 5264]) (.branch 6018 z135 z5)
def z137:Op := .seq (.branch 6048 z5 z130) (.seq (.repeatK 201 6048 24 z131) (.branch 6048 z5 z136))
def z138:Op := .block [.const 23 7]
def z139:Op := .seq (.block [.const 24 0,.op .eq 5003 5160 3006]) (.branch 5003 z35 z138)
def z140:Op := .block [.const 6106 0,.op .add 6104 6104 5264]
def z141:Op := .seq (.block [.const 6107 0,.op .add 6106 6106 6117,.op .eq 6018 6106 5264]) (.branch 6018 z140 z5)
def z142:Op := .seq (.seq (.seq (.seq (.block [.op .add 6013 6108 6106,.op .mul 6034 6013 6040,.op .add 6034 6034 6000,.op .shr 6052 6109 3006,.op .add 6034 6034 6052,.op .mul 6035 6109 6116,.op .add 6035 6035 6101,.op .mul 6036 6013 6116,.op .add 6036 6036 6101,.op .add 6035 6035 6107,.op .add 6036 6036 6107,.op .xor 6027 5001 3015]) (.store 6027 6034)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6035) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6036) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6040) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6116))))) (.seq (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6116)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6008) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006,.const 6012 1,.op .add 6107 6107 5216,.op .eq 6018 6107 5248]) (.branch 6018 z141 z5)))))
def z143:Op := .block [.const 6102 3]
def z144:Op := .seq (.block [.const 6307 0,.op .add 6303 6303 5232,.op .eq 6018 6303 6302]) (.branch 6018 z143 z5)
def z145:Op := .seq (.block [.const 6304 0,.op .add 6307 6307 5264,.op .eq 6018 6307 6002]) (.branch 6018 z144 z5)
def z146:Op := .seq (.seq (.seq (.seq (.block [.op .add 6013 6301 6303,.op .mul 6034 6013 6040,.op .add 6034 6034 6000,.op .shr 6052 6307 3006,.op .add 6034 6034 6052,.op .mul 6035 6307 6116,.op .add 6035 6035 6101,.op .mul 6036 6303 6116,.op .add 6036 6036 6300,.op .add 6035 6035 6304,.op .add 6036 6036 6304,.op .xor 6027 5001 3015]) (.store 6027 6034)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6035) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6036) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6040) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6116))))) (.seq (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6116)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6008) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006,.const 6012 1,.op .add 6304 6304 5216,.op .eq 6018 6304 6116]) (.branch 6018 z145 z5)))))
def z147:Op := .seq (.block [.op .eq 5003 6102 3006]) (.seq (.branch 5003 z142 z146) (.block [.op .xor 6 6034 3015,.op .xor 7 6035 3015,.op .xor 8 6036 3015,.op .xor 9 6040 3015,.op .xor 10 6116 3015,.op .xor 11 6116 3015,.const 24 1,.const 23 12]))
def z148:Op := .seq (.block [.const 5160 0,.op .eq 5003 6102 5203]) (.branch 5003 z117 z5)
def z149:Op := .seq (.seq (.branch 5160 z139 z147) (.worker)) (.seq (.block [.op .add 5160 5160 3006,.op .eq 5003 5160 5203]) (.branch 5003 z148 z5))
def z150:Op := .seq (.seq (.block [.op .eq 5003 6102 3006]) (.branch 5003 z124 z125)) (.seq (.branch 5160 z125 z5) (.branch 6018 z137 z149))
def z151:Op := .branch 6011 z150 z5
def solve:Op := .seq (.seq (.seq (.seq (.block [.const 6000 4294967296,.const 6001 68096,.const 6002 65536,.const 6003 68090,.const 6004 9672065024,.const 6005 9672196096,.const 6008 9680453632,.const 5150 0,.const 6012 0,.const 3006 1,.const 3007 31,.const 3008 33,.const 3009 7109291193,.const 3010 7878418024,.const 3015 0,.const 3016 32,.const 3017 4294967295,.const 5200 0,.const 5201 1,.const 5202 2,.const 5203 3,.const 5204 4,.const 5205 5,.const 5206 6,.const 5207 7,.const 5208 8,.const 5209 9,.const 5210 10,.const 5211 11,.const 5212 12,.const 5213 13,.const 5214 14,.const 5215 15,.const 5216 16,.const 5217 17,.const 5218 18,.const 5219 19,.const 5220 20,.const 5221 21,.const 5222 22,.const 5223 23,.const 5224 24,.const 5225 25,.const 5226 26,.const 5227 27,.const 5228 28,.const 5229 29,.const 5230 30,.const 5231 31,.const 5232 32,.const 5233 33,.const 5234 34,.const 5235 35,.const 5236 36,.const 5237 37,.const 5238 38,.const 5239 39,.const 5240 40,.const 5241 41,.const 5242 42,.const 5243 43,.const 5244 44,.const 5245 45,.const 5246 46,.const 5247 47,.const 5248 48,.const 5249 49,.const 5250 50,.const 5251 51,.const 5252 52,.const 5253 53,.const 5254 54,.const 5255 55,.const 5256 56,.const 5257 57,.const 5258 58,.const 5259 59,.const 5260 60,.const 5261 61,.const 5262 62,.const 5263 63,.const 5264 64,.const 6006 0,.const 6007 0,.const 5001 6400,.const 6024 7000,.const 6011 1,.const 6010 7000,.op .shr 6040 6002 3006,.const 6080 0,.op .xor 6085 6001 3015,.op .xor 6027 6004 3015]) (.seq (.repeatK 201 6085 68096 z0) (.block [.op .xor 6027 6010 3015]))) (.seq (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6002) (.block [.op .add 6027 6027 3006]))) (.seq (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006]))))) (.seq (.seq (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 3015))) (.seq (.seq (.block [.op .add 6027 6027 3006,.const 6100 7516192768,.const 6101 9663676416,.const 6309 16096,.const 6311 7519461376,.const 6116 48,.op .xor 6328 6100 3015,.const 6330 84192]) (.repeatK 201 6330 84192 z2)) (.seq (.block [.op .mul 6326 6003 6040,.op .add 6326 6326 6000,.op .mul 6327 5206 6040,.op .xor 6322 6326 3015,.op .xor 6323 6327 3015]) (.repeatK 201 6323 196608 z3)))) (.seq (.seq (.seq (.block [.op .mul 6326 6003 6116,.op .add 6326 6326 6100,.const 6327 288,.op .xor 6322 6326 3015,.op .xor 6323 6327 3015]) (.repeatK 201 6323 196608 z3)) (.seq (.block [.const 5157 1850000000]) (.repeatK 200 5157 1850000000 z116))) (.seq (.seq (.block [.const 5160 0,.const 6080 0,.const 6048 0]) (.branch 6007 z117 z121)) (.seq (.block [.const 5157 24000000]) (.repeatK 200 5157 24000000 z151)))))
theorem certified:Fixed solve.ir 218475815488823 0 58718:=by
  exact Op.checked_fixed solve (by decide +kernel)
end Lvm6.Hybrid.Decoder.Walk.Dense.Solve
end SourceHybridDecoderSolve
section SourceHybridDecoderCycles
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cycles
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
def sumN (f:Nat→Nat):Nat→Nat
  | 0 => 0
  | n+1 => sumN f n + f n
def width (i:Nat):=64*2^i
def pairs (i:Nat):=2^(9-i)
theorem sum_mono {f g:Nat→Nat} {n:Nat} (h : ∀ i,i < n→f i≤g i) :
    sumN f n≤sumN g n:=by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))
theorem sum_add (f g:Nat→Nat) (n:Nat) :
    sumN (fun i => f i + g i) n=sumN f n + sumN g n:=by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN,ih]; omega
theorem sum_mul (a:Nat) (f:Nat→Nat) (n:Nat) :
    sumN (fun i => a * f i) n=a * sumN f n:=by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN,ih,Nat.mul_add]
theorem odd_blocks (n:Nat):sumN (fun i => 2*i+1) n=n*n:=by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN,ih,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]; omega
theorem full_strips (n k:Nat) :
    sumN (fun i => (2*i+1) + k) n=n*n + n*k:=by
  have const:sumN (fun _ => k) n=n*k:=by
    induction n with
    | zero => simp [sumN]
    | succ n ih => simp only [sumN,ih,Nat.add_mul,Nat.one_mul]
  exact (sum_add (fun i => 2*i+1) (fun _ => k) n).trans (by rw [odd_blocks,const])
def tailRows (i:Nat):=(if i≥4 then 512 else 0) + (if i≥6 then 2048 else 0)
theorem partition_heights (i:Nat) (hi:i < 10) :
    width i * pairs i * 2=65536 ∧
    width i * (2560 / width i) + tailRows i=2560 ∧
    tailRows i < width i:=by
  have h : ∀ j:Fin 10,width j * pairs j * 2=65536 ∧
      width j * (2560 / width j) + tailRows j=2560 ∧
      tailRows j < width j:=by decide +kernel
  exact h ⟨i,hi⟩
theorem partition_one (i j:Nat) (hi:i < 10) :
    width i * ((2*j+1) + 2560 / width i) + tailRows i =
    width i * (2*j+1) + 2560:=by
  rw [Nat.mul_add (width i) (2*j+1),Nat.add_assoc,(partition_heights i hi).2.1]
def matrix:Nat→Nat
  | 0 => 10
  | i+1 => 7 * (matrix i + 4^i)
def triangular:Nat→Nat
  | 0 => 88
  | i+1 => 4*triangular i + 2*matrix i + 7
theorem triangular_base :
    1 + sumN (fun i => max 1 ((63-i+39)/40)) 64=triangular 0:=by decide +kernel
def panel (n:Nat) :=
  1 + 64*(8+2*((n+4095)/4096)) + 32*((n+39)/40 + (n+79)/80)
theorem panel_mono {n m:Nat} (h:n≤m):panel n≤panel m:=by
  unfold panel; omega
def panelCut (j:Nat):=68096-8192*j
def panels:=sumN (fun j => 128 * panel (panelCut j)) 8
theorem panel_cover {j u:Nat} (hu:u < 128) :
    panel (68096-64*(128*j+u))≤panel (panelCut j) :=
  panel_mono (by unfold panelCut;omega)
def merge (i:Nat) :=
  let b:=pairs i
  let t:=width i
  b * (triangular i + 5) + (b*b + b*(2560/t)) * (matrix i + 1) +
    (if i≥4 then b*(t/512)^2*(matrix 3 + 1) else 0) +
    (if i≥6 then b*(t/2048)^2*(matrix 5 + 1) else 0)
def factor:=panels + sumN merge 10
theorem lu_schedule:factor=1843208028∧factor≤1850000000:=by decide +kernel
def rhs:=1024*1023*6*3 + 2048*118
def held:=(16096/32)*1024*3*3
theorem diagonal :
    sumN (fun i => max 1 ((63-i+23)/24)) 64=118:=by decide +kernel
theorem rhs_schedule:rhs + held=23733248∧rhs + held≤24000000:=by decide +kernel
end Lvm6.Hybrid.Decoder.Walk.Dense.Cycles
end SourceHybridDecoderCycles
section SourceHybridDecoderSave
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Save
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
def z0:Op := .seq (.load 6052 5316) (.seq (.store 5317 6052) (.block [.op .add 5316 5316 3006,.op .add 5317 5317 3006]))
def saveHeld:Op := .seq (.block [.const 3006 1,.const 5316 7519461376,.const 5317 9667870720,.const 5311 772608]) (.repeatK 201 5311 772608 z0)
theorem certified:Fixed saveHeld.ir 10043920 0 30:=by
  exact Op.checked_fixed saveHeld (by decide +kernel)
end Lvm6.Hybrid.Decoder.Walk.Dense.Save
end SourceHybridDecoderSave
section SourceHybridDecoderDual
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Dual
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
def z0:Op := .seq (.store 5300 5301) (.block [.op .add 5301 5301 3006,.op .add 5300 5300 3006])
def z1:Op := .block [.op .xor 5121 6049 3015,.op .xor 5120 5123 3015,.op .xor 5320 5122 3015,.op .xor 5321 6316 3015]
def z2:Op := .block [.op .xor 6017 6017 3015]
def z3:Op := .branch 5124 z1 z2
def z4:Op := .seq (.seq (.load 6316 6047) (.seq (.block [.op .shr 6316 6316 6043,.op .and 6316 6316 3017]) (.load 5123 5122))) (.seq (.block [.op .ltu 5124 5123 5120]) (.seq (.branch 6316 z3 z2) (.block [.op .add 5122 5122 3006,.op .add 6049 6049 6116,.op .add 6047 6047 6116])))
def z5:Op := .seq (.seq (.load 6060 6034) (.load 6061 6035)) (.seq (.store 6034 6061) (.seq (.store 6035 6060) (.block [.op .add 6034 6034 3006,.op .add 6035 6035 3006,.op .sub 6056 6056 3006])))
def z6:Op := .block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .clmul 6072 6072 6316,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .sub 6056 6056 3006]
def z7:Op := .seq (.seq (.load 6064 6061) (.block [.op .shr 6065 6064 6063,.op .and 6065 6065 3017,.op .clmul 6062 6072 6065,.op .shr 6066 6062 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6062 6062 6066,.op .xor 6068 6062 6065,.op .shl 6068 6068 6063,.op .xor 6064 6064 6068])) (.seq (.store 6061 6064) (.block [.op .shr 6070 6063 5205,.op .add 6061 6061 6070,.op .xor 6063 6063 3016,.op .sub 6073 6073 3006]))
def z8:Op := .seq (.seq (.load 6065 6060) (.seq (.block [.op .shr 6065 6065 6063,.op .and 6065 6065 3017,.op .clmul 6067 6062 6065,.op .shr 6066 6067 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6067 6067 6066,.op .shl 6068 6067 6063]) (.load 6069 6061))) (.seq (.block [.op .xor 6069 6069 6068]) (.seq (.store 6061 6069) (.block [.op .shr 6070 6063 5205,.op .add 6060 6060 6070,.op .add 6061 6061 6070,.op .xor 6063 6063 3016,.op .sub 6073 6073 3006])))
def z9:Op := .seq (.seq (.block [.op .add 6047 6057 6045]) (.load 6062 6047)) (.seq (.block [.op .shr 6062 6062 6043,.op .and 6062 6062 3017,.op .xor 6060 6315 3015,.op .xor 6061 6057 3015,.const 6063 0,.const 6073 96]) (.repeatK 204 6073 96 z8))
def z10:Op := .seq (.block [.op .eq 6018 6057 6315]) (.seq (.branch 6018 z2 z9) (.block [.op .add 6057 6057 6116,.op .sub 6048 6048 3006]))
def z11:Op := .seq (.seq (.seq (.seq (.block [.op .xor 6049 5121 3015,.op .xor 6316 5321 3015]) (.load 6060 5302)) (.seq (.load 6061 5320) (.store 5302 6061))) (.seq (.seq (.store 5320 6060) (.block [.op .xor 6034 6315 3015,.op .xor 6035 6049 3015,.op .xor 6056 6116 3015])) (.seq (.repeatK 203 6056 48 z5) (.seq (.block [.op .add 5312 6315 5241,.op .shr 5311 6313 3006,.op .add 5312 5312 5311,.op .shl 5311 3006 6043]) (.load 6052 5312))))) (.seq (.seq (.seq (.block [.op .xor 6052 6052 5311]) (.store 5312 6052)) (.seq (.block [.op .xor 6072 6316 3015,.const 6056 30]) (.repeatK 203 6056 30 z6))) (.seq (.seq (.block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .xor 6061 6315 3015,.const 6063 0,.const 6073 96]) (.repeatK 203 6073 96 z7)) (.seq (.block [.op .xor 6048 6309 3015,.op .xor 6057 6311 3015]) (.seq (.repeatK 203 6048 16096 z10) (.block [.op .add 6315 6315 6116,.op .add 6313 6313 3006,.op .sub 6314 6314 3006])))))
def z12:Op := .block [.const 6007 1,.const 6011 0,.const 6314 0]
def z13:Op := .seq (.block [.op .shr 6045 6313 3006,.op .add 6045 6045 5238,.op .and 6043 6313 3006,.op .shl 6043 6043 5205,.op .xor 6049 6315 3015,.op .add 6047 6049 6045,.op .sub 6048 6309 6313,.const 5121 0,.const 5120 4294967296,.const 5302 9940500480,.op .add 5302 5302 6313,.op .xor 5122 5302 3015]) (.seq (.repeatK 202 6048 16096 z4) (.branch 5121 z11 z12))
def z14:Op := .branch 6314 z13 z2
def z15:Op := .seq (.store 5300 3015) (.block [.op .add 5300 5300 3006])
def z16:Op := .seq (.block [.op .add 5302 5304 6052]) (.store 5302 3006)
def z17:Op := .seq (.load 6052 5300) (.seq (.block [.op .add 5300 5300 3006,.op .ltu 6018 6052 6003]) (.branch 6018 z16 z2))
def z18:Op := .seq (.load 6052 5300) (.seq (.block [.op .add 5300 5300 3006,.op .add 5302 5304 6052]) (.store 5302 3006))
def z19:Op := .seq (.load 6052 5316) (.seq (.store 5317 6052) (.block [.op .add 5316 5316 3006,.op .add 5317 5317 3006]))
def z20:Op := .seq (.seq (.seq (z19) (.seq (z19) (z19))) (.seq (z19) (.seq (z19) (z19)))) (.seq (.seq (z19) (.seq (z19) (z19))) (.seq (z19) (.seq (z19) (z19))))
def z21:Op := .seq (.store 5317 3015) (.block [.op .add 5317 5317 3006])
def z22:Op := .seq (.seq (.seq (z21) (.seq (z21) (z21))) (.seq (z21) (.seq (z21) (z21)))) (.seq (.seq (z21) (.seq (z21) (z21))) (.seq (z21) (.seq (z21) (z21))))
def z23:Op := .seq (.load 5311 5300) (.seq (.block [.op .add 5300 5300 3006]) (.branch 5311 z20 z22))
def z24:Op := .seq (.seq (.seq (.seq (.load 6052 5300) (.seq (.block [.op .add 5300 5300 3006,.op .mul 5309 6052 5212,.op .add 5309 5309 5304]) (.load 6062 5308))) (.seq (.seq (.block [.op .shr 6062 6062 5314,.op .and 6062 6062 3017,.op .add 5308 5308 6116]) (.load 6052 5309)) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5350 5350 6052,.op .add 5309 5309 3006]) (.load 6052 5309)))) (.seq (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5351 5351 6052,.op .add 5309 5309 3006]) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5352 5352 6052,.op .add 5309 5309 3006]))) (.seq (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5353 5353 6052,.op .add 5309 5309 3006])) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5354 5354 6052,.op .add 5309 5309 3006]))))) (.seq (.seq (.seq (.load 6052 5309) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5355 5355 6052,.op .add 5309 5309 3006]) (.load 6052 5309))) (.seq (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5356 5356 6052,.op .add 5309 5309 3006]) (.load 6052 5309)) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5357 5357 6052,.op .add 5309 5309 3006]) (.load 6052 5309)))) (.seq (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5358 5358 6052,.op .add 5309 5309 3006]) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5359 5359 6052,.op .add 5309 5309 3006]))) (.seq (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5360 5360 6052,.op .add 5309 5309 3006])) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5361 5361 6052,.op .add 5309 5309 3006])))))
def z25:Op := .seq (.seq (.seq (.seq (.block [.const 5300 9940500480,.op .add 5300 5300 6115,.op .mul 5308 6115 6116,.op .add 5308 5308 6311,.op .add 5308 5308 5241,.op .shr 5311 5303 3006,.op .add 5308 5308 5311,.op .and 5314 5303 3006,.op .shl 5314 5314 5205,.op .sub 5321 6309 6115,.const 5350 0,.const 5351 0,.const 5352 0,.const 5353 0,.const 5354 0,.const 5355 0,.const 5356 0,.const 5357 0,.const 5358 0,.const 5359 0,.const 5360 0,.const 5361 0]) (.seq (.repeatK 202 5321 16096 z24) (.block [.op .add 6052 5303 5302]))) (.seq (.seq (.load 6052 6052) (.block [.op .mul 5313 6052 5212,.op .add 5313 5313 5304,.op .shr 6066 5350 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5350 5350 6066])) (.seq (.store 5313 5350) (.block [.op .add 5313 5313 3006,.op .shr 6066 5351 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5351 5351 6066])))) (.seq (.seq (.store 5313 5351) (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5352 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5352 5352 6066]) (.store 5313 5352))) (.seq (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5353 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5353 5353 6066]) (.store 5313 5353)) (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5354 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5354 5354 6066]) (.store 5313 5354))))) (.seq (.seq (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5355 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5355 5355 6066]) (.seq (.store 5313 5355) (.block [.op .add 5313 5313 3006,.op .shr 6066 5356 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5356 5356 6066]))) (.seq (.seq (.store 5313 5356) (.block [.op .add 5313 5313 3006,.op .shr 6066 5357 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5357 5357 6066])) (.seq (.store 5313 5357) (.block [.op .add 5313 5313 3006,.op .shr 6066 5358 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5358 5358 6066])))) (.seq (.seq (.seq (.store 5313 5358) (.block [.op .add 5313 5313 3006,.op .shr 6066 5359 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5359 5359 6066])) (.seq (.store 5313 5359) (.block [.op .add 5313 5313 3006,.op .shr 6066 5360 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5360 5360 6066]))) (.seq (.seq (.store 5313 5360) (.block [.op .add 5313 5313 3006,.op .shr 6066 5361 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5361 5361 6066])) (.seq (.store 5313 5361) (.block [.op .add 5313 5313 3006,.op .add 5303 5303 3006])))))
def z26:Op := .seq (.seq (.seq (.load 6052 5300) (.seq (.block [.op .add 5300 5300 3006,.op .mul 5316 6052 5212,.op .add 5316 5316 5304]) (z19))) (.seq (.seq (z19) (z19)) (.seq (z19) (z19)))) (.seq (.seq (z19) (.seq (z19) (z19))) (.seq (.seq (z19) (z19)) (.seq (z19) (z19))))
def z27:Op := .seq (.seq (.seq (.seq (.load 6062 5308) (.seq (.block [.op .shr 6062 6062 5314,.op .and 6062 6062 3017,.op .add 5308 5308 6040]) (.load 6052 5309))) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5350 5350 6052,.op .add 5309 5309 3006]) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5351 5351 6052,.op .add 5309 5309 3006])))) (.seq (.seq (.load 6052 5309) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5352 5352 6052,.op .add 5309 5309 3006]) (.load 6052 5309))) (.seq (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5353 5353 6052,.op .add 5309 5309 3006]) (.load 6052 5309)) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5354 5354 6052,.op .add 5309 5309 3006]) (.load 6052 5309))))) (.seq (.seq (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5355 5355 6052,.op .add 5309 5309 3006]) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5356 5356 6052,.op .add 5309 5309 3006]))) (.seq (.load 6052 5309) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5357 5357 6052,.op .add 5309 5309 3006]) (.load 6052 5309)))) (.seq (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5358 5358 6052,.op .add 5309 5309 3006]) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5359 5359 6052,.op .add 5309 5309 3006]))) (.seq (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5360 5360 6052,.op .add 5309 5309 3006])) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5361 5361 6052,.op .add 5309 5309 3006])))))
def z28:Op := .block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .clmul 6072 6072 6050,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .sub 6056 6056 3006]
def z29:Op := .seq (.seq (.seq (.seq (.seq (.block [.op .shr 5311 5303 3006,.op .and 5314 5303 3006,.op .shl 5314 5314 5205,.op .mul 5318 5303 6040,.op .add 5318 5318 6000,.op .add 5318 5318 5311,.const 5350 0,.const 5351 0,.const 5352 0,.const 5353 0,.const 5354 0,.const 5355 0,.const 5356 0,.const 5357 0,.const 5358 0,.const 5359 0,.const 5360 0,.const 5361 0,.const 5309 9943414784,.op .mul 5308 6001 6040,.op .add 5308 5308 6000,.op .add 5308 5308 5311]) (.repeatK 202 6309 16096 z27)) (.seq (.block [.const 5309 9938403328,.op .add 5308 6000 5311]) (.repeatK 202 5303 65536 z27))) (.seq (.seq (.load 6050 5318) (.block [.op .shr 6050 6050 5314,.op .and 6050 6050 3017,.op .xor 6072 6050 3015,.const 6056 30])) (.seq (.repeatK 205 6056 30 z28) (.block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .xor 5313 5309 3015,.op .shr 6066 5350 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5350 5350 6066,.op .clmul 5350 5350 6072,.op .shr 6066 5350 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5350 5350 6066])))) (.seq (.seq (.seq (.store 5313 5350) (.block [.op .add 5313 5313 3006,.op .shr 6066 5351 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5351 5351 6066,.op .clmul 5351 5351 6072,.op .shr 6066 5351 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5351 5351 6066])) (.seq (.store 5313 5351) (.block [.op .add 5313 5313 3006,.op .shr 6066 5352 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5352 5352 6066,.op .clmul 5352 5352 6072,.op .shr 6066 5352 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5352 5352 6066]))) (.seq (.seq (.store 5313 5352) (.block [.op .add 5313 5313 3006,.op .shr 6066 5353 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5353 5353 6066,.op .clmul 5353 5353 6072,.op .shr 6066 5353 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5353 5353 6066])) (.seq (.store 5313 5353) (.block [.op .add 5313 5313 3006,.op .shr 6066 5354 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5354 5354 6066,.op .clmul 5354 5354 6072,.op .shr 6066 5354 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5354 5354 6066]))))) (.seq (.seq (.seq (.seq (.store 5313 5354) (.block [.op .add 5313 5313 3006,.op .shr 6066 5355 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5355 5355 6066,.op .clmul 5355 5355 6072,.op .shr 6066 5355 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5355 5355 6066])) (.seq (.store 5313 5355) (.block [.op .add 5313 5313 3006,.op .shr 6066 5356 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5356 5356 6066,.op .clmul 5356 5356 6072,.op .shr 6066 5356 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5356 5356 6066]))) (.seq (.seq (.store 5313 5356) (.block [.op .add 5313 5313 3006,.op .shr 6066 5357 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5357 5357 6066,.op .clmul 5357 5357 6072,.op .shr 6066 5357 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5357 5357 6066])) (.seq (.store 5313 5357) (.block [.op .add 5313 5313 3006,.op .shr 6066 5358 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5358 5358 6066,.op .clmul 5358 5358 6072,.op .shr 6066 5358 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5358 5358 6066])))) (.seq (.seq (.seq (.store 5313 5358) (.block [.op .add 5313 5313 3006,.op .shr 6066 5359 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5359 5359 6066,.op .clmul 5359 5359 6072,.op .shr 6066 5359 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5359 5359 6066])) (.seq (.store 5313 5359) (.block [.op .add 5313 5313 3006,.op .shr 6066 5360 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5360 5360 6066,.op .clmul 5360 5360 6072,.op .shr 6066 5360 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5360 5360 6066]))) (.seq (.seq (.store 5313 5360) (.block [.op .add 5313 5313 3006,.op .shr 6066 5361 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5361 5361 6066,.op .clmul 5361 5361 6072,.op .shr 6066 5361 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5361 5361 6066])) (.seq (.store 5313 5361) (.block [.op .add 5313 5313 3006,.op .add 5303 5303 3006])))))
def z30:Op := .seq (.seq (.seq (.seq (.seq (.block [.op .sub 5303 5303 3006,.op .shr 5311 5303 3006,.op .and 5314 5303 3006,.op .shl 5314 5314 5205,.op .mul 5318 5303 6040,.op .add 5318 5318 6000,.op .add 5318 5318 5311,.const 5350 0,.const 5351 0,.const 5352 0,.const 5353 0,.const 5354 0,.const 5355 0,.const 5356 0,.const 5357 0,.const 5358 0,.const 5359 0,.const 5360 0,.const 5361 0,.op .mul 5313 5303 5212,.op .add 5313 5313 5304,.op .xor 5309 5313 3015]) (.seq (.load 5350 5309) (.block [.op .add 5309 5309 3006]))) (.seq (.load 5351 5309) (.seq (.block [.op .add 5309 5309 3006]) (.load 5352 5309)))) (.seq (.seq (.block [.op .add 5309 5309 3006]) (.seq (.load 5353 5309) (.block [.op .add 5309 5309 3006]))) (.seq (.load 5354 5309) (.seq (.block [.op .add 5309 5309 3006]) (.load 5355 5309))))) (.seq (.seq (.seq (.block [.op .add 5309 5309 3006]) (.seq (.load 5356 5309) (.block [.op .add 5309 5309 3006]))) (.seq (.load 5357 5309) (.seq (.block [.op .add 5309 5309 3006]) (.load 5358 5309)))) (.seq (.seq (.block [.op .add 5309 5309 3006]) (.seq (.load 5359 5309) (.block [.op .add 5309 5309 3006]))) (.seq (.seq (.load 5360 5309) (.block [.op .add 5309 5309 3006])) (.seq (.load 5361 5309) (.block [.op .add 5309 5309 3006,.op .add 5308 5318 6040,.op .sub 5321 6001 5303,.op .sub 5321 5321 3006])))))) (.seq (.seq (.seq (.seq (.repeatK 202 5321 68096 z27) (.seq (.block [.op .shr 6066 5350 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5350 5350 6066]) (.store 5313 5350))) (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5351 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5351 5351 6066]) (.seq (.store 5313 5351) (.block [.op .add 5313 5313 3006,.op .shr 6066 5352 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5352 5352 6066])))) (.seq (.seq (.store 5313 5352) (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5353 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5353 5353 6066]) (.store 5313 5353))) (.seq (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5354 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5354 5354 6066]) (.store 5313 5354)) (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5355 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5355 5355 6066]) (.store 5313 5355))))) (.seq (.seq (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5356 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5356 5356 6066]) (.seq (.store 5313 5356) (.block [.op .add 5313 5313 3006,.op .shr 6066 5357 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5357 5357 6066]))) (.seq (.store 5313 5357) (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5358 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5358 5358 6066]) (.store 5313 5358)))) (.seq (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5359 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5359 5359 6066]) (.seq (.store 5313 5359) (.block [.op .add 5313 5313 3006,.op .shr 6066 5360 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5360 5360 6066]))) (.seq (.seq (.store 5313 5360) (.block [.op .add 5313 5313 3006,.op .shr 6066 5361 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5361 5361 6066])) (.seq (.store 5313 5361) (.block [.op .add 5313 5313 3006]))))))
def z31:Op := .seq (.seq (.seq (.load 6052 5300) (.seq (.block [.op .add 5300 5300 3006,.op .mul 5317 6052 5212,.op .add 5317 5317 5304]) (z19))) (.seq (.seq (z19) (z19)) (.seq (z19) (z19)))) (.seq (.seq (z19) (.seq (z19) (z19))) (.seq (.seq (z19) (z19)) (.seq (z19) (z19))))
def z32:Op := .seq (.seq (.seq (.seq (.load 6062 5308) (.seq (.block [.op .shr 6062 6062 5314,.op .and 6062 6062 3017,.op .add 5308 5308 6116]) (.load 6052 5309))) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5350 5350 6052,.op .add 5309 5309 3006]) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5351 5351 6052,.op .add 5309 5309 3006])))) (.seq (.seq (.load 6052 5309) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5352 5352 6052,.op .add 5309 5309 3006]) (.load 6052 5309))) (.seq (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5353 5353 6052,.op .add 5309 5309 3006]) (.load 6052 5309)) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5354 5354 6052,.op .add 5309 5309 3006]) (.load 6052 5309))))) (.seq (.seq (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5355 5355 6052,.op .add 5309 5309 3006]) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5356 5356 6052,.op .add 5309 5309 3006]))) (.seq (.load 6052 5309) (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5357 5357 6052,.op .add 5309 5309 3006]) (.load 6052 5309)))) (.seq (.seq (.block [.op .clmul 6052 6052 6062,.op .xor 5358 5358 6052,.op .add 5309 5309 3006]) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5359 5359 6052,.op .add 5309 5309 3006]))) (.seq (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5360 5360 6052,.op .add 5309 5309 3006])) (.seq (.load 6052 5309) (.block [.op .clmul 6052 6052 6062,.op .xor 5361 5361 6052,.op .add 5309 5309 3006])))))
def z33:Op := .seq (.seq (.seq (.seq (.block [.op .shr 5311 5303 3006,.op .and 5314 5303 3006,.op .shl 5314 5314 5205,.const 5309 9942597632,.op .add 5308 6100 5311,.const 5350 0,.const 5351 0,.const 5352 0,.const 5353 0,.const 5354 0,.const 5355 0,.const 5356 0,.const 5357 0,.const 5358 0,.const 5359 0,.const 5360 0,.const 5361 0]) (.seq (.repeatK 202 6001 68096 z32) (.block [.const 5308 9667870720,.op .add 5308 5308 5311]))) (.seq (.seq (.repeatK 202 6309 16096 z32) (.block [.op .shr 6066 5350 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5350 5350 6066])) (.seq (.store 5313 5350) (.block [.op .add 5313 5313 3006,.op .shr 6066 5351 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5351 5351 6066])))) (.seq (.seq (.store 5313 5351) (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5352 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5352 5352 6066]) (.store 5313 5352))) (.seq (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5353 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5353 5353 6066]) (.store 5313 5353)) (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5354 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5354 5354 6066]) (.store 5313 5354))))) (.seq (.seq (.seq (.block [.op .add 5313 5313 3006,.op .shr 6066 5355 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5355 5355 6066]) (.seq (.store 5313 5355) (.block [.op .add 5313 5313 3006,.op .shr 6066 5356 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5356 5356 6066]))) (.seq (.seq (.store 5313 5356) (.block [.op .add 5313 5313 3006,.op .shr 6066 5357 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5357 5357 6066])) (.seq (.store 5313 5357) (.block [.op .add 5313 5313 3006,.op .shr 6066 5358 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5358 5358 6066])))) (.seq (.seq (.seq (.store 5313 5358) (.block [.op .add 5313 5313 3006,.op .shr 6066 5359 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5359 5359 6066])) (.seq (.store 5313 5359) (.block [.op .add 5313 5313 3006,.op .shr 6066 5360 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5360 5360 6066]))) (.seq (.seq (.store 5313 5360) (.block [.op .add 5313 5313 3006,.op .shr 6066 5361 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5361 5361 6066])) (.seq (.store 5313 5361) (.block [.op .add 5313 5313 3006,.op .add 5303 5303 3006])))))
def dual:Op := .seq (.seq (.seq (.seq (.block [.const 5300 9940500480,.op .xor 5301 6001 3015]) (.repeatK 201 6309 16096 z0)) (.seq (.block [.const 6313 0,.op .xor 6314 6115 3015,.op .xor 6315 6311 3015]) (.seq (.repeatK 201 6314 6 z14) (.block [.const 5300 9936306176,.const 5321 84192])))) (.seq (.seq (.repeatK 201 5321 84192 z15) (.seq (.block [.const 5304 9936306176,.op .add 5300 6004 6002,.op .sub 5321 6001 6002]) (.repeatK 201 5321 2560 z17))) (.seq (.block [.const 5300 9940500480,.op .add 5300 5300 6115,.op .sub 5321 6309 6115]) (.seq (.repeatK 201 5321 16096 z18) (.block [.const 5300 9936306176,.const 5316 9126805504,.const 5317 9942597632,.const 5321 84192]))))) (.seq (.seq (.seq (.repeatK 201 5321 84192 z23) (.seq (.block [.const 5304 9942597632,.const 5302 9940500480,.const 5303 0]) (.repeatK 201 6115 6 z25))) (.seq (.block [.op .add 5300 6004 6002,.const 5304 9942597632,.const 5317 9939189760,.const 5321 2560]) (.seq (.repeatK 201 5321 2560 z26) (.block [.const 5303 0,.const 5304 9938403328])))) (.seq (.seq (.repeatK 201 6002 65536 z29) (.seq (.repeatK 201 6002 65536 z30) (.block [.op .xor 5300 6004 3015,.const 5304 9942597632,.const 5316 9938403328,.const 5321 65536]))) (.seq (.repeatK 201 5321 65536 z31) (.seq (.block [.const 5321 75,.const 5303 0,.const 5313 9946791936]) (.repeatK 201 5321 75 z33)))))
theorem certified:Fixed dual.ir 1041327046319 0 3152:=by
  exact Op.checked_fixed dual (by decide +kernel)
end Lvm6.Hybrid.Decoder.Walk.Dense.Dual
end SourceHybridDecoderDual
section SourceHybridDecoderRepair
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Repair
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
def z0:Op := .seq (.load 6052 5316) (.seq (.store 5317 6052) (.block [.op .add 5316 5316 3006,.op .add 5317 5317 3006]))
def z1:Op := .block [.const 5512 11,.op .xor 5529 5611 3015]
def z2:Op := .block [.op .xor 6017 6017 3015]
def z3:Op := .block [.const 5512 10,.op .xor 5529 5610 3015]
def z4:Op := .block [.const 5512 9,.op .xor 5529 5609 3015]
def z5:Op := .block [.const 5512 8,.op .xor 5529 5608 3015]
def z6:Op := .block [.const 5512 7,.op .xor 5529 5607 3015]
def z7:Op := .block [.const 5512 6,.op .xor 5529 5606 3015]
def z8:Op := .block [.const 5512 5,.op .xor 5529 5605 3015]
def z9:Op := .block [.const 5512 4,.op .xor 5529 5604 3015]
def z10:Op := .block [.const 5512 3,.op .xor 5529 5603 3015]
def z11:Op := .block [.const 5512 2,.op .xor 5529 5602 3015]
def z12:Op := .block [.const 5512 1,.op .xor 5529 5601 3015]
def z13:Op := .block [.const 5512 0,.op .xor 5529 5600 3015]
def z14:Op := .block [.op .xor 5503 5512 3015,.op .xor 5500 5506 3015,.op .xor 5504 5529 3015]
def z15:Op := .block [.const 5507 1]
def z16:Op := .seq (.seq (.seq (.seq (.seq (.block [.op .xor 5532 5506 3015]) (.load 5600 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5601 5532) (.block [.op .add 5532 5532 3006])))) (.seq (.seq (.load 5602 5532) (.block [.op .add 5532 5532 3006])) (.seq (.load 5603 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5604 5532))))) (.seq (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5605 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5606 5532) (.block [.op .add 5532 5532 3006])))) (.seq (.seq (.load 5607 5532) (.block [.op .add 5532 5532 3006])) (.seq (.load 5608 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5609 5532)))))) (.seq (.seq (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5610 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5611 5532) (.block [.op .add 5532 5532 3006,.const 5529 0])))) (.seq (.seq (.branch 5611 z1 z2) (.branch 5610 z3 z2)) (.seq (.branch 5609 z4 z2) (.seq (.branch 5608 z5 z2) (.branch 5607 z6 z2))))) (.seq (.seq (.seq (.branch 5606 z7 z2) (.branch 5605 z8 z2)) (.seq (.branch 5604 z9 z2) (.seq (.branch 5603 z10 z2) (.branch 5602 z11 z2)))) (.seq (.seq (.branch 5601 z12 z2) (.branch 5600 z13 z2)) (.seq (.branch 5529 z14 z2) (.seq (.block [.op .add 5506 5506 5212]) (.branch 5529 z15 z2))))))
def z17:Op := .block [.op .clmul 5505 5505 5505,.op .shr 6066 5505 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5505 5505 6066,.op .clmul 5505 5505 5504,.op .shr 6066 5505 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5505 5505 6066,.op .sub 6056 6056 3006]
def z18:Op := .block [.op .clmul 5513 5513 5513,.op .shr 6066 5513 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5513 5513 6066,.op .clmul 5513 5513 5529,.op .shr 6066 5513 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5513 5513 6066,.op .sub 6056 6056 3006]
def z19:Op := .block [.op .xor 5501 5322 3015,.const 5530 1]
def z20:Op := .branch 5504 z19 z2
def z21:Op := .seq (.seq (.seq (.seq (.seq (.block [.op .xor 5532 5506 3015]) (.seq (.load 5600 5532) (.block [.op .add 5532 5532 3006]))) (.seq (.seq (.load 5601 5532) (.block [.op .add 5532 5532 3006])) (.seq (.load 5602 5532) (.block [.op .add 5532 5532 3006])))) (.seq (.seq (.load 5603 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5604 5532))) (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5605 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.load 5606 5532))))) (.seq (.seq (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5607 5532) (.block [.op .add 5532 5532 3006]))) (.seq (.seq (.load 5608 5532) (.block [.op .add 5532 5532 3006])) (.seq (.load 5609 5532) (.block [.op .add 5532 5532 3006])))) (.seq (.seq (.load 5610 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5611 5532))) (.seq (.seq (.block [.op .add 5532 5532 3006,.op .add 5532 5506 5503]) (.load 5504 5532)) (.seq (.block [.op .clmul 5517 5504 5505,.op .shr 6066 5517 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5517 5517 6066,.op .clmul 5537 5517 5370,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5600 5600 5537,.op .clmul 5537 5517 5371,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5601 5601 5537,.op .clmul 5537 5517 5372,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5602 5602 5537,.op .clmul 5537 5517 5373,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5603 5603 5537,.op .clmul 5537 5517 5374,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5604 5604 5537,.op .clmul 5537 5517 5375,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5605 5605 5537,.op .clmul 5537 5517 5376,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5606 5606 5537,.op .clmul 5537 5517 5377,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5607 5607 5537,.op .clmul 5537 5517 5378,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5608 5608 5537,.op .clmul 5537 5517 5379,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5609 5609 5537,.op .clmul 5537 5517 5380,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5610 5610 5537,.op .clmul 5537 5517 5381,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5611 5611 5537,.const 5529 0]) (.branch 5611 z1 z2)))))) (.seq (.seq (.seq (.seq (.branch 5610 z3 z2) (.seq (.branch 5609 z4 z2) (.branch 5608 z5 z2))) (.seq (.seq (.branch 5607 z6 z2) (.branch 5606 z7 z2)) (.seq (.branch 5605 z8 z2) (.branch 5604 z9 z2)))) (.seq (.seq (.branch 5603 z10 z2) (.seq (.branch 5602 z11 z2) (.branch 5601 z12 z2))) (.seq (.seq (.branch 5600 z13 z2) (.block [.op .xor 5513 5529 3015,.const 6056 30])) (.seq (.repeatK 205 6056 30 z18) (.block [.op .clmul 5513 5513 5513,.op .shr 6066 5513 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5513 5513 6066,.op .clmul 5600 5600 5513,.op .shr 6066 5600 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5600 5600 6066,.op .clmul 5601 5601 5513,.op .shr 6066 5601 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5601 5601 6066,.op .clmul 5602 5602 5513,.op .shr 6066 5602 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5602 5602 6066,.op .clmul 5603 5603 5513,.op .shr 6066 5603 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5603 5603 6066,.op .clmul 5604 5604 5513,.op .shr 6066 5604 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5604 5604 6066,.op .clmul 5605 5605 5513,.op .shr 6066 5605 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5605 5605 6066,.op .clmul 5606 5606 5513,.op .shr 6066 5606 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5606 5606 6066,.op .clmul 5607 5607 5513,.op .shr 6066 5607 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5607 5607 6066,.op .clmul 5608 5608 5513,.op .shr 6066 5608 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5608 5608 6066,.op .clmul 5609 5609 5513,.op .shr 6066 5609 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5609 5609 6066,.op .clmul 5610 5610 5513,.op .shr 6066 5610 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5610 5610 6066,.op .clmul 5611 5611 5513,.op .shr 6066 5611 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5611 5611 6066]))))) (.seq (.seq (.seq (.branch 5529 z2 z20) (.seq (.block [.op .shl 6052 5601 3016,.op .xor 6052 6052 5600]) (.store 5317 6052))) (.seq (.seq (.block [.op .add 5317 5317 3006,.op .shl 6052 5603 3016,.op .xor 6052 6052 5602]) (.store 5317 6052)) (.seq (.block [.op .add 5317 5317 3006,.op .shl 6052 5605 3016,.op .xor 6052 6052 5604]) (.store 5317 6052)))) (.seq (.seq (.block [.op .add 5317 5317 3006,.op .shl 6052 5607 3016,.op .xor 6052 6052 5606]) (.seq (.store 5317 6052) (.block [.op .add 5317 5317 3006,.op .shl 6052 5609 3016,.op .xor 6052 6052 5608]))) (.seq (.seq (.store 5317 6052) (.block [.op .add 5317 5317 3006,.op .shl 6052 5611 3016,.op .xor 6052 6052 5610])) (.seq (.store 5317 6052) (.block [.op .add 5317 5317 3006,.op .add 5506 5506 5212,.op .add 5322 5322 3006]))))))
def z22:Op := .block [.const 5509 1,.op .shl 6052 5601 3016,.op .xor 5385 6052 5600,.op .shl 6052 5603 3016,.op .xor 5386 6052 5602,.op .shl 6052 5605 3016,.op .xor 5387 6052 5604,.op .shl 6052 5607 3016,.op .xor 5388 6052 5606,.op .shl 6052 5609 3016,.op .xor 5389 6052 5608,.op .shl 6052 5611 3016,.op .xor 5390 6052 5610]
def z23:Op := .seq (.seq (.seq (.seq (.seq (.block [.op .xor 5532 5506 3015]) (.load 5600 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5601 5532) (.block [.op .add 5532 5532 3006])))) (.seq (.seq (.load 5602 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5603 5532))) (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5604 5532) (.block [.op .add 5532 5532 3006]))))) (.seq (.seq (.seq (.load 5605 5532) (.block [.op .add 5532 5532 3006])) (.seq (.load 5606 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5607 5532)))) (.seq (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5608 5532) (.block [.op .add 5532 5532 3006]))) (.seq (.load 5609 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5610 5532)))))) (.seq (.seq (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5611 5532)) (.seq (.block [.op .add 5532 5532 3006,.op .add 5532 5506 5503]) (.seq (.load 5504 5532) (.block [.op .clmul 5517 5504 5505,.op .shr 6066 5517 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5517 5517 6066,.op .clmul 5537 5517 5370,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5600 5600 5537,.op .clmul 5537 5517 5371,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5601 5601 5537,.op .clmul 5537 5517 5372,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5602 5602 5537,.op .clmul 5537 5517 5373,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5603 5603 5537,.op .clmul 5537 5517 5374,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5604 5604 5537,.op .clmul 5537 5517 5375,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5605 5605 5537,.op .clmul 5537 5517 5376,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5606 5606 5537,.op .clmul 5537 5517 5377,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5607 5607 5537,.op .clmul 5537 5517 5378,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5608 5608 5537,.op .clmul 5537 5517 5379,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5609 5609 5537,.op .clmul 5537 5517 5380,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5610 5610 5537,.op .clmul 5537 5517 5381,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5611 5611 5537,.const 5529 0])))) (.seq (.seq (.branch 5611 z1 z2) (.seq (.branch 5610 z3 z2) (.branch 5609 z4 z2))) (.seq (.branch 5608 z5 z2) (.seq (.branch 5607 z6 z2) (.branch 5606 z7 z2))))) (.seq (.seq (.seq (.branch 5605 z8 z2) (.branch 5604 z9 z2)) (.seq (.branch 5603 z10 z2) (.seq (.branch 5602 z11 z2) (.branch 5601 z12 z2)))) (.seq (.seq (.branch 5600 z13 z2) (.seq (.block [.op .xor 5513 5529 3015,.const 6056 30]) (.repeatK 205 6056 30 z18))) (.seq (.block [.op .clmul 5513 5513 5513,.op .shr 6066 5513 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5513 5513 6066,.op .clmul 5600 5600 5513,.op .shr 6066 5600 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5600 5600 6066,.op .clmul 5601 5601 5513,.op .shr 6066 5601 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5601 5601 6066,.op .clmul 5602 5602 5513,.op .shr 6066 5602 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5602 5602 6066,.op .clmul 5603 5603 5513,.op .shr 6066 5603 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5603 5603 6066,.op .clmul 5604 5604 5513,.op .shr 6066 5604 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5604 5604 6066,.op .clmul 5605 5605 5513,.op .shr 6066 5605 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5605 5605 6066,.op .clmul 5606 5606 5513,.op .shr 6066 5606 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5606 5606 6066,.op .clmul 5607 5607 5513,.op .shr 6066 5607 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5607 5607 6066,.op .clmul 5608 5608 5513,.op .shr 6066 5608 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5608 5608 6066,.op .clmul 5609 5609 5513,.op .shr 6066 5609 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5609 5609 6066,.op .clmul 5610 5610 5513,.op .shr 6066 5610 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5610 5610 6066,.op .clmul 5611 5611 5513,.op .shr 6066 5611 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5611 5611 6066]) (.seq (.branch 5529 z22 z2) (.block [.op .add 5506 5506 5212]))))))
def z24:Op := .block [.op .xor 5502 5322 3015]
def z25:Op := .seq (.seq (.seq (.block [.const 5124 0]) (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5385,.op .or 5124 5124 6052,.op .add 5316 5316 3006]))) (.seq (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5386,.op .or 5124 5124 6052,.op .add 5316 5316 3006])) (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5387,.op .or 5124 5124 6052,.op .add 5316 5316 3006])))) (.seq (.seq (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5388,.op .or 5124 5124 6052,.op .add 5316 5316 3006])) (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5389,.op .or 5124 5124 6052,.op .add 5316 5316 3006]))) (.seq (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5390,.op .or 5124 5124 6052,.op .add 5316 5316 3006])) (.seq (.branch 5124 z2 z24) (.block [.op .add 5322 5322 3006]))))
def z26:Op := .seq (.block [.const 5316 9948889088,.const 5302 84192,.const 5322 0]) (.repeatK 201 5302 84192 z25)
def z27:Op := .seq (.block [.const 5506 9946791936,.const 5302 75,.const 5509 0]) (.seq (.repeatK 201 5302 75 z23) (.branch 5509 z26 z2))
def z28:Op := .block [.op .xor 5501 5322 3015,.op .xor 5502 5303 3015]
def z29:Op := .seq (.block [.op .ltu 5003 5322 5303]) (.branch 5003 z28 z2)
def z30:Op := .seq (.seq (.seq (.block [.const 5124 0]) (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5385,.op .or 5124 5124 6052,.op .add 5316 5316 3006]))) (.seq (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5386,.op .or 5124 5124 6052,.op .add 5316 5316 3006])) (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5387,.op .or 5124 5124 6052,.op .add 5316 5316 3006])))) (.seq (.seq (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5388,.op .or 5124 5124 6052,.op .add 5316 5316 3006])) (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5389,.op .or 5124 5124 6052,.op .add 5316 5316 3006]))) (.seq (.seq (.load 6052 5316) (.block [.op .xor 6052 6052 5390,.op .or 5124 5124 6052,.op .add 5316 5316 3006])) (.seq (.branch 5124 z2 z29) (.block [.op .add 5303 5303 3006]))))
def z31:Op := .seq (.block [.const 5316 9948889088,.const 5303 0]) (.repeatK 202 5302 84192 z30)
def z32:Op := .seq (.seq (.seq (.block [.const 5529 0]) (.seq (.load 5385 5506) (.block [.op .or 5529 5529 5385,.op .add 5506 5506 3006]))) (.seq (.seq (.load 5386 5506) (.block [.op .or 5529 5529 5386,.op .add 5506 5506 3006])) (.seq (.load 5387 5506) (.block [.op .or 5529 5529 5387,.op .add 5506 5506 3006])))) (.seq (.seq (.seq (.load 5388 5506) (.block [.op .or 5529 5529 5388,.op .add 5506 5506 3006])) (.seq (.load 5389 5506) (.block [.op .or 5529 5529 5389,.op .add 5506 5506 3006]))) (.seq (.seq (.load 5390 5506) (.block [.op .or 5529 5529 5390,.op .add 5506 5506 3006])) (.seq (.branch 5529 z31 z2) (.block [.op .add 5322 5322 3006]))))
def z33:Op := .seq (.block [.const 5506 9948889088,.const 5322 0,.const 5302 84192]) (.repeatK 201 5302 84192 z32)
def z34:Op := .block [.op .xor 6052 5501 3015,.op .xor 5501 5502 3015,.op .xor 5502 6052 3015,.op .xor 6052 5510 3015,.op .xor 5510 5511 3015,.op .xor 5511 6052 3015]
def z35:Op := .block [.op .clmul 5505 5505 5505,.op .shr 6066 5505 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5505 5505 6066,.op .clmul 5505 5505 5527,.op .shr 6066 5505 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5505 5505 6066,.op .sub 6056 6056 3006]
def z36:Op := .block [.op .clmul 5514 5514 5514,.op .shr 6066 5514 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5514 5514 6066,.op .clmul 5514 5514 5529,.op .shr 6066 5514 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5514 5514 6066,.op .sub 6056 6056 3006]
def z37:Op := .seq (.seq (.seq (.block [.op .add 5532 5506 5503]) (.seq (.load 5525 5532) (.block [.op .add 5532 5506 5512]))) (.seq (.load 5526 5532) (.seq (.block [.op .clmul 5539 5525 5505,.op .shr 6066 5539 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5539 5539 6066,.op .clmul 5537 5539 5519,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5537 5537 5526,.op .clmul 5518 5537 5514,.op .shr 6066 5518 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5518 5518 6066,.op .clmul 5538 5518 5517,.op .shr 6066 5538 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5538 5538 6066,.op .xor 5539 5539 5538,.op .shl 6052 5539 5522]) (.load 5504 5520)))) (.seq (.seq (.block [.op .xor 5504 5504 6052]) (.seq (.store 5520 5504) (.block [.op .shl 6052 5518 5522]))) (.seq (.seq (.load 5504 5521) (.block [.op .xor 5504 5504 6052])) (.seq (.store 5521 5504) (.block [.op .shr 6052 5522 5205,.op .add 5520 5520 6052,.op .add 5521 5521 6052,.op .xor 5522 5522 3016,.op .add 5506 5506 5212]))))
def z38:Op := .seq (.seq (.seq (.seq (.seq (.seq (.block [.const 5501 68095,.const 5502 68095,.const 5530 0,.const 5322 0,.const 5302 84192,.const 5506 9942597632,.const 5317 9948889088]) (.repeatK 201 5302 84192 z21)) (.seq (.branch 5530 z27 z33) (.block [.const 5304 9942597632,.op .mul 5510 5501 5212,.op .add 5510 5510 5304,.op .mul 5511 5502 5212,.op .add 5511 5511 5304,.op .add 5532 5510 5503]))) (.seq (.seq (.load 5504 5532) (.branch 5504 z2 z34)) (.seq (.block [.op .add 5532 5510 5503]) (.seq (.load 5527 5532) (.block [.op .add 5532 5511 5503]))))) (.seq (.seq (.seq (.load 5528 5532) (.block [.op .xor 5505 5527 3015,.const 6056 30])) (.seq (.repeatK 205 6056 30 z35) (.seq (.block [.op .clmul 5505 5505 5505,.op .shr 6066 5505 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5505 5505 6066,.op .clmul 5517 5528 5505,.op .shr 6066 5517 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5517 5517 6066,.op .xor 5532 5510 3015]) (.load 5370 5532)))) (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5371 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5372 5532) (.block [.op .add 5532 5532 3006])))))) (.seq (.seq (.seq (.seq (.load 5373 5532) (.block [.op .add 5532 5532 3006])) (.seq (.load 5374 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5375 5532)))) (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5376 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5377 5532) (.block [.op .add 5532 5532 3006]))))) (.seq (.seq (.seq (.load 5378 5532) (.block [.op .add 5532 5532 3006])) (.seq (.load 5379 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5380 5532)))) (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5381 5532)) (.seq (.block [.op .add 5532 5532 3006,.op .xor 5532 5511 3015]) (.seq (.load 5600 5532) (.block [.op .add 5532 5532 3006]))))))) (.seq (.seq (.seq (.seq (.seq (.load 5601 5532) (.block [.op .add 5532 5532 3006])) (.seq (.load 5602 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5603 5532)))) (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5604 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5605 5532) (.block [.op .add 5532 5532 3006]))))) (.seq (.seq (.seq (.load 5606 5532) (.block [.op .add 5532 5532 3006])) (.seq (.load 5607 5532) (.seq (.block [.op .add 5532 5532 3006]) (.load 5608 5532)))) (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5609 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.seq (.load 5610 5532) (.block [.op .add 5532 5532 3006])))))) (.seq (.seq (.seq (.seq (.load 5611 5532) (.block [.op .add 5532 5532 3006,.op .clmul 5537 5517 5370,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5600 5600 5537,.op .clmul 5537 5517 5371,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5601 5601 5537,.op .clmul 5537 5517 5372,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5602 5602 5537,.op .clmul 5537 5517 5373,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5603 5603 5537,.op .clmul 5537 5517 5374,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5604 5604 5537,.op .clmul 5537 5517 5375,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5605 5605 5537,.op .clmul 5537 5517 5376,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5606 5606 5537,.op .clmul 5537 5517 5377,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5607 5607 5537,.op .clmul 5537 5517 5378,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5608 5608 5537,.op .clmul 5537 5517 5379,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5609 5609 5537,.op .clmul 5537 5517 5380,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5610 5610 5537,.op .clmul 5537 5517 5381,.op .shr 6066 5537 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5537 5537 6066,.op .xor 5611 5611 5537,.const 5512 0,.const 5529 0])) (.seq (.branch 5611 z1 z2) (.seq (.branch 5610 z3 z2) (.branch 5609 z4 z2)))) (.seq (.seq (.branch 5608 z5 z2) (.branch 5607 z6 z2)) (.seq (.branch 5606 z7 z2) (.seq (.branch 5605 z8 z2) (.branch 5604 z9 z2))))) (.seq (.seq (.seq (.branch 5603 z10 z2) (.branch 5602 z11 z2)) (.seq (.branch 5601 z12 z2) (.seq (.branch 5600 z13 z2) (.block [.op .xor 5514 5529 3015,.const 6056 30])))) (.seq (.seq (.repeatK 205 6056 30 z36) (.block [.op .clmul 5514 5514 5514,.op .shr 6066 5514 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5514 5514 6066,.op .add 5532 5510 5512])) (.seq (.load 5519 5532) (.seq (.block [.op .mul 5520 5501 6116,.op .add 5520 5520 6100,.op .mul 5521 5502 6116,.op .add 5521 5521 6100,.const 5506 9946791936,.const 5302 75,.const 5522 0]) (.repeatK 201 5302 75 z37)))))))
def repair:Op := .seq (.seq (.seq (.seq (.seq (.block [.const 5316 9667870720,.const 5317 7519461376,.const 5311 772608]) (.repeatK 201 5311 772608 z0)) (.seq (.block [.const 5500 9946791936,.const 5503 0,.const 5504 0,.const 5506 9946791936,.const 5507 0,.const 5302 75]) (.repeatK 201 5302 75 z16))) (.seq (.seq (.block [.op .xor 5532 5500 3015]) (.load 5370 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.load 5371 5532)))) (.seq (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5372 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.load 5373 5532))) (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5374 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.load 5375 5532))))) (.seq (.seq (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5376 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.load 5377 5532))) (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5378 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.load 5379 5532)))) (.seq (.seq (.seq (.block [.op .add 5532 5532 3006]) (.load 5380 5532)) (.seq (.block [.op .add 5532 5532 3006]) (.load 5381 5532))) (.seq (.seq (.block [.op .add 5532 5532 3006,.op .xor 5505 5504 3015,.const 6056 30]) (.repeatK 205 6056 30 z17)) (.seq (.block [.op .clmul 5505 5505 5505,.op .shr 6066 5505 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 5505 5505 6066]) (.branch 5507 z38 z2)))))
theorem certified:Fixed repair.ir 439605373386 0 2292:=by
  exact Op.checked_fixed repair (by decide +kernel)
end Lvm6.Hybrid.Decoder.Walk.Dense.Repair
end SourceHybridDecoderRepair
section SourceHybridDecoderReconstruct
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Reconstruct
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
def z0:Op := .seq (.block [.op .add 6326 6326 3006]) (.seq (.store 6326 3015) (.block [.op .sub 6321 6321 3006]))
def z1:Op := .seq (.seq (.block [.op .add 6326 6328 5237]) (.seq (.load 6327 6326) (.block [.op .and 6327 6327 3017]))) (.seq (.seq (.store 6326 6327) (.block [.const 6321 10])) (.seq (.repeatK 202 6321 10 z0) (.block [.op .add 6328 6328 6116])))
def z2:Op := .block [.const 6011 0]
def z3:Op := .seq (.load 6118 6114) (.seq (.store 6120 6118) (.block [.op .add 6114 6114 3006,.op .add 6120 6120 3006,.op .sub 6121 6121 3006]))
def z4:Op := .block [.op .xor 6017 6017 3015]
def z5:Op := .seq (.seq (.block [.op .shr 6119 6115 3006,.op .add 6119 6119 5238,.op .add 6119 6119 6113,.op .and 6043 6115 3006,.op .shl 6043 6043 5205,.op .shl 6118 3006 6043]) (.load 6120 6119)) (.seq (.block [.op .xor 6120 6120 6118]) (.seq (.store 6119 6120) (.block [.op .add 6115 6115 3006])))
def z6:Op := .seq (.seq (.load 6120 6027) (.block [.op .add 6027 6027 3006,.op .ltu 6018 6120 6003,.op .mul 6114 6120 6116,.op .add 6114 6114 6100,.const 6121 48,.op .xor 6120 6113 3015])) (.seq (.repeatK 202 6121 48 z3) (.seq (.branch 6018 z4 z5) (.block [.op .add 6113 6113 6116,.op .sub 6123 6123 3006])))
def z7:Op := .seq (.block [.const 6011 1,.const 6102 1,.const 6103 0,.const 6104 0,.const 6106 0,.const 6107 0,.const 6105 0,.const 6116 48,.const 6117 32,.const 6115 0,.op .xor 6113 6101 3015,.op .xor 6123 6002 3015,.op .xor 6027 6004 3015]) (.repeatK 201 6123 65536 z6)
def z8:Op := .block [.op .sub 6108 6120 6103,.op .sub 6109 6120 6104]
def z9:Op := .block [.op .xor 6108 6103 3015,.op .xor 6109 6104 3015]
def z10:Op := .seq (.block [.const 6012 0,.op .sub 6120 6002 5264]) (.seq (.branch 6105 z8 z9) (.block [.op .eq 6018 6103 6104]))
def z11:Op := .block [.const 6018 0]
def z12:Op := .block [.op .sub 6110 3015 6040,.op .sub 6111 3015 6116,.op .add 6041 6108 5263,.op .sub 6041 6041 6080]
def z13:Op := .block [.op .xor 6110 6040 3015,.op .xor 6111 6116 3015,.op .add 6041 6108 6080]
def z14:Op := .block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .clmul 6072 6072 6050,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .sub 6056 6056 3006]
def z15:Op := .seq (.seq (.load 6064 6061) (.block [.op .shr 6065 6064 6063,.op .and 6065 6065 3017,.op .clmul 6062 6072 6065,.op .shr 6066 6062 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6062 6062 6066,.op .xor 6068 6062 6065,.op .shl 6068 6068 6063,.op .xor 6064 6064 6068])) (.seq (.store 6061 6064) (.block [.op .shr 6070 6063 5205,.op .add 6061 6061 6070,.op .xor 6063 6063 3016,.op .sub 6073 6073 3006]))
def z16:Op := .seq (.seq (.load 6050 6047) (.block [.op .shr 6050 6050 6043,.op .and 6050 6050 3017,.op .xor 6072 6050 3015,.const 6056 30])) (.seq (.repeatK 201 6056 30 z14) (.seq (.block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .xor 6061 6046 3015,.const 6063 0,.const 6073 96]) (.repeatK 201 6073 96 z15)))
def z17:Op := .seq (.seq (.branch 6105 z12 z13) (.block [.op .and 6043 6041 3006,.op .shl 6043 6043 5205,.op .mul 6047 6041 6040,.op .add 6047 6047 6000,.op .shr 6052 6041 3006,.op .add 6047 6047 6052,.op .mul 6046 6041 6116,.op .add 6046 6046 6101])) (.seq (.branch 6105 z16 z4) (.block [.op .xor 6057 6046 3015,.op .sub 6048 5263 6080]))
def z18:Op := .seq (.seq (.load 6065 6060) (.seq (.block [.op .shr 6065 6065 6063,.op .and 6065 6065 3017,.op .clmul 6067 6062 6065,.op .shr 6066 6067 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6067 6067 6066,.op .shl 6068 6067 6063]) (.load 6069 6061))) (.seq (.block [.op .xor 6069 6069 6068]) (.seq (.store 6061 6069) (.block [.op .shr 6070 6063 5205,.op .add 6060 6060 6070,.op .add 6061 6061 6070,.op .xor 6063 6063 3016,.op .sub 6073 6073 3006])))
def z19:Op := .seq (.seq (.block [.op .add 6047 6047 6110,.op .add 6057 6057 6111]) (.load 6062 6047)) (.seq (.block [.op .shr 6062 6062 6043,.op .and 6062 6062 3017,.op .xor 6060 6046 3015,.op .xor 6061 6057 3015,.const 6063 0,.const 6073 96]) (.seq (.repeatK 202 6073 96 z18) (.block [.op .sub 6048 6048 3006])))
def z20:Op := .block [.const 6102 2,.const 6011 1,.const 6012 0,.const 6303 0,.const 6304 0,.const 6307 0,.const 6306 1,.op .xor 6301 6001 3015,.op .xor 6302 6309 3015,.op .xor 6300 6311 3015]
def z21:Op := .block [.const 6105 1,.const 6103 0]
def z22:Op := .branch 6105 z20 z21
def z23:Op := .seq (.block [.const 6080 0,.const 6104 0,.op .add 6103 6103 5264,.op .eq 6018 6103 6002]) (.branch 6018 z22 z4)
def z24:Op := .seq (.block [.op .add 6080 6080 3006,.op .eq 6018 6080 5264]) (.branch 6018 z23 z4)
def z25:Op := .seq (.branch 6048 z4 z17) (.seq (.repeatK 201 6048 24 z19) (.branch 6048 z4 z24))
def z26:Op := .block [.const 23 13]
def z27:Op := .block [.const 23 7]
def z28:Op := .seq (.block [.const 24 0,.op .eq 5003 5160 3006]) (.branch 5003 z26 z27)
def z29:Op := .block [.const 6106 0,.op .add 6104 6104 5264]
def z30:Op := .seq (.block [.const 6107 0,.op .add 6106 6106 6117,.op .eq 6018 6106 5264]) (.branch 6018 z29 z4)
def z31:Op := .seq (.seq (.seq (.seq (.block [.op .add 6013 6108 6106,.op .mul 6034 6013 6040,.op .add 6034 6034 6000,.op .shr 6052 6109 3006,.op .add 6034 6034 6052,.op .mul 6035 6109 6116,.op .add 6035 6035 6101,.op .mul 6036 6013 6116,.op .add 6036 6036 6101,.op .add 6035 6035 6107,.op .add 6036 6036 6107,.op .xor 6027 5001 3015]) (.store 6027 6034)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6035) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6036) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6040) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6116))))) (.seq (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6116)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6008) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006,.const 6012 1,.op .add 6107 6107 5216,.op .eq 6018 6107 5248]) (.branch 6018 z30 z4)))))
def z32:Op := .block [.const 6102 3]
def z33:Op := .seq (.block [.const 6307 0,.op .add 6303 6303 5232,.op .eq 6018 6303 6302]) (.branch 6018 z32 z4)
def z34:Op := .seq (.block [.const 6304 0,.op .add 6307 6307 5264,.op .eq 6018 6307 6002]) (.branch 6018 z33 z4)
def z35:Op := .seq (.seq (.seq (.seq (.block [.op .add 6013 6301 6303,.op .mul 6034 6013 6040,.op .add 6034 6034 6000,.op .shr 6052 6307 3006,.op .add 6034 6034 6052,.op .mul 6035 6307 6116,.op .add 6035 6035 6101,.op .mul 6036 6303 6116,.op .add 6036 6036 6300,.op .add 6035 6035 6304,.op .add 6036 6036 6304,.op .xor 6027 5001 3015]) (.store 6027 6034)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 6035) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6036) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 6040) (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6116))))) (.seq (.seq (.seq (.block [.op .add 6027 6027 3006]) (.store 6027 6116)) (.seq (.block [.op .add 6027 6027 3006]) (.seq (.store 6027 3015) (.block [.op .add 6027 6027 3006])))) (.seq (.seq (.store 6027 6008) (.block [.op .add 6027 6027 3006])) (.seq (.store 6027 3015) (.seq (.block [.op .add 6027 6027 3006,.const 6012 1,.op .add 6304 6304 5216,.op .eq 6018 6304 6116]) (.branch 6018 z34 z4)))))
def z36:Op := .seq (.block [.op .eq 5003 6102 3006]) (.seq (.branch 5003 z31 z35) (.block [.op .xor 6 6034 3015,.op .xor 7 6035 3015,.op .xor 8 6036 3015,.op .xor 9 6040 3015,.op .xor 10 6116 3015,.op .xor 11 6116 3015,.const 24 1,.const 23 12]))
def z37:Op := .seq (.block [.const 5160 0,.op .eq 5003 6102 5203]) (.branch 5003 z2 z4)
def z38:Op := .seq (.seq (.branch 5160 z28 z36) (.worker)) (.seq (.block [.op .add 5160 5160 3006,.op .eq 5003 5160 5203]) (.branch 5003 z37 z4))
def z39:Op := .seq (.seq (.block [.op .eq 5003 6102 3006]) (.branch 5003 z10 z11)) (.seq (.branch 5160 z11 z4) (.branch 6018 z25 z38))
def z40:Op := .branch 6011 z39 z4
def z41:Op := .seq (.store 5300 5301) (.block [.op .add 5301 5301 3006,.op .add 5300 5300 3006])
def z42:Op := .block [.op .xor 5121 6049 3015,.op .xor 5120 5123 3015,.op .xor 5320 5122 3015,.op .xor 5321 6316 3015]
def z43:Op := .branch 5124 z42 z4
def z44:Op := .seq (.seq (.load 6316 6047) (.seq (.block [.op .shr 6316 6316 6043,.op .and 6316 6316 3017]) (.load 5123 5122))) (.seq (.block [.op .ltu 5124 5123 5120]) (.seq (.branch 6316 z43 z4) (.block [.op .add 5122 5122 3006,.op .add 6049 6049 6116,.op .add 6047 6047 6116])))
def z45:Op := .seq (.seq (.load 6060 6034) (.load 6061 6035)) (.seq (.store 6034 6061) (.seq (.store 6035 6060) (.block [.op .add 6034 6034 3006,.op .add 6035 6035 3006,.op .sub 6056 6056 3006])))
def z46:Op := .block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .clmul 6072 6072 6316,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .sub 6056 6056 3006]
def z47:Op := .seq (.seq (.block [.op .add 6047 6057 6045]) (.load 6062 6047)) (.seq (.block [.op .shr 6062 6062 6043,.op .and 6062 6062 3017,.op .xor 6060 6315 3015,.op .xor 6061 6057 3015,.const 6063 0,.const 6073 96]) (.repeatK 204 6073 96 z18))
def z48:Op := .seq (.block [.op .eq 6018 6057 6315]) (.seq (.branch 6018 z4 z47) (.block [.op .add 6057 6057 6116,.op .sub 6048 6048 3006]))
def z49:Op := .seq (.seq (.seq (.seq (.block [.op .xor 6049 5121 3015,.op .xor 6316 5321 3015]) (.load 6060 5302)) (.seq (.load 6061 5320) (.store 5302 6061))) (.seq (.seq (.store 5320 6060) (.block [.op .xor 6034 6315 3015,.op .xor 6035 6049 3015,.op .xor 6056 6116 3015])) (.seq (.repeatK 203 6056 48 z45) (.seq (.block [.op .add 5312 6315 5241,.op .shr 5311 6313 3006,.op .add 5312 5312 5311,.op .shl 5311 3006 6043]) (.load 6052 5312))))) (.seq (.seq (.seq (.block [.op .xor 6052 6052 5311]) (.store 5312 6052)) (.seq (.block [.op .xor 6072 6316 3015,.const 6056 30]) (.repeatK 203 6056 30 z46))) (.seq (.seq (.block [.op .clmul 6072 6072 6072,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066,.op .xor 6061 6315 3015,.const 6063 0,.const 6073 96]) (.repeatK 203 6073 96 z15)) (.seq (.block [.op .xor 6048 6309 3015,.op .xor 6057 6311 3015]) (.seq (.repeatK 203 6048 16096 z48) (.block [.op .add 6315 6315 6116,.op .add 6313 6313 3006,.op .sub 6314 6314 3006])))))
def z50:Op := .block [.const 6007 1,.const 6011 0,.const 6314 0]
def z51:Op := .seq (.block [.op .shr 6045 6313 3006,.op .add 6045 6045 5238,.op .and 6043 6313 3006,.op .shl 6043 6043 5205,.op .xor 6049 6315 3015,.op .add 6047 6049 6045,.op .sub 6048 6309 6313,.const 5121 0,.const 5120 4294967296,.const 5302 9940500480,.op .add 5302 5302 6313,.op .xor 5122 5302 3015]) (.seq (.repeatK 202 6048 16096 z44) (.branch 5121 z49 z50))
def z52:Op := .branch 6314 z51 z4
def z53:Op := .seq (.seq (.block [.op .shr 6045 6313 3006,.op .add 6045 6045 5238,.op .and 6043 6313 3006,.op .shl 6043 6043 5205,.op .add 6047 6328 6045]) (.load 6062 6047)) (.seq (.block [.op .shr 6062 6062 6043,.op .and 6062 6062 3017,.op .xor 6060 6315 3015,.op .xor 6061 6328 3015,.const 6063 0,.const 6073 75]) (.seq (.repeatK 203 6073 75 z18) (.block [.op .add 6315 6315 6116,.op .add 6313 6313 3006,.op .sub 6314 6314 3006])))
def z54:Op := .seq (.seq (.seq (.block [.const 6313 0,.op .xor 6314 6115 3015,.op .xor 6315 6311 3015]) (.repeatK 202 6314 6 z53)) (.seq (.block [.op .add 6326 6328 5237]) (.load 6327 6326))) (.seq (.seq (.block [.op .and 6327 6327 3017]) (.store 6326 6327)) (.seq (.block [.const 6321 10]) (.seq (.repeatK 202 6321 10 z0) (.block [.op .add 6328 6328 6116,.op .sub 6330 6330 3006]))))
def reconstruct:Op := .seq (.seq (.seq (.block [.op .xor 6328 6311 3015]) (.seq (.repeatK 201 6309 16096 z1) (.block [.const 5160 0,.const 6080 0,.const 6048 0]))) (.seq (.branch 6007 z2 z7) (.seq (.block [.const 5157 24000000]) (.repeatK 200 5157 24000000 z40)))) (.seq (.seq (.block [.const 5300 9940500480,.op .xor 5301 6001 3015]) (.seq (.repeatK 201 6309 16096 z41) (.block [.const 6313 0,.op .xor 6314 6115 3015,.op .xor 6315 6311 3015]))) (.seq (.seq (.repeatK 201 6314 6 z52) (.block [.op .xor 6328 6101 3015,.op .xor 6330 6002 3015])) (.seq (.repeatK 201 6330 65536 z54) (.block [.const 7999 1,.const 6011 0]))))
theorem certified:Fixed reconstruct.ir 2800722459176 0 27860:=by
  exact Op.checked_fixed reconstruct (by decide +kernel)
end Lvm6.Hybrid.Decoder.Walk.Dense.Reconstruct
end SourceHybridDecoderReconstruct
section SourceHybridDecoderCore
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
def coreIR:XIR := .seq Save.saveHeld.ir (.seq Solve.solve.ir (.seq Dual.dual.ir
  (.seq Repair.repair.ir Reconstruct.reconstruct.ir)))
theorem core_fixed:Fixed coreIR 222757480411628 0 92056 :=
  Save.certified.seq (Solve.certified.seq (Dual.certified.seq
    (Repair.certified.seq Reconstruct.certified)))
def atRow (i:Fin 84186):Nat:=if i.val < 68090 then i.val else i.val+6
def lane (M:Mem) (addr i:Nat) :=
  (rd M (addr+i/2) >>> (32*(i%2))) &&& 0xffffffff
def matrixBase:=2^32
def rhsBase:=2^32+3*2^30
def probeBase:=2^33+2^29
def solutionBase:=2^33+2^30
def Source (M:Mem) (A:Fin 84186→Fin 65536→H)
    (y:Fin 75→Fin 84186→H) (w:Fin 18650→Fin 12→H):Prop :=
  (∀ (i:Fin 84186) (j:Fin 65536),eval32 (lane M (matrixBase + 32768 * atRow i) j.val)=embed (A i j)) ∧
  (∀ (l:Fin 75) (i:Fin 84186),eval32 (lane M (rhsBase + 48 * atRow i) l.val)=embed (y l i)) ∧
  (∀ (i:Fin 18650) (j:Fin 12),rd M (probeBase + 12*i.val+j.val)=toWord (lift.symm (w i j)).val)
def Result (M:Mem) (m:Fin 75→Fin 65536→H):Prop :=
  ∀ (l:Fin 75) (i:Fin 65536),eval32 (lane M (solutionBase + 48*i.val) l.val)=embed (m l i)
theorem memory :
    matrixBase + 84192*32768≤rhsBase∧rhsBase + 84192*48≤2^33 ∧
    probeBase + 84192*12≤solutionBase ∧
    solutionBase + 65536*48≤solutionBase + 2^22 ∧
    solutionBase + 2^22 + 16096*48≤solutionBase + 2^23 ∧
    solutionBase + 2^24 + 2^30≤2^34:=by decide +kernel
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderCore
