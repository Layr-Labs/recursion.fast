import PackedMidBase
import PackedBridge
section SourceFrontCheckMulPair
namespace Quad.Tasks.Inner.Physical.Machine
open RecursionFast Lvm.X
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6900
def readPair (M:Mem) (i:Nat):F:=Physical.join (scalar (rd M i)) (scalar (rd M (i+1)))
def mixPair (a b:Nat):List Prim :=
  [.op .xor 9 a (a+1),.op .xor 10 b (b+1),.const 11 0xc00000000000000b]
def mulPair (d a b:Nat):List Prim :=
  mixPair a b ++ mul 12 a b ++ mul 13 (a+1) (b+1) ++ mul 14 9 10 ++ mul 15 13 11 ++
    [.op .xor d 12 15,.op .xor (d+1) 12 14]
variable {M:Mem} {a b d i:Nat}
theorem mulPair_wf (hd:16≤d):WF (.blk (mulPair d a b)):=by
  simp +decide [mulPair,mul,mixPair,WF,Prim.dst]; lia
theorem mulPair_size (d a b:Nat):sizeIR (.blk (mulPair d a b))=65:=rfl
theorem mulPair_cost (d a b n:Nat):Lvm.X.cost (.blk (mulPair d a b)) n=65:=rfl
theorem mulPair_keep (h:i < 5∨15 < i) (h₁:d≠i) (h₂:d+1≠i) :
    rd (runPrims (mulPair d a b) M) i=rd M i:=by
  apply rd_runPrims_of_not_writes
  simp [mulPair,mixPair,mul,Prim.dst]
  omega
theorem mixPair_spec (hM:Inv M) (_ha:16≤a) (hb:16≤b) :
    let N:=runPrims (mixPair a b) M
    Inv N∧(∀ i,16≤ i→ rd N i=rd M i) ∧
    scalar (rd N 9)=scalar (rd M a) + scalar (rd M (a+1)) ∧
    scalar (rd N 10)=scalar (rd M b) + scalar (rd M (b+1)) ∧
    scalar (rd N 11)=mu:=by
  have hs:256≤M.size:=hM.1
  refine ⟨inv_runPrims (by simp +decide [mixPair,Prim.dst]) hM,?_,?_⟩
  · intro i hi
    apply rd_runPrims_of_not_writes
    simp [mixPair,Prim.dst]
    lia
  · have ha':9≠b:=by lia
    have hb':9≠b+1:=by lia
    simp [mixPair,runPrims,Prim.run,ha',hb',show 9 < M.size by lia,
      show 10 < M.size by lia,show 11 < M.size by lia,XOp.eval,scalar_xor]
    rfl
theorem mulPair_spec (hM:Inv M) (hd:d+1 < M.size) (hd':16≤d) (ha:16≤a) (hb:16≤b) :
    readPair (runPrims (mulPair d a b) M) d=readPair M a * readPair M b:=by
  let A:=runPrims (mixPair a b) M
  let B:=runPrims (mul 12 a b) A
  let C:=runPrims (mul 13 (a+1) (b+1)) B
  let D:=runPrims (mul 14 9 10) C
  let E:=runPrims (mul 15 13 11) D
  obtain ⟨hA,hkeep,h9,h10,h11⟩:=mixPair_spec hM ha hb
  have hB:Inv B:=inv_runPrims (mul_wf (by decide:4≤12)) hA
  have hC:Inv C:=inv_runPrims (mul_wf (by decide:4≤13)) hB
  have hD:Inv D:=inv_runPrims (mul_wf (by decide:4≤14)) hC
  have hs:256≤M.size:=hM.1
  have h12:scalar (rd B 12)=scalar (rd M a) * scalar (rd M b):=by
    rw [show B=_ from rfl,mul_spec hA (by simp; lia) (by lia) (by lia),
      hkeep a ha,hkeep b hb]
  have h13:scalar (rd C 13)=scalar (rd M (a+1)) * scalar (rd M (b+1)):=by
    rw [show C=_ from rfl,mul_spec hB (by simp [B,A]; lia) (by lia) (by lia)]
    simp only [B,mul_keep (.inr (show 8 < a+1 by lia)) (by lia:12≠a+1),
      mul_keep (.inr (show 8 < b+1 by lia)) (by lia:12≠b+1),A,hkeep _ (by lia:16≤a+1),
      hkeep _ (by lia:16≤b+1)]
  have h14:scalar (rd D 14)=(scalar (rd M a)+scalar (rd M (a+1))) *
      (scalar (rd M b)+scalar (rd M (b+1))):=by
    rw [show D=_ from rfl,mul_spec hC (by simp [C,B,A]; lia) (by decide) (by decide)]
    simp only [C,B,mul_keep (i:=9) (by decide) (by decide:13≠9),
      mul_keep (i:=9) (by decide) (by decide:12≠9),
      mul_keep (i:=10) (by decide) (by decide:13≠10),
      mul_keep (i:=10) (by decide) (by decide:12≠10),A,h9,h10]
  have h15:scalar (rd E 15)=scalar (rd M (a+1))*scalar (rd M (b+1))*mu:=by
    rw [show E=_ from rfl,mul_spec hD (by simp [D,C,B,A]; lia) (by decide) (by decide)]
    have hx:rd D 13=rd C 13:=mul_keep (by decide) (by decide:14≠13)
    have hy:rd D 11=rd A 11:=by
      simp only [D,C,B,mul_keep (i:=11) (by decide) (by decide:14≠11),
        mul_keep (i:=11) (by decide) (by decide:13≠11),
        mul_keep (i:=11) (by decide) (by decide:12≠11)]
    rw [hx,hy,h13,h11]
  have he12:rd E 12=rd B 12:=by
    simp only [E,D,C,mul_keep (i:=12) (by decide) (by decide:15≠12),
      mul_keep (i:=12) (by decide) (by decide:14≠12),
      mul_keep (i:=12) (by decide) (by decide:13≠12)]
  have he14:rd E 14=rd D 14:=mul_keep (by decide) (by decide:15≠14)
  have he:E.size=M.size:=by simp [E,D,C,B,A]
  simp only [mulPair,runPrims_append]
  change readPair (runPrims [.op .xor d 12 15,.op .xor (d+1) 12 14] E) d=_
  simp only [readPair,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,rd_set_ne (by lia:d+1≠d),
    rd_set_ne (by lia:d≠12),rd_set_ne (by lia:d≠14),
    rd_set_self (by lia:d < E.size),rd_set_self (by simp [he,hd]:d + 1 < (E.setIfInBounds d _).size),
    scalar_xor,he12,he14,h12,h14,h15,join_mul]
  exact congrArg (Physical.join _) (add_comm _ _)
end
end Quad.Tasks.Inner.Physical.Machine
end SourceFrontCheckMulPair
section SourceV15RestoreLut
namespace Lvm6.Hybrid.Lut
open RecursionFast Lvm.X Quad.Tasks.Inner.Physical
open Decoder.Walk.Dense (eval32 eval32_xor)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
def bit (g:Word→Word) (d a n:Nat):List Prim :=
  [.const 5 (toWord (2^n)),.op .and 6 a 5,.op .eq 5 6 5,
    .const 6 (g (toWord (2^n))),.op .mul 5 5 6,.op .xor d d 5]
def partials (g:Word→Word) (d a:Nat):Nat→List Prim
  | 0 => [.const d 0]
  | n+1 => partials g d a n ++ bit g d a n
def table (g:Word→Word) (d a:Nat):List Prim:=partials g d a 64
variable {M:Mem} {d a i n:Nat}
theorem mask (x:Word) (h:n < 64) :
    x &&& toWord (2^n)=toWord (2^n)↔x.toNat.testBit n=true:=by
  have hg:2^n < (2:Nat)^64:=Nat.pow_lt_pow_right (by decide) h
  constructor
  · intro he
    have h₁:=congrArg (fun z:Word => z.toNat.testBit n) he
    simpa only [BitVec.toNat_and,Nat.testBit_and,toNat_toWord hg,Nat.testBit_two_pow,
      decide_true,Bool.and_true] using h₁
  · intro he
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj:n=j
    · subst j
      simp [BitVec.toNat_and,Nat.testBit_and,toNat_toWord hg,he]
    · simp [BitVec.toNat_and,Nat.testBit_and,toNat_toWord hg,hj]
def low (x:Word) (n:Nat):=toWord (x.toNat % 2^n)
theorem low_succ (x:Word) (hn:n < 64) :
    low x (n+1)=low x n ^^^ if x.toNat.testBit n then toWord (2^n) else 0:=by
  have h:2^n < (2:Nat)^64:=Nat.pow_lt_pow_right (by decide) hn
  have hg:2^(n+1)≤(2:Nat)^64:=Nat.pow_le_pow_right (by decide) hn
  apply BitVec.eq_of_toNat_eq
  rw [low,low,BitVec.toNat_xor,
    toNat_toWord ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le hg),
    toNat_toWord ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans h)]
  apply Nat.eq_of_testBit_eq
  intro i
  split <;> rename_i hh <;>
    simp only [toNat_toWord h,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow]
  all_goals
    by_cases hi:i=n
    · subst i; simp [hh]
    · simp [show i < n+1↔i<n by lia,Ne.symm hi]
theorem written (g:Word→Word) (d a n:Nat) (p:Prim) (hp:p∈partials g d a n) :
    p.dst=5∨p.dst=6∨p.dst=d:=by
  induction n with
  | zero => simp only [partials,List.mem_singleton] at hp; subst p; exact .inr (.inr rfl)
  | succ n ih =>
    rw [partials,List.mem_append] at hp
    rcases hp with hp|hp
    · exact ih hp
    · simp only [bit,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Prim.dst]
theorem partials_keep (g:Word→Word) (hi:i < 5∨6 < i) (hdi:d≠i) :
    rd (runPrims (partials g d a n) M) i=rd M i:=by
  apply rd_runPrims_of_not_writes
  intro p hp
  have h:=written g d a n p hp
  lia
theorem table_wf (g:Word→Word) (hd:7≤d):WF (.blk (table g d a)):=by
  intro p hp
  have h:=written g d a 64 p hp
  lia
theorem table_keep (g:Word→Word) (hi:i < 5∨6 < i) (hdi:d≠i) :
    rd (runPrims (table g d a) M) i=rd M i :=
  partials_keep g hi hdi
theorem table_length (g:Word→Word) (d a:Nat):(table g d a).length=385:=by
  have h (n:Nat):(partials g d a n).length=1 + 6*n:=by
    induction n with
    | zero => rfl
    | succ n ih => rw [partials,List.length_append,ih]; simp [bit];lia
  exact h 64
theorem bit_spec (g:Word→Word) (hm:7≤M.size) (hd:7≤d) (hd':d < M.size)
    (ha:7≤a) (hn:n < 64) :
    rd (runPrims (bit g d a n) M) d =
    rd M d ^^^ if (rd M a).toNat.testBit n then g (toWord (2^n)) else 0:=by
  simp [bit,runPrims,Prim.run,XOp.eval,show 5 < M.size by lia,show 6 < M.size by lia,
    show 5≠d by lia,show 6≠d by lia,show 5≠a by lia,hd',mask _ hn]
theorem table_spec (g:Word→Word) (hg : ∀ x y,g (x ^^^ y)=g x ^^^ g y)
    (hM:Inv M) (hd:7≤d) (hd':d < M.size) (ha:7≤a) (hne:d≠a) :
    rd (runPrims (table g d a) M) d=g (rd M a):=by
  have hz:g 0=0:=by simpa using hg 0 0
  have hs:256≤M.size:=hM.1
  have aux (n:Nat) (hn:n≤64) :
      rd (runPrims (partials g d a n) M) d=g (low (rd M a) n):=by
    induction n with
    | zero => simp [partials,runPrims,Prim.run,hd',low]; rw [Nat.mod_one]; exact hz.symm
    | succ n ih =>
      rw [partials,runPrims_append,bit_spec g (by simp;lia) hd (by simpa) ha hn,
        ih (by lia),partials_keep g (.inr ha) hne,low_succ _ hn,hg]
      split
      · rfl
      · rw [hz]
  have he:low (rd M a) 64=rd M a:=by
    apply BitVec.eq_of_toNat_eq
    rw [low,Nat.mod_eq_of_lt (rd M a).isLt,toNat_toWord (rd M a).isLt]
  exact (aux 64 le_rfl).trans (congrArg g he)
end
end Lvm6.Hybrid.Lut
end SourceV15RestoreLut
section SourceV15RestoreKernel
namespace Lvm6.Hybrid.Lut
open RecursionFast Lvm.X Quad.Tasks.Inner.Physical
open Decoder.Walk.Dense (eval32 eval32_xor)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 240000
theorem eval32_inj {a b:Word} (ha:a.toNat < 2^32) (hb:b.toNat < 2^32)
    (h:eval32 a=eval32 b):a=b:=by
  have he:(⟨a.toNat,ha⟩:Fin (2^32))=⟨b.toNat,hb⟩:=lift_injective h
  exact BitVec.eq_of_toNat_eq (show a.toNat=b.toNat from congrArg (fun i:Fin (2^32) => i.val) he)
theorem encode32_add (a b:H):encode32 (a+b)=encode32 a ^^^ encode32 b:=by
  have hxor:(encode32 a ^^^ encode32 b).toNat < 2^32:=by
    rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow (encode32_lt a) (encode32_lt b)
  apply eval32_inj (encode32_lt _) hxor
  rw [eval32_xor,eval32_encode,eval32_encode,eval32_encode,map_add]
def component (i:Fin 4) (a:Word):Word :=
  encode32 (split (Quad.Tasks.Inner.Physical.join (Machine.scalar a) 0) i)
theorem component_add (i:Fin 4) (a b:Word) :
    component i (a ^^^ b)=component i a ^^^ component i b:=by
  simp only [component,Machine.scalar_xor,← encode32_add]
  rw [show Quad.Tasks.Inner.Physical.join (Machine.scalar a + Machine.scalar b) 0 =
    Quad.Tasks.Inner.Physical.join (Machine.scalar a) 0 +
      Quad.Tasks.Inner.Physical.join (Machine.scalar b) 0 by rw [join_add,add_zero],
    map_add,Pi.add_apply]
theorem components (x y:Word) :
    split (Quad.Tasks.Inner.Physical.join (Machine.scalar x) (Machine.scalar y)) =
      ![split (Quad.Tasks.Inner.Physical.join (Machine.scalar x) 0) 0,
        split (Quad.Tasks.Inner.Physical.join (Machine.scalar x) 0) 1,
        split (Quad.Tasks.Inner.Physical.join (Machine.scalar y) 0) 0,
        split (Quad.Tasks.Inner.Physical.join (Machine.scalar y) 0) 1]:=by
  let f (x:Word):=split (Quad.Tasks.Inner.Physical.join (Machine.scalar x) 0)
  have hv (a:Word):joinBase (f a 0) (f a 1)=Machine.scalar a :=
    (join_injective (combine_split (Quad.Tasks.Inner.Physical.join (Machine.scalar a) 0))).1
  have hc:Quad.Tasks.Inner.Physical.join (Machine.scalar x) (Machine.scalar y) =
      combine ![f x 0,f x 1,f y 0,f y 1] :=
    (congrArg₂ Quad.Tasks.Inner.Physical.join (hv x) (hv y)).symm
  rw [hc,split_combine]
def limb (d a:Nat):List Prim :=
  table (component 0) d a ++ table (component 1) (d+1) a
def kernel (d a:Nat):XIR := .blk (limb d a ++ limb (d+2) (a+1))
variable {M:Mem} {d a i:Nat} {I:Array Word} {s:St}
theorem limb_wf (hd:7≤d):WF (.blk (limb d a)):=by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact table_wf (a:=a) (component 0) hd p hp
  · exact table_wf (a:=a) (component 1) (show 7≤d+1 by lia) p hp
theorem limb_keep (hi:i < 5∨6 < i) (hdi:i < d∨d+1 < i) :
    rd (runPrims (limb d a) M) i=rd M i:=by
  rw [limb,runPrims_append,table_keep _ hi (by omega),table_keep _ hi (by omega)]
theorem limb_spec (hM:Inv M) (hd:7≤d) (hd':d+1 < M.size)
    (ha:7≤a) (hne:a < d∨d+1 < a) :
    rd (runPrims (limb d a) M) d=component 0 (rd M a) ∧
    rd (runPrims (limb d a) M) (d+1)=component 1 (rd M a):=by
  rw [limb,runPrims_append]
  constructor
  · rw [table_keep _ (.inr hd) (by omega)]
    exact table_spec _ (component_add 0) hM hd (by omega) ha (by omega)
  · have hm:=inv_runPrims (table_wf (a:=a) (component 0) hd) hM
    rw [table_spec _ (component_add 1) hm (by omega) (by simpa) ha (by omega),
      table_keep _ (.inr ha) (by omega)]
theorem kernel_wf (hd:32≤d):WF (kernel d a):=by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact limb_wf (a:=a) (show 7≤d by lia) p hp
  · exact limb_wf (a:=a+1) (show 7≤d+2 by lia) p hp
theorem kernel_writes (hw:Writes (kernel d a) i) :
    i=5∨i=6∨d≤ i∧i < d + 4:=by
  obtain ⟨p,hp,h⟩:=hw
  simp only [limb,List.mem_append] at hp
  rcases hp with (hp|hp)|(hp|hp)
  · have:=written (component 0) d a 64 p hp; lia
  · have:=written (component 1) (d+1) a 64 p hp; lia
  · have:=written (component 0) (d+2) (a+1) 64 p hp; lia
  · have:=written (component 1) (d+2+1) (a+1) 64 p hp; lia
theorem kernel_keep (hi:i < 5∨6 < i) (hdi:i < d∨d+4≤ i) :
    rd (semXIR I (kernel d a) s).M i=rd s.M i:=by
  apply rd_runPrims_of_not_writes
  intro p hp he
  have h:=kernel_writes (a:=a) (d:=d) (i:=i) ⟨p,hp,he⟩
  omega
theorem kernel_cost (d a n:Nat):Lvm.X.cost (kernel d a) n=3079:=by
  simp [kernel,limb,Lvm.X.cost,table_length,blkSteps]
theorem kernel_size (d a:Nat):sizeIR (kernel d a)=3079:=by
  simp [kernel,limb,sizeIR,table_length,blkSteps]
theorem kernel_outs (d a n:Nat):outs (kernel d a) n=0:=rfl
theorem kernel_noLoopT (d a:Nat):NoLoopT (kernel d a):=True.intro
theorem read_four (M N:Mem) (d a:Nat)
    (h0:rd N d=component 0 (rd M a))
    (h1:rd N (d+1)=component 1 (rd M a))
    (h2:rd N (d+2)=component 0 (rd M (a+1)))
    (h3:rd N (d+3)=component 1 (rd M (a+1))) (i:Fin 4) :
    rd N (d+i.val)=encode32 (split (Machine.readPair M a) i):=by
  rw [Machine.readPair,components]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
theorem blk_append (I:Array Word) (s:St) (A B:List Prim) :
    (semXIR I (.blk (A ++ B)) s).M=runPrims B (runPrims A s.M):=by
  exact runPrims_append _ _ _
theorem kernel_word (hM:Inv s.M) (hd:32≤d) (hd':d+3 < s.M.size)
    (ha:32≤a) (hne:a+2≤d∨d+4≤a) (i:Fin 4) :
    rd (semXIR I (kernel d a) s).M (d+i.val) =
      encode32 (split (Machine.readPair s.M a) i):=by
  have h1:=limb_spec (M:=s.M) (d:=d) (a:=a) hM (by omega) (by omega) (by omega) (by omega)
  have hm:=inv_runPrims (limb_wf (a:=a) (show 7≤d by omega)) hM
  have h2:=limb_spec (d:=d+2) (a:=a+1) hm (by omega) (by simp; omega) (by omega) (by omega)
  rw [limb_keep (i:=a+1) (by omega) (by omega)] at h2
  rw [kernel,blk_append]
  exact read_four _ _ _ _
    ((limb_keep (i:=d) (d:=d+2) (a:=a+1) (by omega) (by omega)).trans h1.1)
    ((limb_keep (i:=d+1) (d:=d+2) (a:=a+1) (by omega) (by omega)).trans h1.2)
    h2.1 h2.2 i
theorem kernel_spec (hM:Inv s.M) (hd:32≤d) (hd':d+3 < s.M.size)
    (ha:32≤a) (hne:a+2≤d∨d+4≤a) (i:Fin 4) :
    eval32 (rd (semXIR I (kernel d a) s).M (d+i.val)) =
      embed (split (Machine.readPair s.M a) i):=by
  rw [kernel_word hM hd hd' ha hne,eval32_encode]
theorem kernel_low (hM:Inv s.M) (hd:32≤d) (hd':d+3 < s.M.size)
    (ha:32≤a) (hne:a+2≤d∨d+4≤a) (i:Fin 4) :
    (rd (semXIR I (kernel d a) s).M (d+i.val)).toNat < 2^32:=by
  rw [kernel_word hM hd hd' ha hne]
  exact encode32_lt _
end
end Lvm6.Hybrid.Lut
end SourceV15RestoreKernel
section SourceV15RestoreProd
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Probes
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks.Inner.Physical
open Machine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000
def factor (x n:Nat) (z:F):F:=(if x.testBit n then 0 else 1) + z
def part (a n:Nat):List Prim :=
  [.const 35 (toWord (2^n)),.op .and 34 100 35,.op .eq 34 34 35,
   .op .xor 34 34 cOne,.op .xor 34 34 a,.op .or 35 (a+1) (a+1)]
def next (a n:Nat):XIR := .blk (part a n ++ mulPair 32 32 34)
def slot (j:Nat):=j
def prod (a:Nat):Nat→XIR
  | 0 => .blk [.const 32 1,.const 33 0]
  | n+1 => .seq (prod a n) (next (a+2*slot n) n)
variable {x a n i:Nat} {M:Mem} {s:St} {I:Array Word}
theorem part_keep (hi:35 < i∨i < 34) :
    rd (runPrims (part a n) M) i=rd M i:=by
  apply rd_runPrims_of_not_writes
  simp [part,Prim.dst];lia
theorem part_wf:WF (.blk (part a n)):=by simp +decide [WF,part,Prim.dst]
theorem part_spec (h:Inv M) (ha:255≤a) (hn:n < 20)
    (hx:rd M 100=toWord x) (hx':x < 2^64) :
    readPair (runPrims (part a n) M) 34=factor x n (readPair M a):=by
  have hs:256≤M.size:=h.1
  have ho:rd M cOne=1:=h.2 _ (by decide)
  have hb:=Lut.mask (toWord x) (n:=n) (by lia)
  rw [toNat_toWord hx'] at hb
  simp only [readPair,part,runPrims_cons,runPrims_nil,Prim.run,XOp.eval]
  simp (disch:=first | decide | (simp only [size_set,cOne] at *;omega))
    only [rd_set_self,rd_set_ne,BitVec.or_self,hx,ho,hb,factor]
  cases hbit:x.testBit n <;>
    simp [scalar_xor,show scalar (1#64)=1 from scalar_one,Quad.Tasks.Inner.Physical.join,BitVec.xor_self,add_assoc]
theorem next_spec (h:Inv s.M) (ha:255≤a) (hn:n < 20)
    (hx:rd s.M 100=toWord x) (hx':x < 2^64) :
    readPair (semXIR I (next a n) s).M 32 =
      readPair s.M 32 * factor x n (readPair s.M a):=by
  have hm:=inv_runPrims (part_wf (a:=a) (n:=n)) h
  have hs:256≤(runPrims (part a n) s.M).size:=hm.1
  rw [next,semXIR]
  dsimp only
  rw [runPrims_append,mulPair_spec hm (by lia) (by decide) (by decide) (by decide),
    part_spec h ha hn hx hx']
  simp only [readPair,part_keep (by decide:35 < 32∨32 < 34),
    part_keep (by decide:35 < 32+1∨32+1 < 34)]
theorem next_keep (hi:35 < i) :
    rd (semXIR I (next a n) s).M i=rd s.M i:=by
  rw [next,semXIR]
  dsimp only
  rw [runPrims_append,mulPair_keep (by lia) (by lia) (by lia),part_keep (by lia)]
theorem next_kernel (a n:Nat):Kernel (next a n) 77 77:=by
  apply primitive
  simp +decide [part,mulPair,mixPair,mul,Prim.dst]
theorem prod_kernel (a n:Nat):Kernel (prod a n) (3+78*n) (3+78*n):=by
  induction n with
  | zero => exact primitive _ (by simp +decide)
  | succ n ih =>
    rw [prod,show 3+78*(n+1)=3+78*n+77+1 by lia]
    exact ih.seq (next_kernel _ _)
theorem prod_keep (hi:35 < i) :
    rd (semXIR I (prod a n) s).M i=rd s.M i:=by
  induction n with
  | zero =>
    simp (disch:=omega) only [prod,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  | succ n ih => rw [prod,semXIR_seq,next_keep hi,ih]
theorem prod_spec (h:Inv s.M) (ha:255≤a) (hn:n≤20)
    (hx:rd s.M 100=toWord x) (hx':x < 2^64) :
    readPair (semXIR I (prod a n) s).M 32 =
      ∏ j∈Finset.range n,factor x j (readPair s.M (a+2*slot j)):=by
  induction n with
  | zero =>
    have hs:256≤s.M.size:=h.1
    simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [prod,semXIR,runPrims_cons,runPrims_nil,Prim.run,readPair,rd_set_self,rd_set_ne,
       scalar_one,scalar_zero,Quad.Tasks.Inner.Physical.join,map_zero,map_one,mul_zero,add_zero,
       Finset.range_zero,Finset.prod_empty]
  | succ n ih =>
    rw [prod,semXIR_seq,next_spec (inv_sem I (prod_kernel _ _).wf h)
      (by lia) hn ((prod_keep (by decide)).trans hx) hx',ih (by lia),Finset.prod_range_succ]
    simp (disch:=omega) only [readPair,prod_keep]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Probes
end SourceV15RestoreProd
section SourceV15RestorePaint
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Probes
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks.Inner.Physical
open Machine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
def write (b i:Nat):XIR := .seq (.blk [.const 36 (toWord (b+i)),.op .add 36 101 36]) (.store 36 (40+i))
def paint (b n:Nat):=serial (write b) n
variable {b i n y:Nat} {s:St} {I:Array Word}
theorem write_kernel (b i:Nat):Kernel (write b i) 8 9:=by
  have hs:Kernel (.store 36 (40+i)) 4 5 :=
    ⟨⟨by change 36≠cTmp; decide,fun _ _ _ => trivial,fun _ => rfl,fun _ => rfl,rfl⟩,
      fun j hj hk h => by change j=4 at h;lia⟩
  exact Kernel.seq (primitive _ (by simp +decide [Prim.dst])) hs
theorem paint_kernel (b n:Nat):Kernel (paint b n) (1+n*9) (1+n*10) :=
  serial_kernel (fun _ _ => write_kernel _ _)
theorem write_spec (h:Inv s.M) (hp:rd s.M 101=toWord y) (hy:256≤y)
    (hy':y+b+n < s.M.size) (hy'':y+b+n < 2^64)
    (hi:i≠cTmp) (hj:i≠36) :
    rd (semXIR I (write b n) s).M i =
      if i=y+b+n then rd s.M (40+n) else rd s.M i:=by
  let a:List Prim:=[.const 36 (toWord (b+n)),Prim.op .add 36 101 36]
  let M:=runPrims a s.M
  have hM:Inv M:=inv_runPrims (by simp +decide [a,Prim.dst]) h
  have hm:256≤s.M.size:=h.1
  have hs:M.size=s.M.size:=by simp [M]
  have he:rd M 36=toWord (y+b+n):=by
    simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [M,a,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,rd_set_self,rd_set_ne,hp,toWord_add,Nat.add_assoc]
  have hk (j:Nat) (hj:j≠36):rd M j=rd s.M j :=
    rd_runPrims_of_not_writes (by simp [a,Prim.dst,Ne.symm hj]) _
  change rd (storeM M 36 (40+n)) i=_
  rw [rd_storeM hM he (by change 256≤_;lia) hy'' (by lia) (by decide)
    (by unfold cTmp;lia) hi,hk i hj,hk (40+n) (by lia)]
theorem paint_spec (h:Inv s.M) (hp:rd s.M 101=toWord y) (hy:256≤y)
    (hy':y+b+n≤s.M.size) (hy'':y+b+n≤2^64) (hn:n≤4)
    (hi:i≠cTmp) (hj:i≠36) :
    rd (semXIR I (paint b n) s).M i =
      if y+b≤ i∧i < y+b+n then rd s.M (40+(i-(y+b))) else rd s.M i:=by
  induction n generalizing i with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    have hb {i:Nat}:=ih (i:=i) (by omega) (by omega) (by omega)
    have h₁:rd (semXIR I (paint b n) s).M 101=toWord y :=
      (hb (i:=101) (by decide) (by decide)).trans (by rw [ite_eq_right (by omega),hp])
    change rd (semXIR I (.seq (paint b n) (write b n)) s).M i=_
    rw [semXIR_seq,write_spec (inv_sem _ (paint_kernel _ _).wf h) h₁ hy
      (by rw [size_sem];omega) (by omega) hi hj,
      hb (i:=40+n) (by unfold cTmp;omega) (by omega),ite_eq_right (by omega : ¬ (y+b≤40+n∧40+n < y+b+n)),
      hb hi hj]
    by_cases h₀:i=y+b+n
    · rw [ite_eq_left h₀,ite_eq_left (by omega:y+b≤ i∧i < y+b+(n+1)),show i-(y+b)=n by omega]
    · simp only [ite_eq_right h₀,show i < y+b+(n+1)↔i < y+b+n by omega]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Probes
end SourceV15RestorePaint
section SourceV15RestoreStage
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Probes
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks.Inner.Physical
open Machine
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6000
attribute [local instance] tower
local instance:Module H F:=tower.toModule
def Inputs (M:Mem) (a:Nat) (z:Probe.Point F 20):Prop :=
  ∀ i:Fin 20,readPair M (a+2*slot i.val)=z i
def stage (a b:Nat):XIR :=
  .seq (prod a 20) (.seq (Lut.kernel 40 32) (paint b 4))
variable {a b y i:Nat} {s:St} {I:Array Word}
variable {z:Probe.Point F 20} {x:Fin 18650}
theorem split_kernel:Kernel (Lut.kernel 40 32) 3079 3079:=by
  refine ⟨⟨Lut.kernel_wf (by decide),fun _ _ _ => trivial,
    Lut.kernel_cost _ _,Lut.kernel_outs _ _,Lut.kernel_size _ _⟩,?_⟩
  intro i hi _ hw
  have:=Lut.kernel_writes hw; lia
theorem stage_kernel (a b:Nat):Kernel (stage a b) 4681 4685 :=
  (prod_kernel a 20).seq (split_kernel.seq (paint_kernel b 4))
theorem value_eq (h:Inv s.M) (ha:255≤a) (hv:Inputs s.M a z)
    (hx:rd s.M 100=toWord x.val) :
    readPair (semXIR I (prod a 20) s).M 32=Compress.value cells z x:=by
  have hh:x.val < 2^64:=by lia
  rw [prod_spec h ha (by decide) hx hh,← Fin.prod_univ_eq_prod_range,
    Compress.value,Probe.poly,map_sum,Finset.sum_eq_single (Bit.index 20 (Fin.castLE (by decide) x))]
  · rw [map_mul,cells,ite_eq_left rfl,MvPolynomial.eval_C,one_mul,map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hv j]
    change factor x.val j.val (z j) =
      MvPolynomial.eval z (Probe.factor j (x.val.testBit j.val))
    cases hbit:x.val.testBit j.val <;>
      simp [factor,Probe.factor,hbit,CharTwo.neg_eq]
  · intro j _ hj; simp [cells,hj]
  · simp
structure Four (M N:Mem) (d:Nat) (v:F):Prop where
  words : ∀ i:Fin 4,rd N (d+i.val)=Lut.encode32 (split v i)
  keep : ∀ i,100≤ i→(i < d∨d+4≤ i)→ rd N i=rd M i
theorem sem_three (I:Array Word) (p q r:XIR) (s:St) :
    semXIR I (.seq p (.seq q r)) s=semXIR I r (semXIR I q (semXIR I p s)):=rfl
theorem stage_spec (h:Inv s.M) (ha:255≤a) (hv:Inputs s.M a z)
    (hx:rd s.M 100=toWord x.val) (hp:rd s.M 101=toWord y)
    (hy:256≤y) (hy':y+b+4≤s.M.size) (hy'':y+b+4≤2^64) :
    Four s.M (semXIR I (stage a b) s).M (y+b) (Compress.value cells z x):=by
  let t:=semXIR I (prod a 20) s
  let u:=semXIR I (Lut.kernel 40 32) t
  have ht:Inv t.M:=inv_sem I (prod_kernel _ _).wf h
  have hu:Inv u.M:=inv_sem I split_kernel.wf ht
  have hs:256≤t.M.size:=ht.1
  have hs':u.M.size=s.M.size:=by simp only [u,t,size_sem]
  have hk (i:Nat) (hi:100≤ i):rd u.M i=rd s.M i :=
    (Lut.kernel_keep (by lia) (by lia)).trans (prod_keep (by lia))
  have hp':rd u.M 101=toWord y:=(hk _ (by decide)).trans hp
  have hw {i:Nat}:=paint_spec (i:=i) (b:=b) (n:=4) (I:=I) hu hp' hy
    (by rw [hs'];exact hy') hy'' le_rfl
  rw [stage,sem_three]
  constructor
  · intro i
    rw [hw (by unfold cTmp; lia) (by lia),ite_eq_left (by lia),Nat.add_sub_cancel_left]
    exact (Lut.kernel_word ht (by decide) (by lia) (by decide) (by decide) i).trans
      (congrArg (fun v => Lut.encode32 (split v i)) (value_eq h ha hv hx))
  · intro i hi hd
    rw [hw (by unfold cTmp;lia) (by lia),ite_eq_right (by lia),hk i hi]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Probes
end SourceV15RestoreStage
section SourceV15RestoreExpand
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Probes
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks.Inner.Physical
open Machine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6000
def src:=2^33 + 886
structure Sources (M:Mem) (z:Probe.Triple F 20):Prop where
  first:Inputs M src z.1
  middle:Inputs M (src+40) z.2.1
  last:Inputs M (src+80) z.2.2
def expand:XIR :=
  .seq (stage src 0) (.seq (stage (src+40) 4) (stage (src+80) 8))
theorem expand_kernel:Kernel expand 14045 14057 :=
  (stage_kernel _ _).seq ((stage_kernel _ _).seq (stage_kernel _ _))
variable {a x:Nat} {s:St} {I:Array Word}
variable {M N:Mem} {z:Probe.Triple F 20}
theorem move {p:Probe.Point F 20} (h:Inputs M a p)
    (ha:src≤a) (ha':a≤src+80) (hk : ∀ j,255≤j→j < dst→ rd N j=rd M j) :
    Inputs N a p:=by
  intro i
  have hm:slot i.val < 20:=by exact i.isLt
  rw [readPair,hk _ (by unfold src at *;lia) (by unfold src dst at *;lia),
    hk (a+2*slot i.val+1) (by unfold src at *;lia) (by unfold src dst at *;lia)]
  exact h i
theorem Sources.move (h:Sources M z) (hk : ∀ j,255≤j→j < dst→ rd N j=rd M j) :
    Sources N z:=⟨Probes.move h.first le_rfl (by lia) hk,
      Probes.move h.middle (by lia) (by lia) hk,Probes.move h.last (by lia) le_rfl hk⟩
theorem results_of_three (x:Fin 18650) (z:Probe.Triple F 20) (M N P Q:Mem)
    (ha:Four M N (dst+12*x.val+0) (Compress.value cells z.1 x))
    (hb:Four N P (dst+12*x.val+4) (Compress.value cells z.2.1 x))
    (hc:Four P Q (dst+12*x.val+8) (Compress.value cells z.2.2 x)):Results Q z x:=by
  have hd:256≤dst:=by decide
  intro i
  unfold weights Compress.checks
  refine Fin.addCases (m:=4) (n:=8) ?_ ?_ i
  · intro j
    rw [Fin.append_left,Fin.val_castAdd,hc.keep _ (by lia) (.inl (by lia)),
      hb.keep _ (by lia) (.inl (by lia))]
    exact ha.words _
  · intro l
    refine Fin.addCases (m:=4) (n:=4) ?_ ?_ l
    · intro j
      rw [Fin.append_right,Fin.append_left,Fin.val_natAdd,Fin.val_castAdd,
        hc.keep _ (by lia) (.inl (by lia)),← Nat.add_assoc]
      exact hb.words _
    · intro j
      rw [Fin.append_right,Fin.append_right,Fin.val_natAdd,Fin.val_natAdd,
        ← Nat.add_assoc 4 4,← Nat.add_assoc]
      exact hc.words _
theorem expand_spec (h:Inv s.M) (hs:2^34≤s.M.size) (hv:Sources s.M z)
    (hx:rd s.M 100=toWord x) (hp:rd s.M 101=toWord (dst+12*x))
    (hx':x < 18650) :
    let u:=semXIR I expand s
    Results u.M z ⟨x,hx'⟩ ∧
    ∀ i,100≤ i→(i < dst+12*x∨dst+12*x+12≤ i)→ rd u.M i=rd s.M i:=by
  let k:Fin 18650:=⟨x,hx'⟩
  let t:=semXIR I (stage src 0) s
  let u:=semXIR I (stage (src+40) 4) t
  let v:=semXIR I (stage (src+80) 8) u
  have hd:256≤dst:=by decide
  have hs':dst+12*x+12≤2^34:=by unfold dst; lia
  have h₁:=stage_spec (x:=k) (I:=I) (b:=0) h (by decide) hv.first hx hp
    (by lia) (by lia) (by lia)
  have ft (i) (hi:100≤ i) (hi':i < dst):rd t.M i=rd s.M i:=h₁.keep i hi (.inl (by lia))
  have h₂:=stage_spec (x:=k) (I:=I) (b:=4) (inv_sem _ (stage_kernel _ _).wf h) (by decide)
    (hv.move fun j hj => ft j (by lia)).middle ((ft 100 (by decide) (by decide)).trans hx)
    ((ft 101 (by decide) (by decide)).trans hp) (by lia) (by rw [size_sem];lia) (by lia)
  have fu (i) (hi:100≤ i) (hi':i < dst):rd u.M i=rd s.M i :=
    (h₂.keep i hi (.inl (by lia))).trans (ft i hi hi')
  have h₃:=stage_spec (x:=k) (I:=I) (b:=8)
    (inv_sem _ (stage_kernel _ _).wf (inv_sem _ (stage_kernel _ _).wf h)) (by decide)
    (hv.move fun j hj => fu j (by lia)).last ((fu 100 (by decide) (by decide)).trans hx)
    ((fu 101 (by decide) (by decide)).trans hp) (by lia) (by rw [size_sem,size_sem];lia) (by lia)
  rw [expand,sem_three]
  exact ⟨results_of_three _ z _ _ _ _ h₁ h₂ h₃,
    fun i hi hr => (h₃.keep i hi (by lia)).trans
      ((h₂.keep i hi (by lia)).trans (h₁.keep i hi (by lia)))⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Probes
end SourceV15RestoreExpand
section SourceV15RestoreLoop
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Probes
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks.Inner.Physical
open Machine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
def inc:XIR := .blk [.const 120 (toWord 12),.op .add 101 101 120,.op .add 100 100 cOne]
def body:XIR := .seq expand inc
def start:XIR := .blk [.const 100 0,.const 101 (toWord dst),.const 102 18650]
def ir:XIR := .seq start (.loopK 199 102 18650 body)
theorem inc_kernel:Kernel inc 5 5:=primitive _ (by simp +decide)
theorem body_kernel:Kernel body 14051 14063:=expand_kernel.seq inc_kernel
theorem start_kernel:Kernel start 5 5:=primitive _ (by simp +decide)
theorem fixed:Fixed ir 262107114 0 14080:=by
  have hl:Fixed (.loopK 199 102 18650 body) 262107108 0 14074:=by
    refine ⟨⟨by decide,by decide,body_kernel.clear _ (by decide) (by decide),body_kernel.wf⟩,
      fun I k _ _ _ => body_kernel.loops I k _,?_,?_,?_⟩
    · intro k; rw [cost,body_kernel.cost_eq]; rfl
    · intro k; rw [outs,body_kernel.outs_eq,Nat.mul_zero]
    · rw [sizeIR,body_kernel.size_eq]
  exact start_kernel.toFixed.seq hl
variable {x i n:Nat} {s:St} {I:Array Word} {z:Probe.Triple F 20}
theorem inc_keep (hi:255≤ i) :
    rd (semXIR I inc s).M i=rd s.M i:=by
  simp (disch:=omega) only [inc,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem inc_spec (h:Inv s.M) (hx:rd s.M 100=toWord x)
    (hp:rd s.M 101=toWord (dst+12*x)) :
    rd (semXIR I inc s).M 100=toWord (x+1) ∧
    rd (semXIR I inc s).M 101=toWord (dst+12*(x+1)):=by
  have hs:256≤s.M.size:=h.1
  have ho:rd s.M cOne=toWord 1:=h.2 _ (by decide)
  simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
    [inc,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,rd_set_ne,rd_set_self,ho,hx,hp,
     toWord_add,Nat.mul_add,Nat.mul_one,Nat.add_assoc,and_self]
def tick (I:Array Word) (s:St):=decS 199 (semXIR I body s)
def rest (I:Array Word) (n:Nat) (s:St):=iterL (semXIR I body) 199 n s
theorem read_after_seq (p q:XIR) (hi:199≠i) :
    rd (decS 199 (semXIR I (.seq p q) s)).M i=rd (semXIR I q (semXIR I p s)).M i :=
  rd_decS hi _
theorem tick_read (hi:199≠i) :
    rd (tick I s).M i=rd (semXIR I inc (semXIR I expand s)).M i :=
  read_after_seq expand inc hi
theorem tick_keep (hi:255≤ i) :
    rd (tick I s).M i=rd (semXIR I expand s).M i :=
  (tick_read (Bounds.apart hi)).trans (inc_keep (I:=I) hi)
theorem repeat_spec (h:Inv s.M) (hs:2^34≤s.M.size) (hv:Sources s.M z)
    (hx:rd s.M 100=toWord x) (hp:rd s.M 101=toWord (dst+12*x))
    (hn:x+n=18650) :
    let u:=rest I n s
    (∀ j:Fin 18650,x≤j.val→Results u.M z j) ∧
    ∀ i,255≤ i→(i < dst+12*x∨dst+12*18650≤ i)→ rd u.M i=rd s.M i:=by
  induction n generalizing x s with
  | zero => exact ⟨fun j hj => (by lia),fun _ _ _ => rfl⟩
  | succ n ih =>
    let t:=semXIR I expand s
    let u:=tick I s
    have hd:256≤dst:=by decide
    have hex:=expand_spec (I:=I) h hs hv hx hp (by lia)
    have hu:Inv u.M:=inv_decS (inv_sem _ body_kernel.wf h) (by decide)
    have hs':2^34≤u.M.size:=by simpa only [u,tick,size_decS,size_sem] using hs
    have hk : ∀ i,255≤ i→(i < dst+12*x∨dst+12*x+12≤ i)→ rd u.M i=rd s.M i :=
      fun i hi h' => (tick_keep hi).trans (hex.2 _ (by lia) h')
    have hv':Sources u.M z:=hv.move fun i hi hi' =>
      hk i hi (.inl (by lia))
    have ht:Inv t.M:=inv_sem I expand_kernel.wf h
    have hp':=inc_spec (I:=I) ht ((hex.2 100 le_rfl (.inl (by lia))).trans hx)
      ((hex.2 101 (by decide) (.inl (by lia))).trans hp)
    have hx':rd u.M 100=toWord (x+1) :=
      (tick_read (by decide:199≠100)).trans hp'.1
    have hp'':rd u.M 101=toWord (dst+12*(x+1)) :=
      (tick_read (by decide:199≠101)).trans hp'.2
    have hh:=ih hu hs' hv' hx' hp'' (by lia)
    rw [rest,iterL]
    constructor
    · intro j hj
      by_cases he:x+1≤j.val
      · exact hh.1 j he
      · have h₀:j=⟨x,by lia⟩:=Fin.ext (by simp;lia)
        rw [h₀]
        intro l
        exact (hh.2 _ (by simp;lia) (.inl (by simp; lia))).trans
          ((tick_keep (by lia)).trans (hex.1 l))
    · intro i hi hr
      exact (hh.2 i hi (by lia)).trans (hk i hi (by lia))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Probes
end SourceV15RestoreLoop
section SourceV15RestoreProbes
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Probes
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks.Inner.Physical
open Machine Quad.Tasks.V15
open SuffixCheckBridge (iso)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6000
variable {M:Mem} {I:Array Word} {s:St} {z:Probe.Triple F 20}
theorem count_start (hs:256≤M.size) (hr:rd M 102=18650) :
    (rd (entryK 199 102 18650 M) 199).toNat=18650:=by
  simp (disch:=first | decide | omega | (simp only [size_set,cTmp];omega)) only
    [entryK,rd_set_self,rd_set_ne,hr,show XOp.ltu.eval 18650 18650=0 by decide,ite_true]
  decide
theorem start_spec (h:Inv s.M) :
    let t:=semXIR I start s
    rd t.M 100=toWord 0∧rd t.M 101=toWord (dst+12*0) ∧
      rd t.M 102=18650∧(∀ i,255≤ i→ rd t.M i=rd s.M i):=by
  have hs:256≤s.M.size:=h.1
  refine ⟨?_,?_,?_,?_⟩
  · simp (disch:=first | decide | omega) only [start,semXIR,runPrims_cons,runPrims_nil,
      Prim.run,rd_set_self,rd_set_ne]
    rfl
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [start,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,Nat.mul_zero,Nat.add_zero]
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [start,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
  · intro i hi
    simp (disch:=omega) only [start,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
def Good (M N:Mem) (z:Probe.Triple F 20):Prop :=
    (∀ i:Fin 18650,Results N z i) ∧
    ∀ i,255≤ i→(i < dst∨dst+12*18650≤ i)→ rd N i=rd M i
theorem loop_spec (h:Inv s.M) (hs:2^34≤s.M.size) (hv:Sources s.M z)
    (hx:rd s.M 100=toWord 0) (hp:rd s.M 101=toWord (dst+12*0)) (hn:rd s.M 102=18650) :
    Good s.M (semXIR I (.loopK 199 102 18650 body) s).M z:=by
  let t:St:=⟨entryK 199 102 18650 s.M,s.o⟩
  have ht:Inv t.M:=inv_entryK (K:=18650) (n:=102) h (by decide:4 < 199)
  have he:2^34≤t.M.size:=by simpa only [t,size_entryK] using hs
  have hk (i:Nat) (hi:255≤ i):rd t.M i=rd s.M i :=
    entryK_frame _ (by lia) (by unfold cTmp;lia)
  have hv':Sources t.M z:=hv.move fun i hi _ => hk i hi
  have h₀:rd t.M 100=toWord 0:=(entryK_frame _ (by decide) (by decide)).trans hx
  have h₁:rd t.M 101=toWord (dst+12*0):=(entryK_frame _ (by decide) (by decide)).trans hp
  have hh:=repeat_spec (I:=I) ht he hv' h₀ h₁ (by decide:0 + 18650=18650)
  rw [semXIR,count_start h.1 hn]
  exact ⟨fun i => hh.1 i (Nat.zero_le _),fun i hi hr => (hh.2 i hi hr).trans (hk i hi)⟩
theorem spec (h:Inv s.M) (hs:2^34≤s.M.size) (hv:Sources s.M z) :
    (∀ i:Fin 18650,Results (semXIR I ir s).M z i) ∧
    ∀ i,255≤ i→(i < dst∨dst+12*18650≤ i)→ rd (semXIR I ir s).M i=rd s.M i:=by
  obtain ⟨hx,hp,hn,hk⟩:=start_spec (I:=I) h
  have hu:=loop_spec (I:=I) (inv_sem I start_kernel.wf h) (by rw [size_sem]; exact hs)
    (hv.move fun i hi _ => hk i hi) hx hp hn
  rw [ir,semXIR_seq]
  exact ⟨hu.1,fun i hi hr => (hu.2 i hi hr).trans (hk i hi)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Probes
end SourceV15RestoreProbes
