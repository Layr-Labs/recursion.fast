import LogZone
import LogGuard

-- LogMask.lean
section
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
set_option maxRecDepth 3000
set_option maxHeartbeats 600000
def mask (b:Nat):=toWord (2^(min b 64) - 1)
def sameLow (b:Nat) (x y:Word):=x=(y &&& mask b)
theorem mask_mod (x:Word) (b:Nat) :
    (x &&& mask b).toNat=x.toNat % 2^(min b 64):=by
  have h:2^(min b 64) - 1 < 2^64:=by
    have:=Nat.pow_le_pow_right (by decide:0 < 2) (min_le_right b 64)
    omega
  rw [mask,BitVec.toNat_and,toNat_toWord h,Nat.and_two_pow_sub_one_eq_mod]
theorem takeWord (l:List UInt8) (h:8≤l.length) :
    ofLE l % 2^64=((packBytes l).getD 0 0).toNat∧ofLE l / 2^64=ofLE (l.drop 8):=by
  have hl:(l.take 8).length=8:=by simp [h]
  have he:=Output.ofLE_append (l.take 8) (l.drop 8)
  rw [List.take_append_drop,hl,show (256:Nat)^8=2^64 by decide] at he
  have hh:=ofLE_lt (l.take 8)
  rw [hl,show (256:Nat)^8=2^64 by decide] at hh
  rw [cr_pk_getD',Nat.mul_zero,List.drop_zero,toNat_toWord hh,he]
  omega
theorem lowSplit (l r:List UInt8) (hl:8≤l.length) (hr:8≤r.length) (b:Nat) :
    ofLE l=ofLE r % 2^b ↔
      sameLow b ((packBytes l).getD 0 0) ((packBytes r).getD 0 0) ∧
      ofLE (l.drop 8)=ofLE (r.drop 8) % 2^(b-64):=by
  rw [sameLow,← BitVec.toNat_inj,mask_mod,← (takeWord _ hl).1,← (takeWord _ hr).1,
      ← (takeWord _ hl).2,← (takeWord _ hr).2]
  rcases le_or_gt b 64 with h|h
  · rw [min_eq_left h,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h),
      Nat.sub_eq_zero_of_le h,pow_zero,Nat.mod_one]
    have:=(Nat.mod_lt (ofLE r) (by positivity:0 < 2^b)).trans_le
      (Nat.pow_le_pow_right (by decide:0 < 2) h)
    omega
  · have e:2^b=2^64 * 2^(b-64):=by rw [← pow_add,Nat.add_sub_of_le h.le]
    rw [min_eq_right h.le,Nat.mod_mod,e,← Nat.mod_mul_right_div_self]
    have hm:=Nat.mod_mod_of_dvd (ofLE r) (dvd_mul_right (2^64) (2^(b-64)))
    omega
theorem lowWords (n b:Nat) (l r:List UInt8) (hl:l.length=8*n) (hr:r.length=8*n) :
    ofLE l=ofLE r % 2^b ↔ ∀ j < n,
      sameLow (b - 64*j) ((packBytes l).getD j 0) ((packBytes r).getD j 0):=by
  induction n generalizing b l r with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl,List.length_eq_zero_iff.mp hr]
    simp [ofLE]
  | succ n ih =>
    rw [lowSplit _ _ (by omega) (by omega),ih _ _ _ (by rw [List.length_drop];omega)
      (by rw [List.length_drop];omega)]
    have e (j:Nat):b - 64 - 64*j=b - 64*(j+1):=by omega
    have drop (s:List UInt8) (j:Nat) :
        (packBytes (s.drop 8)).getD j 0=(packBytes s).getD (j+1) 0:=by
      rw [Nat.add_comm j 1]
      exact cr_pk_drop8 _ 1 _
    constructor
    · rintro ⟨h₀,hs⟩ (_|j) hj
      · simpa using h₀
      · have hh:=hs j (by omega)
        rw [e,drop,drop] at hh
        exact hh
    · intro h
      refine ⟨by simpa using h 0 (by omega),?_⟩
      intro j hj
      rw [e,drop,drop]
      exact h _ (by omega)
def Agree (b:Nat) (v w:Digest) := ∀ i < 4,
  sameLow (b-64*i) ((packBytes v.toList).getD i 0) ((packBytes w.toList).getD i 0)
open Lvm6.ProjectedShort (byte_bit word_le)
open Lvm6.ProjectedParser (trim trim_root)
theorem trim_natural (b:Nat) (v:Digest) :
    ofLE (trim b v).toList=ofLE v.toList % 2^b:=by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i < 256
  · have hd:i / 8 < 32:=by omega
    have hm:i % 8 < 8:=by omega
    rw [Nat.testBit_mod_two_pow,← word_le,← word_le]
    conv_lhs => arg 2;rw [← Nat.mod_add_div i 8]
    conv_rhs => arg 2;arg 2;rw [← Nat.mod_add_div i 8]
    rw [byte_bit _ _ hd _ hm,byte_bit _ _ hd _ hm,trim,Vector.getElem_ofFn]
    by_cases h:(i/8+1)*8≤b
    · rw [ite_eq_left h,decide_eq_true (by omega:i < b),Bool.true_and]
    by_cases h':b≤ i/8*8
    · rw [ite_eq_right h,ite_eq_left h',decide_eq_false (by omega : ¬ i < b),Bool.false_and]
      simp
    rw [ite_eq_right h,ite_eq_right h',UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,
      decide_eq_true hm,Bool.true_and,Nat.testBit_mod_two_pow]
    by_cases hlt:i < b
    · rw [decide_eq_true hlt,decide_eq_true (by omega:i%8 < b-i/8*8)]
    · rw [decide_eq_false hlt,decide_eq_false (by omega : ¬ i%8 < b-i/8*8)]
  have hlt (x:Digest):ofLE x.toList < 2^i :=
    lt_of_lt_of_le (by simpa using ofLE_lt x.toList:ofLE x.toList < 2^256)
      (Nat.pow_le_pow_right (by decide) (by omega:256≤ i))
  rw [Nat.testBit_eq_false_of_lt (hlt _),
    Nat.testBit_eq_false_of_lt ((Nat.mod_le _ _).trans_lt (hlt v))]
theorem retained_iff (b:Nat) (v w:Digest) :
    v=trim b w↔Agree b v w:=by
  rw [Agree,← lowWords 4 b v.toList w.toList (by simp) (by simp),← trim_natural]
  constructor
  · rintro rfl;rfl
  intro e
  ext i hi
  have he:=ofLE_div_mod v.toList i
  rw [e,ofLE_div_mod] at he
  simpa [List.getD_eq_getElem?_getD,hi] using he.symm
theorem full_iff (v w:Digest):v=w↔Agree 256 v w:=by
  simpa only [trim_root] using retained_iff 256 v w
end ProjectedRow.LogTree.Depth
end

-- LogDigest.lean
section
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
set_option maxRecDepth 3000
set_option maxHeartbeats 700000
local instance (b:Nat) (x y:Word):Decidable (sameLow b x y):=by
  unfold sameLow
  infer_instance
def checkWord (b i:Nat):XIR :=
  .seq (.blk [.const 163 (toWord i),.op .add 163 160 163])
    (.seq (.input 164 163)
      (.blk [.const 165 (mask (b-64*i)),.op .and 164 164 165,
        .op .or 166 (rQ0+i) (rQ0+i),.op .eq 164 166 164,.op .and 162 162 164]))
def checks (b:Nat):Nat→XIR
  | 0 => .blk [.const 162 1]
  | i+1 => .seq (checks b i) (checkWord b i)
theorem fixed_word (b i:Nat):Fixed (checkWord b i):=by
  constructor
  · simp +decide [checkWord,WF,Prim.dst]
  · simp +decide [checkWord,Lo,Prim.dst]
  · simp [checkWord,NoLoopT]
  · intro k hk
    simp [checkWord,Writes,Prim.dst]
    unfold rP rCW at hk
    omega
theorem fixed_checks (b n:Nat):Fixed (checks b n):=by
  induction n with
  | zero =>
    constructor
    · simp +decide [checks,WF]
    · simp +decide [checks,Lo]
    · exact trivial
    · intro k hk
      simp [checks,Writes,Prim.dst]
      unfold rP rCW at hk
      omega
  | succ n ih => exact ih.seq (fixed_word b n)
theorem check_frame (b n:Nat) (s:St) (hs:Inv s.M) (I:Array Word)
    (i:Nat) (hi:i≤161) :
    rd (semXIR I (checks b n) s).M i=rd s.M i:=by
  refine frame I _ s (fixed_checks b n).wf hs i (by unfold regs;omega) ?_
  induction n with
  | zero => simp [checks,Writes,Prim.dst];omega
  | succ n ih =>
    rw [checks,Writes]
    refine not_or.mpr ⟨ih,?_⟩
    simp [checkWord,Writes,Prim.dst]
    omega
theorem word_sem (b i:Nat) (I:Array Word) (s:St) (hs:Inv s.M)
    (hi:i < 4) (t:Bool) (ht:rd s.M 162=bW t) :
    rd (semXIR I (checkWord b i) s).M 162 =
      bW (t && decide (sameLow (b-64*i) (rd s.M (rQ0+i)) (I.getD (rd s.M 160 + toWord i).toNat 0))):=by
  have hm:=hs.1
  simp only [checkWord,semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,regs,rQ0] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,ht,bit_eq,bW_and,or_self_eval]
  rfl
def digestMatch (b:Nat) (I:Array Word) (s:St) (i:Nat) :=
  sameLow (b-64*i) (rd s.M (rQ0+i)) (I.getD (rd s.M 160 + toWord i).toNat 0)
theorem checks_sem (b n:Nat) (I:Array Word) (s:St) (hs:Inv s.M) (hn:n≤4) :
    ∃ t:Bool,rd (semXIR I (checks b n) s).M 162=bW t ∧
      (t=true ↔ ∀ i < n,digestMatch b I s i):=by
  induction n with
  | zero => exact ⟨true,rd_set_self (by have:=hs.1;unfold regs at this;omega),by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩:=ih (by omega)
    rw [checks,Lvm.X.semXIR_seq,word_sem _ _ _ _ (inv_sem _ (fixed_checks _ _).wf hs) hn t ht,
      check_frame _ _ _ hs _ 160 (by decide),check_frame _ _ _ hs _ (rQ0+n) (by unfold rQ0;omega)]
    refine ⟨_,rfl,?_⟩
    rw [Bool.and_eq_true,decide_eq_true_eq,he,Nat.forall_lt_succ_right]
    rfl
theorem target_at {s:St} {d:Digest} (h:targetWords s=packBytes d.toList)
    (i:Nat) (hi:i < 4):rd s.M (rQ0+i)=(packBytes d.toList).getD i 0:=by
  rw [← h]
  interval_cases i <;> rfl
theorem checks_agree {s:St} {d e:Digest} (h:Inv s.M)
    (ht:targetWords s=packBytes d.toList) (I:Array Word)
    (he : ∀ i < 4,I.getD (rd s.M 160 + toWord i).toNat 0 =
      (packBytes e.toList).getD i 0) (b:Nat) :
    rd (semXIR I (checks b 4) s).M 162≠0↔Agree b d e:=by
  obtain ⟨t,hv,hs⟩:=checks_sem b 4 I s h le_rfl
  rw [hv,bit_true,hs,Agree]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [digestMatch,he i hi,target_at ht i hi]
end ProjectedRow.LogTree.Depth
end
