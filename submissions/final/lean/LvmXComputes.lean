import LvmXDsl
import RecursionFast.Library.WitnessSending
-- Ported from `flock-recursive` `FRXComputes.lean` (rf-k kk/base 8bff272b) for lvm (WP-3): namespace
-- `Lvm.X`; the proof size `pz` is a parameter (no `FRFormat`), the SNARK kind byte is `'S'`, and the
-- memory and fuel are lvm's (BLUEPRINT §6.3: `2^25 + 3 t` words, fuel `2^46 + 2^13 t`).


section LvmXProg
namespace Lvm.X
open RecursionFast
inductive Safe (I:Array Word) (t:ℕ):XIR→Prop
  | blk (ps):Safe I t (.blk ps)
  | load (d a):Safe I t (.load d a)
  | store (a v):Safe I t (.store a v)
  | input (d a):Safe I t (.input d a)
  | out (v):Safe I t (.out v)
  | seq {p q}:Safe I t p→Safe I t q→Safe I t (.seq p q)
  | ite {c p q}:Safe I t p→Safe I t q→Safe I t (.ite c p q)
  | loopK {c n K b}:Safe I t b→Safe I t (.loopK c n K b)
  | loopT {pre c n cap b}:Safe I t pre →
      (∀ s:St,Inv s.M→(rd (semXIR I pre s).M n).toNat≤cap.eval t)→Safe I t b →
      Safe I t (.seq pre (.loopT c n cap b))
theorem rd_entryT {c n:ℕ} {M:Mem} (hc:c < M.size):rd (entryT c n M) c=rd M n:=by
  simp only [entryT,eval_or,BitVec.or_self,rd_set_self hc]
theorem boundsOk_of_safe {I:Array Word} {t:ℕ} {P:XIR} (h:Safe I t P) :
    WF P → ∀ s:St,Inv s.M→BoundsOk I t P s:=by
  induction h with
  | blk | load | store | input | out => intro _ _ _; trivial
  | seq _ _ ihp ihq => intro hP s hM; exact ⟨ihp hP.1 s hM,ihq hP.2 _ (inv_sem I hP.1 hM)⟩
  | ite _ _ ihp ihq =>
    intro hP s hM; simp only [BoundsOk]; split
    · exact ihq hP.2 s hM
    · exact ihp hP.1 s hM
  | @loopK c n K b _ ih =>
    intro hP s hM j _
    have h0:Inv (entryK c n K s.M):=inv_of_frame hM (size_entryK ..)
      fun i hi => entryK_frame _ (Nat.ne_of_gt (Nat.lt_trans hi hP.1.1)) (Nat.ne_of_gt hi)
    exact ih hP.2.2.2 _ (iterL_inv (Nat.le_of_lt hP.1.1)
      (fun s' h' => inv_sem I hP.2.2.2 h') j _ (by with_reducible exact h0))
  | @loopT pre c n cap b _ hcnt _ ihpre ihb =>
    intro hP s hM
    refine ⟨ihpre hP.1 s hM,?_⟩
    have hM':=inv_sem I hP.1 hM
    have hP2:=hP.2
    have hc:c < (semXIR I pre s).M.size:=by have:=hM'.1; have:=hP2.2.1; (clear hM hM' hP hP2 hcnt ihb ihpre; omega)
    have h0:Inv (entryT c n (semXIR I pre s).M):=inv_of_frame hM' (size_entryT ..)
      fun i hi => entryT_frame _ (Nat.ne_of_gt (Nat.lt_trans hi hP2.1.1))
    refine ⟨by rw [rd_entryT hc]; exact hcnt s hM,fun j _ => ?_⟩
    exact ihb hP2.2.2.2 _ (iterL_inv (Nat.le_of_lt hP2.1.1)
      (fun s' h' => inv_sem I hP2.2.2.2 h') j _ (by with_reducible exact h0))
                        def rA:ℕ:=64
                           def rLen:ℕ:=65
                         def rK:ℕ:=66
                                              def rCnt:ℕ:=67
                def rT:ℕ:=68
                      def rW:ℕ:=69
                          def rPos:ℕ:=70
                               def rC:ℕ:=71
                             def rB0:ℕ:=72
                                              def rIsK:ℕ:=73
                               def rIsSz:ℕ:=74
def readAt (d pos:ℕ):XIR := .seq (.blk [.const rA (BitVec.ofNat 64 pos)]) (.input d rA)
def ceil8 (w:Word):Word:=(w >>> 3) + (if (0:Word) < (w &&& 7) then 1 else 0)
def wCntPs:List Prim :=
  [.const rK 3,.op .shr rCnt rLen rK,.const rK 7,.op .and rT rLen rK,.const rK 0,
   .op .ltu rT rK rT,.op .add rCnt rCnt rT,.const rPos 5]
def wPre:XIR := .seq (readAt rLen 4) (.blk wCntPs)
def wBody:XIR := .seq (.input rW rPos) (.seq (.out rW) (.blk [.op .add rPos rPos cOne]))
def wIR:XIR := .seq wPre (.loopT rC rCnt ⟨0,1,1⟩ wBody)
def kindS:Word:=0x53
def kindPs (pz:ℕ):List Prim :=
  [.const rK 0xFF,.op .and rB0 rB0 rK,.const rK kindS,.op .eq rIsK rB0 rK,
   .const rK (BitVec.ofNat 64 pz),.op .eq rIsSz rLen rK]
def parseIR (pz:ℕ):XIR := .seq (readAt rLen 4) (.seq (readAt rB0 5) (.blk (kindPs pz)))
def extIRWith (pz:ℕ) (dec:XIR):XIR :=
  .seq (parseIR pz) (.ite rIsK (.ite rIsSz dec (.blk [])) wIR)
def memX:ℕ:=33554432
def mpwX:ℕ:=3
def fuelBase:ℕ:=2 ^ 46
def fuelPerWord:ℕ:=2 ^ 13
def fuel (t:ℕ):ℕ:=fuelBase + fuelPerWord * t
def decBudget (t:ℕ):ℕ:=fuelBase - 2 ^ 26 + (fuelPerWord - 16) * t
structure DecOk (pz:ℕ) (dec:XIR):Prop where
  pz_lt:pz < 2 ^ 64
  wf:WF dec
  safe : ∀ c (π:Proof) (L:Log),π.size=pz→(∀ e∈L,e.1.size < 2 ^ 64) →
    (extractorInput c π L).length≤2 ^ 64 →
    Safe (extractorInput c π L).toArray (extractorInput c π L).length dec
  cost : ∀ t,cost dec t≤decBudget t
  outs : ∀ t,outs dec t≤outCap
  size:sizeIR dec≤2 ^ 19
def extWith (pz:ℕ) (dec:XIR):XProg:=toProg memX mpwX (extIRWith pz dec)
theorem wf_extIRWith {pz:ℕ} {dec:XIR} (h:WF dec):WF (extIRWith pz dec):=by
  simp +decide only [extIRWith,parseIR,readAt,kindPs,wIR,wPre,wCntPs,wBody,WF,Writes,Prim.dst,
    List.mem_cons,List.mem_nil_iff,rA,rLen,rK,rCnt,rT,rW,rPos,rC,rB0,rIsK,rIsSz,regs,
    cTmp,cOne,h,forall_eq_or_imp,exists_eq_or_imp,forall_eq,exists_eq_left,or_false,and_true,true_and,false_or,or_self,IsEmpty.forall_iff,not_false_eq_true,implies_true]
theorem cost_extIRWith (pz:ℕ) (dec:XIR) (t:ℕ) :
    cost (extIRWith pz dec) t=21 + max (max (cost dec t) 1 + 1) (23 + 8 * t):=by
  simp +decide only [extIRWith,parseIR,readAt,kindPs,wIR,wPre,wCntPs,wBody,cost,blkSteps,
    List.length_cons,List.length_nil,Aff.eval,Nat.div_one,↓reduceIte,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,
    Nat.zero_add,Nat.one_mul]
  omega
theorem sizeIR_extIRWith (pz:ℕ) (dec:XIR):sizeIR (extIRWith pz dec)=53 + sizeIR dec:=by
  simp only [extIRWith,parseIR,readAt,kindPs,wIR,wPre,wCntPs,wBody,sizeIR,blkSteps,
    List.length_cons,List.length_nil]
  norm_num; (clear * - dec; omega)
theorem fuel_covers {pz:ℕ} {dec:XIR} (h : ∀ t,cost dec t≤decBudget t) (t:ℕ) :
    memX + mpwX * t + cost (extIRWith pz dec) t + 8≤fuel t:=by
  have:=h t
  rw [cost_extIRWith]
  simp only [memX,mpwX,fuel,fuelBase,fuelPerWord,decBudget] at *
  (clear * - this; omega)
theorem fuel_le_budget (t:ℕ):fuel t≤extractorBudget t:=by
  simp only [fuel,fuelBase,fuelPerWord,extractorBudget]; (clear * - t; omega)
theorem size_extWith {pz:ℕ} {dec:XIR} (h:sizeIR dec≤2 ^ 19) :
    (extWith pz dec).body.size≤progCap:=by
  simp only [extWith,toProg,size_compile,sizeIR,sizeIR_extIRWith,initPs,blkSteps,
    List.length_cons,List.length_nil,progCap]
  norm_num; (clear * - dec h; omega)
end Lvm.X
end LvmXProg
section LvmXComputesS
namespace Lvm.X
open RecursionFast
def den (mem mpw:ℕ) (P:XIR) (inp:List Word):List Word :=
  (semXIR inp.toArray P (initSt (mem + mpw * inp.length))).o.toList
def Eden (mem mpw:ℕ) (P:XIR):Digest→Proof→Log→Option Wit :=
  fun c π L => decodeWit (den mem mpw P (extractorInput c π L))
theorem den_of_run {mem mpw:ℕ} {P:XIR} {inp:List Word} {f:ℕ} {o:List Word}
    (hmem:regs≤mem) (hP:WF P) (h:(toProg mem mpw P).run inp f=some o) :
    o=den mem mpw P inp:=by
  have hr:=runs_body (I:=inp.toArray) P (m:=mem + mpw * inp.length) (by (clear * - hmem; omega)) hP
  have hm:(toProg mem mpw P).memFor inp.length=mem + mpw * inp.length:=rfl
  have hle:(toProg mem mpw P).memFor inp.length≤f:=by
    by_contra hlt
    rw [XProg.run_lt_mem (by (clear * - hlt; omega))] at h; cases h
  generalize steps inp.toArray P (initSt (mem + mpw * inp.length)) + 8=n at hr
  have h1:(toProg mem mpw P).run inp (f + (mem + mpw * inp.length + n)) =
      some (den mem mpw P inp) :=
    XProg.run_of_runs (p:=toProg mem mpw P) (by rw [hm]; exact hr) (by (clear * - hm; omega))
  rw [XProg.run_eq hle] at h
  rw [XProg.run_eq (by (clear * - hm; omega)),show f + (mem + mpw * inp.length + n) -
      (toProg mem mpw P).memFor inp.length=f - (toProg mem mpw P).memFor inp.length +
        (mem + mpw * inp.length + n) by (clear * - hm hle; omega),XStmt.exec_mono h] at h1
  exact Option.some.inj h1
theorem computes_Eof {mem mpw:ℕ} {P:XIR} (fuel:ℕ→ℕ) (hmem:regs≤mem) (hP:WF P)
    (h : ∀ c (π:Proof) (L:Log),π.size≤8 * outCap→(∀ e∈L,e.1.size < 2 ^ 64) →
      (extractorInput c π L).length≤2 ^ 64 →
      ∃ o,(toProg mem mpw P).run (extractorInput c π L) (fuel (extractorInput c π L).length) =
        some o∧o.length≤outCap) :
    Computes (toProg mem mpw P) (Eden mem mpw P) fuel:=by
  intro c π L h1 h2 h3
  obtain ⟨o,ho,hl⟩:=h c π L h1 h2 h3
  exact ⟨o,ho,hl,by rw [den_of_run hmem hP ho]; rfl⟩
theorem toNat_ceil8 {a:ℕ} (h:a < 2 ^ 64):(ceil8 (toWord a)).toNat=(a + 7) / 8:=by
  have h7:(toWord a &&& 7).toNat=a % 8:=by
    rw [BitVec.toNat_and,toNat_toWord h,show (7:Word).toNat=2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hs:(toWord a >>> 3).toNat=a / 8:=by
    rw [BitVec.toNat_ushiftRight,toNat_toWord h,Nat.shiftRight_eq_div_pow]
  have hlt:((0:Word) < toWord a &&& 7)↔0 < a % 8:=by
    rw [BitVec.lt_def,h7]; rfl
  unfold ceil8
  by_cases h0:0 < a % 8
  · rw [if_pos (hlt.2 h0),BitVec.toNat_add,hs,show (1:Word).toNat=1 from rfl]; (clear * - h h7 hs h0; omega)
  · rw [if_neg (fun h' => h0 (hlt.1 h')),BitVec.toNat_add,hs,show (0:Word).toNat=0 from rfl]
    (clear * - h h7 hs h0; omega)
section Tape
variable (c:Digest) (π:Proof) (L:Log)
theorem tape_eq:extractorInput c π L =
    (packBytes c.toList ++ [toWord π.size]) ++ packBytes π.data.toList ++ logWords L :=
  WitnessSending.extractorInput_eq c π L
theorem tape_len5:(packBytes c.toList ++ [toWord π.size]).length=5:=by
  simp only [List.length_append,packBytes_digest_length,List.length_cons,List.length_nil,zero_add,Nat.reduceAdd]
theorem tape_getD4:(extractorInput c π L).getD 4 0=toWord π.size:=by
  rw [tape_eq,List.append_assoc,List.append_assoc,List.singleton_append,
    show 4=(packBytes c.toList).length from (packBytes_digest_length c).symm,getD_append_length]
theorem tape_length:(π.size + 7) / 8 + 6≤(extractorInput c π L).length:=by
  rw [tape_eq]
  simp only [List.length_append,logWords,List.length_cons,packBytes_length,
    ← WitnessSending.size_eq_length,Vector.length_toList]
  (clear * - π L; omega)
theorem tape_getD_proof {j:ℕ} (hj:j < (π.size + 7) / 8) :
    (extractorInput c π L).getD (5 + j) 0=(packBytes π.data.toList)[j]'(by
      rw [packBytes_length,← WitnessSending.size_eq_length]; exact hj):=by
  rw [tape_eq,show 5 + j=(packBytes c.toList ++ [toWord π.size]).length + j by
    rw [tape_len5]]
  exact getD_append_mid _ _ _ _
end Tape
theorem parse_regs (pz:ℕ) (I:Array Word) (s:St) (hM:Inv s.M) :
    rd (semXIR I (parseIR pz) s).M rIsSz =
      (if I.getD 4 0=BitVec.ofNat 64 pz then 1 else 0):=by
  have hs:=hM.1
  simp only [regs] at hs
  simp only [parseIR,readAt,kindPs,semXIR,runPrims,List.foldl,Prim.run,rA,rLen,rK,rB0,
    rIsK,rT,rIsSz]
  simp (disch:=first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) only [rd_set_self,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,BitVec.ofNat_eq_ofNat,Array.getD_eq_getD_getElem?,XOp.eval,rd_set_ne]
theorem wPre_regs (I:Array Word) (s:St) (hM:Inv s.M) :
    rd (semXIR I wPre s).M rCnt=ceil8 (I.getD 4 0)∧rd (semXIR I wPre s).M rPos=5:=by
  have hs:=hM.1
  simp only [regs] at hs
  simp only [wPre,readAt,wCntPs,semXIR,runPrims,List.foldl,Prim.run,rA,rLen,rK,rCnt,rT,
    rPos]
  refine ⟨?_,?_⟩ <;>
    simp (disch:=first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) only [rd_set_self,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,BitVec.ofNat_eq_ofNat,Array.getD_eq_getD_getElem?,XOp.eval,rd_set_ne,ceil8]
theorem wf_wBody:WF wBody:=by
  simp only [wBody,rW,rPos,WF,Nat.reduceLeDiff,List.mem_cons,List.not_mem_nil,or_false,Prim.dst,forall_eq,and_self]
theorem wf_wPre:WF wPre:=by
  simp only [wPre,readAt,rA,rLen,wCntPs,rK,BitVec.ofNat_eq_ofNat,rCnt,rT,rPos,WF,List.mem_cons,List.not_mem_nil,or_false,Prim.dst,forall_eq,Nat.reduceLeDiff,and_self,forall_eq_or_imp]
theorem parse_o (pz:ℕ) (I:Array Word) (s:St):(semXIR I (parseIR pz) s).o=s.o:=by
  simp only [parseIR,readAt,semXIR,BitVec.ofNat_eq_ofNat,Array.getD_eq_getD_getElem?]
theorem wLoop (I:Array Word) : ∀ (k p:ℕ) (s:St),Inv s.M→ rd s.M rPos=toWord p →
    p + k < 2 ^ 64 →
    (iterL (semXIR I wBody) rC k s).o.toList=s.o.toList ++ (List.range k).map
      (fun j => I.getD (p + j) 0)
  | 0,_,_,_,_,_ => by simp only [iterL,BitVec.ofNat_eq_ofNat,Array.getD_eq_getD_getElem?,List.range_zero,List.map_nil,List.append_nil]
  | k + 1,p,s,hM,hp,hk => by
    have hs:=hM.1
    simp only [regs] at hs
    have h1:rd s.M cOne=1:=hM.2 0 (by decide)
    have hf:Inv (decS rC (semXIR I wBody s)).M:=inv_of_frame (inv_sem I wf_wBody hM)
      (size_decS ..) fun i hi => rd_decS (by simp only [rC]; (clear * - hi; omega)) _
    have hpos:rd (decS rC (semXIR I wBody s)).M rPos=toWord (p + 1):=by
      simp only [decS,wBody,semXIR,runPrims,List.foldl,Prim.run,rC,rPos,rW,cOne] at hp h1 ⊢
      simp (disch:=first | decide | omega | (simp only [size_set]; (clear * - s k p hs; omega))) only [hp,BitVec.ofNat_eq_ofNat,Array.getD_eq_getD_getElem?,XOp.eval,rd_set_ne,h1,rd_set_self]
      exact toWord_add_one p
    have ho:(decS rC (semXIR I wBody s)).o.toList=s.o.toList ++ [I.getD p 0]:=by
      simp only [decS,wBody,semXIR,runPrims,List.foldl,Prim.run,rC,rPos,rW] at hp ⊢
      simp (disch:=first | decide | (clear * - s k p hs; omega) | (simp only [size_set]; omega)) only [hp,toNat_toWord (show p < 2 ^ 64 by (clear * - hk; omega)),BitVec.ofNat_eq_ofNat,Array.getD_eq_getD_getElem?,rd_set_self,Array.toList_push]
    simp only [iterL]
    rw [wLoop I k (p + 1) _ hf hpos (by (clear * - hk; omega)),ho,List.range_succ_eq_map]
    simp only [BitVec.ofNat_eq_ofNat,Array.getD_eq_getD_getElem?,Nat.add_assoc,Nat.add_comm 1,List.append_assoc,List.cons_append,List.nil_append,List.map_cons,add_zero,List.map_map,Function.comp_def,Nat.succ_eq_add_one]
theorem wIR_sem (I:Array Word) (s:St) (hM:Inv s.M)
    (hw:(ceil8 (I.getD 4 0)).toNat + 5 < 2 ^ 64) :
    (semXIR I wIR s).o.toList=s.o.toList ++ (List.range (ceil8 (I.getD 4 0)).toNat).map
      (fun j => I.getD (5 + j) 0):=by
  have hM':=inv_sem I wf_wPre hM
  obtain ⟨hcnt,hpos⟩:=wPre_regs I s hM
  have hs:=hM'.1
  simp only [regs] at hs
  have h0:Inv (entryT rC rCnt (semXIR I wPre s).M):=inv_of_frame hM' (size_entryT ..)
    fun i hi => entryT_frame _ (by simp only [rC]; (clear * - hi; omega))
  have hc:rC < (semXIR I wPre s).M.size:=by simp only [rC]; (clear * - hs; omega)
  have hp:rd (entryT rC rCnt (semXIR I wPre s).M) rPos=toWord 5:=by
    rw [entryT_frame _ (by simp only [rC,rPos]; (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)),hpos]; exact (toWord_add_one 4).trans rfl
  have ho:(semXIR I wPre s).o=s.o:=by simp only [wPre,readAt,semXIR,BitVec.ofNat_eq_ofNat,Array.getD_eq_getD_getElem?]
  have e:semXIR I wIR s=iterL (semXIR I wBody) rC (ceil8 (I.getD 4 0)).toNat
      ⟨entryT rC rCnt (semXIR I wPre s).M,(semXIR I wPre s).o⟩:=by
    simp only [wIR,semXIR,rd_entryT hc,hcnt]
  refine (congrArg (fun s':St => s'.o.toList) e).trans ?_
  rw [ho]
  generalize entryT rC rCnt (semXIR I wPre s).M=M0 at h0 hp
  exact wLoop I _ 5 ⟨M0,s.o⟩ h0 hp (by (clear * - hw; omega))
theorem boundsOk_seq {I:Array Word} {t:ℕ} {p q:XIR} {s:St} :
    BoundsOk I t (.seq p q) s↔BoundsOk I t p s∧BoundsOk I t q (semXIR I p s):=Iff.rfl
theorem boundsOk_ite {I:Array Word} {t c:ℕ} {p q:XIR} {s:St} :
    BoundsOk I t (.ite c p q) s↔if rd s.M c=0 then BoundsOk I t q s else BoundsOk I t p s :=
  Iff.rfl
theorem semXIR_seq (I:Array Word) (p q:XIR) (s:St) :
    semXIR I (.seq p q) s=semXIR I q (semXIR I p s):=rfl
theorem semXIR_ite (I:Array Word) (c:ℕ) (p q:XIR) (s:St) :
    semXIR I (.ite c p q) s=if rd s.M c=0 then semXIR I q s else semXIR I p s:=rfl
theorem safe_wIR {I:Array Word} {t a:ℕ} (ha:a < 2 ^ 64) (h4:I.getD 4 0=toWord a)
    (hlen:(a + 7) / 8≤t):Safe I t wIR:=by
  refine .loopT (.seq (.seq (.blk _) (.input _ _)) (.blk _)) (fun s hM => ?_) (.seq (.input _ _)
    (.seq (.out _) (.blk _)))
  rw [(wPre_regs _ s hM).1,h4,toNat_ceil8 ha]
  simp only [Aff.eval,Nat.div_one]; (clear * - hlen; omega)
theorem safe_parseIR (pz:ℕ) (I:Array Word) (t:ℕ):Safe I t (parseIR pz) :=
  .seq (.seq (.blk _) (.input _ _)) (.seq (.seq (.blk _) (.input _ _)) (.blk _))
theorem halts_of_tape {pz:ℕ} {dec:XIR} (hd:DecOk pz dec) (inp:List Word) (a:ℕ)
    (ha:a≤8 * outCap)
    (h4:inp.toArray.getD 4 0=toWord a) (hlen:(a + 7) / 8 + 6≤ inp.length)
    (hsafe:a=pz→Safe inp.toArray inp.length dec) :
    ∃ o,(extWith pz dec).run inp (fuel inp.length)=some o∧o.length≤outCap:=by
  rw [outCap] at ha
  have hwf:=wf_extIRWith (pz:=pz) hd.wf
  have hreg:regs≤memX:=by simp only [regs,memX]; norm_num
  have h0:Inv (initSt (memX + mpwX * inp.length)).M:=inv_initSt (Nat.le_add_right_of_le hreg)
  generalize hs0:initSt (memX + mpwX * inp.length)=s0 at h0
  generalize hI:inp.toArray=I at h4 hsafe
  have h1:Inv (semXIR I (parseIR pz) s0).M:=inv_sem I hwf.1 h0
  have hpi:rd (semXIR I (parseIR pz) s0).M rIsSz≠0→a=pz:=by
    intro h
    rw [parse_regs pz I s0 h0,h4] at h
    by_contra hne
    refine h (if_neg fun he => hne ?_)
    have:=congrArg BitVec.toNat he
    rwa [toNat_toWord (by (clear * - ha; omega)),BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd.pz_lt] at this
  have hpo:(semXIR I (parseIR pz) s0).o = #[]:=by rw [parse_o,← hs0,initSt_o]
  generalize hs1:semXIR I (parseIR pz) s0=s1 at h1 hpi hpo
  have hB:BoundsOk I inp.length (extIRWith pz dec) s0:=by
    rw [extIRWith,boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz _ _) hwf.1 _ h0,?_⟩
    rw [hs1,boundsOk_ite]
    by_cases hk:rd s1.M rIsK=0
    · rw [if_pos hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) hwf.2.2 _ h1
    · rw [if_neg hk,boundsOk_ite]
      by_cases hz:rd s1.M rIsSz=0
      · rw [if_pos hz]; trivial
      · rw [if_neg hz]
        exact boundsOk_of_safe (hsafe (hpi hz)) hd.wf _ h1
  have hrun:=run_toProg (P:=extIRWith pz dec) (input:=inp) (f:=fuel inp.length) hreg hwf
    (by rw [hs0,hI]; exact hB) (fuel_covers hd.cost _)
  rw [hs0,hI] at hrun
  refine ⟨_,hrun,?_⟩
  by_cases hk:rd s1.M rIsK=0
  · have e:semXIR I (extIRWith pz dec) s0=semXIR I wIR s1:=by
      rw [extIRWith,semXIR_seq,hs1,semXIR_ite,if_pos hk]
    have hw:(ceil8 (I.getD 4 0)).toNat=(a + 7) / 8:=by rw [h4,toNat_ceil8 (by (clear * - ha; omega))]
    have:=congrArg List.length ((congrArg (fun s':St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo,hw,Array.toList_empty,List.nil_append,List.length_map,
      List.length_range] at this
    rw [this,outCap]
    (clear * - ha hw this; omega)
  · by_cases hz:rd s1.M rIsSz=0
    · have e:semXIR I (extIRWith pz dec) s0=semXIR I (.blk []) s1:=by
        rw [extIRWith,semXIR_seq,hs1,semXIR_ite,if_neg hk,semXIR_ite,if_pos hz]
      have hl:(semXIR I (extIRWith pz dec) s0).o.toList.length=0:=by
        rw [e]; simp only [semXIR,runPrims_nil,hpo,Array.toList_empty,List.length_nil]
      rw [hl]; exact Nat.zero_le _
    · have e:semXIR I (extIRWith pz dec) s0=semXIR I dec s1:=by
        rw [extIRWith,semXIR_seq,hs1,semXIR_ite,if_neg hk,semXIR_ite,if_neg hz]
      have:=outs_le (I:=I) inp.length dec _ hd.wf h1
        (boundsOk_of_safe (hsafe (hpi hz)) hd.wf _ h1)
      rw [hpo,← e] at this
      have h2:=hd.outs inp.length
      simp only [Array.size_empty,Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h2
theorem halts_with {pz:ℕ} {dec:XIR} (hd:DecOk pz dec) (c:Digest) (π:Proof) (L:Log)
    (hπ:π.size≤8 * outCap) (hq : ∀ e∈L,e.1.size < 2 ^ 64)
    (ht:(extractorInput c π L).length≤2 ^ 64) :
    ∃ o,(extWith pz dec).run (extractorInput c π L) (fuel (extractorInput c π L).length) =
      some o∧o.length≤outCap :=
  halts_of_tape hd _ π.size hπ (by rw [getD_toArray,tape_getD4]) (tape_length c π L)
    fun h => hd.safe c π L h hq ht
theorem computesWith {pz:ℕ} {dec:XIR} (hd:DecOk pz dec) :
    Computes (extWith pz dec) (Eden memX mpwX (extIRWith pz dec)) fuel :=
  computes_Eof fuel (by simp only [regs,memX]; norm_num) (wf_extIRWith (pz:=pz) hd.wf)
    fun c π L h1 h2 h3 => halts_with hd c π L h1 h2 h3
end Lvm.X
end LvmXComputesS
