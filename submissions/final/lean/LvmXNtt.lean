import LvmXDec
import LvmXLoop
-- adapted from rf-k/submissions/flock-recursive/lean/FRXBaryDefs.lean@8bff272b (section
-- G6_FRXBflyDefs) and rf-k/submissions/flock-recursive/lean/FRXFwd.lean@8bff272b (sections
-- G6_FRXBfly: the pure pair lemmas; G6_FRXFwd: the forward programs, their costs, fwdLevel_lo/hi,
-- fwdTop).
-- New for lvm (WP-13b); namespace `FR.X` → `Lvm.X`. Re-targeted from FR's two-word
-- `F = GF(2^128)` to lvm's one-word `K = BF64`: `ldF`/`stF` → `.load`/`.store`, `mulF` → `mulK`,
-- `addF` → `addK`, `invF` → `invK`, element stride 2 → 1, table row stride 40 → 15, 20 bits → 15.


namespace Lvm.X
open RecursionFast Finset Lvm.Nb
                           def rQ:ℕ:=140
                      def rLv:ℕ:=141
              def rP2:ℕ:=142
                                  def rBs:ℕ:=143
                    def uX:ℕ:=144
                def uT1:ℕ:=145
                def uT2:ℕ:=146
                            def rAL:ℕ:=147
                            def rAH:ℕ:=149
                        def rTa:ℕ:=151
                     def rBit:ℕ:=153
                      def uI:ℕ:=154
                                 def rA0:ℕ:=155
                                   def rTr:ℕ:=156
                                 def rC1:ℕ:=157
                               def rN1:ℕ:=158
                                 def rC2:ℕ:=159
                               def rN2:ℕ:=160
                                   def rC3:ℕ:=161
                                 def rN3:ℕ:=162
            def fAl:ℕ:=164
            def fU:ℕ:=166
            def fW:ℕ:=168
                def fH:ℕ:=170
                    def fT:ℕ:=172
                     def fN:ℕ:=174
                      def fG:ℕ:=176
                                 def rKf:ℕ:=185
                               def rTbf:ℕ:=186
def alphaBody:XIR :=
  .seq (.blk [.op .shr rBit rBs uI,.op .and rBit rBit cOne,.const uT1 0,.op .sub rBit uT1 rBit])
    (.seq (.load fG rTa)
      (.blk [.op .and fG fG rBit,.op .xor fAl fAl fG,.op .add rTa rTa cOne,
        .op .add uI uI cOne]))
def alphaIR:XIR :=
  .seq (.blk [.const fAl 0,.const uI 0,.op .or rTa rTr rTr,.const rN2 15])
    (.loopK rC2 rN2 15 alphaBody)
def pairPs:List Prim :=
  [.op .divu uT1 rQ rP2,.op .remu uX rQ rP2,.op .add uT2 rP2 rP2,.op .mul rBs uT1 uT2,
   .op .add uT1 rBs uX,.op .add rAL rA0 uT1,.op .add rAH rAL rP2]
def arithIR:XIR :=
  .seq (.load fU rAL) (.seq (.load fW rAH) (.seq (addK fH fW fU) (.seq (mulK fT fAl fH)
    (addK fN fU fT))))
def pairBody:XIR :=
  .seq (.blk pairPs) (.seq alphaIR (.seq arithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))
def levelIR (ℓ:ℕ):XIR :=
  .seq (.blk [.const rQ 0,.op .shl rP2 cOne rLv,.const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) pairBody)
def lvlStep (ℓ:ℕ):XIR :=
  .seq (levelIR ℓ) (.blk [.op .add rLv rLv cOne,.const uT1 15,.op .add rTr rTr uT1])
def bflyIR (ℓ tb:ℕ):XIR :=
  .seq (.blk [.const rLv 0,.const rTr (toWord tb),.const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (lvlStep ℓ))
def row0Body:XIR :=
  .seq (.blk [.op .shl fG cOne uI]) (.seq (.store rTa fG)
    (.blk [.op .add rTa rTa cOne,.op .add uI uI cOne]))
def row0IR:XIR :=
  .seq (.blk [.const uI 0,.op .or rTa rTr rTr,.const rN2 15]) (.loopK rC2 rN2 15 row0Body)
def rowBody:XIR :=
  .seq (.load fU rTa) (.seq (.blk [.op .xor fW fU cOne])
    (.seq (mulK fH fU fW) (.seq (mulK fN fH fAl) (.seq (.blk [.const uT1 15,.op .add rAH rTa uT1])
      (.seq (.store rAH fN) (.blk [.op .add rTa rTa cOne]))))))
def rowIR:XIR :=
  .seq (.blk [.op .add uT1 rLv cOne,.op .add rTa rTr uT1])
    (.seq (.load fU rTa) (.seq (.blk [.op .xor fW fU cOne])
      (.seq (mulK fH fU fW) (.seq (invK fAl fH) (.seq (.blk [.op .or rTa rTr rTr,.const rN2 15])
        (.seq (.loopK rC2 rN2 15 rowBody)
          (.blk [.op .add rLv rLv cOne,.const uT1 15,.op .add rTr rTr uT1])))))))
def wtabIR (tb:ℕ):XIR :=
  .seq (.blk [.const rTr (toWord tb)]) (.seq row0IR (.seq (.blk [.const rLv 0,.const rN3 14])
    (.loopK rC3 rN3 14 rowIR)))
def farithIR:XIR :=
  .seq (.load fU rAL) (.seq (.load fW rAH) (.seq (mulK fT fAl fW) (.seq (addK fN fU fT)
    (addK fH fN fW))))
def fpairBody:XIR :=
  .seq (.blk pairPs) (.seq alphaIR (.seq farithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))
def flevelIR (ℓ:ℕ):XIR :=
  .seq (.blk [.const rQ 0,.op .shl rP2 cOne rLv,.const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) fpairBody)
def fPre:List Prim :=
  [.op .sub rLv rKf cOne,.const uT1 15,.op .mul rTr rLv uT1,.op .add rTr rTr rTbf]
def fStep (ℓ:ℕ):XIR := .seq (.blk fPre) (.seq (flevelIR ℓ) (.blk [.op .sub rKf rKf cOne]))
def fwdIR (ℓ tb:ℕ):XIR :=
  .seq (.blk [.const rKf (toWord ℓ),.const rTbf (toWord tb),.const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (fStep ℓ))
theorem mulK_wf_iff {d a b:ℕ} (hd:4≤d):WF (mulK d a b)↔True :=
  iff_true_intro (wf_mulK d a b hd)
theorem mulK_writes_iff {d a b c:ℕ} (hc:9≤c) (h0:c≠d) :
    Writes (mulK d a b) c↔False :=
  ⟨fun ⟨p,hp,he⟩ => by rcases mulKC_dst d a b p hp with h | h <;> (clear * - h0 he h hc; omega),False.elim⟩
theorem invK_writes_iff {d a c:ℕ} (hc:12≤c) (h0:c≠d) :
    Writes (invK d a) c↔False :=
  ⟨fun ⟨p,hp,he⟩ => by rcases invKC_dst d a p hp with h | h <;> (clear * - h0 he h hc; omega),False.elim⟩
theorem mulK_lo_iff {d a b:ℕ} (hd:d < 256):Lo (mulK d a b)↔True :=
  iff_true_intro fun p hp => by have:=mulKC_dst d a b p hp; simp only [regs] at *; (clear * - hd this; omega)
theorem wf_arithIR:WF arithIR:=by
  simp +decide only [arithIR,addK,WF,Prim.dst,fU,fW,fH,fT,fN,mulK_wf_iff,
    List.mem_cons,List.mem_nil_iff,forall_eq,or_false,and_true]
theorem wf_farithIR:WF farithIR:=by
  simp +decide only [farithIR,addK,WF,Prim.dst,fU,fW,fH,fT,fN,mulK_wf_iff,
    List.mem_cons,List.mem_nil_iff,forall_eq,or_false,and_true]
theorem wf_bflyIR (ℓ tb:ℕ):WF (bflyIR ℓ tb):=by
  simp +decide only [bflyIR,lvlStep,levelIR,pairBody,pairPs,arithIR,alphaIR,alphaBody,
    addK,WF,Writes,Prim.dst,rQ,rLv,rP2,rBs,uX,uT1,uT2,rAL,rAH,rTa,rBit,uI,rTr,rC1,
    rN1,rC2,rN2,rC3,rN3,fAl,fU,fW,fH,fT,fN,fG,cTmp,regs,mulK_wf_iff,
    mulK_writes_iff,List.mem_cons,List.mem_nil_iff,forall_eq_or_imp,exists_eq_or_imp,
    forall_eq,exists_eq_left,or_false,and_true]
theorem wf_fwdIR (ℓ tb:ℕ):WF (fwdIR ℓ tb):=by
  simp +decide only [fwdIR,fStep,fPre,flevelIR,fpairBody,pairPs,farithIR,alphaIR,alphaBody,
    addK,WF,Writes,Prim.dst,rQ,rLv,rP2,rBs,uX,uT1,uT2,rAL,rAH,rTa,rBit,uI,rTr,rC1,
    rN1,rC2,rN2,rC3,rN3,fAl,fU,fW,fH,fT,fN,fG,rKf,rTbf,cTmp,regs,mulK_wf_iff,
    mulK_writes_iff,List.mem_cons,List.mem_nil_iff,forall_eq_or_imp,exists_eq_or_imp,
    forall_eq,exists_eq_left,or_false,and_true]
theorem wf_rowIR:WF rowIR:=by
  have m3:=wf_invK fAl fH (by decide)
  have n1 : ¬ Writes (mulK fH fU fW) rC2:=by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n2 : ¬ Writes (mulK fN fH fAl) rC2:=by rw [mulK_writes_iff (by decide) (by decide)]; simp
  simp only [rowIR,rowBody,WF,Writes,Prim.dst,List.mem_cons,List.mem_nil_iff,m3,n1,n2,
    mulK_wf_iff (show 4≤fH by decide),mulK_wf_iff (show 4≤fN by decide)]
  simp [rLv,uT1,rAH,rTa,rTr,rC2,rN2,fU,fW,cTmp,regs]
theorem wf_wtabIR (tb:ℕ):WF (wtabIR tb):=by
  have n3 : ¬ Writes (mulK fH fU fW) rC3:=by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n4 : ¬ Writes (invK fAl fH) rC3:=by rw [invK_writes_iff (by decide) (by decide)]; simp
  have n5 : ¬ Writes (mulK fN fH fAl) rC3:=by rw [mulK_writes_iff (by decide) (by decide)]; simp
  refine ⟨?_,?_,?_,?_,?_,?_,wf_rowIR⟩
  · simp [WF,Prim.dst,rTr]
  · simp +decide only [row0IR,row0Body,WF,Writes,Prim.dst,uI,rTa,rN2,rC2,fG,cTmp,regs,
      List.mem_cons,List.mem_nil_iff,forall_eq_or_imp,exists_eq_or_imp,forall_eq,
      exists_eq_left,or_false,and_true]
  · simp [WF,Prim.dst,rLv,rN3]
  · decide
  · decide
  · simp only [rowIR,rowBody,Writes,Prim.dst,List.mem_cons,List.mem_nil_iff,n3,n4,n5]
    simp [rLv,uT1,rAH,rTa,rTr,rC2,rN2,rC3,fU,fW,cTmp]
theorem noLoopT_bflyIR (ℓ tb:ℕ):NoLoopT (bflyIR ℓ tb):=by
  simp [bflyIR,lvlStep,levelIR,pairBody,arithIR,alphaIR,alphaBody,addK,mulK,NoLoopT]
theorem noLoopT_fwdIR (ℓ tb:ℕ):NoLoopT (fwdIR ℓ tb):=by
  simp [fwdIR,fStep,flevelIR,fpairBody,farithIR,alphaIR,alphaBody,addK,mulK,NoLoopT]
theorem noLoopT_wtabIR (tb:ℕ):NoLoopT (wtabIR tb):=by
  simp [wtabIR,row0IR,row0Body,rowIR,rowBody,mulK,invK,NoLoopT]
theorem outs_bflyIR (ℓ tb t:ℕ):outs (bflyIR ℓ tb) t=0:=by
  simp [bflyIR,lvlStep,levelIR,pairBody,arithIR,alphaIR,alphaBody,addK,mulK,outs]
theorem outs_fwdIR (ℓ tb t:ℕ):outs (fwdIR ℓ tb) t=0:=by
  simp [fwdIR,fStep,flevelIR,fpairBody,farithIR,alphaIR,alphaBody,addK,mulK,outs]
theorem outs_wtabIR (tb t:ℕ):outs (wtabIR tb) t=0:=by
  simp [wtabIR,row0IR,row0Body,rowIR,rowBody,mulK,invK,outs]
theorem cost_alphaIR (t:ℕ):cost alphaIR t=316:=by
  have a:(15:Word).toNat=15:=rfl
  simp only [alphaIR,alphaBody,cost,blkSteps,List.length_cons,List.length_nil,a]
  norm_num
theorem cost_pairBody (t:ℕ):cost pairBody t=364:=by
  simp only [pairBody,pairPs,arithIR,cost,cost_alphaIR,cost_addK,cost_mulK,blkSteps,
    List.length_cons,List.length_nil]
  norm_num
theorem cost_fpairBody (t:ℕ):cost fpairBody t=364:=by
  simp only [fpairBody,pairPs,farithIR,cost,cost_alphaIR,cost_addK,cost_mulK,blkSteps,
    List.length_cons,List.length_nil]
  norm_num
theorem cost_bflyIR (ℓ tb t:ℕ) (hℓ:2 ^ (ℓ - 1) < 2 ^ 64) (hℓ':ℓ < 2 ^ 64) :
    cost (bflyIR ℓ tb) t=14 + ℓ * (367 * 2 ^ (ℓ - 1) + 23):=by
  have a1:(toWord (2 ^ (ℓ - 1))).toNat=2 ^ (ℓ - 1):=toNat_toWord hℓ
  have a2:(toWord ℓ).toNat=ℓ:=toNat_toWord hℓ'
  simp only [bflyIR,lvlStep,levelIR,cost,cost_pairBody,blkSteps,List.length_cons,
    List.length_nil,a1,a2]
  norm_num
  ring
theorem cost_fwdIR (ℓ tb t:ℕ) (hℓ:2 ^ (ℓ - 1) < 2 ^ 64) (hℓ':ℓ < 2 ^ 64) :
    cost (fwdIR ℓ tb) t=14 + ℓ * (367 * 2 ^ (ℓ - 1) + 27):=by
  have a1:(toWord (2 ^ (ℓ - 1))).toNat=2 ^ (ℓ - 1):=toNat_toWord hℓ
  have a2:(toWord ℓ).toNat=ℓ:=toNat_toWord hℓ'
  simp only [fwdIR,fStep,fPre,flevelIR,cost,cost_fpairBody,blkSteps,List.length_cons,
    List.length_nil,a1,a2]
  norm_num
  ring
theorem cost_wtabIR (tb t:ℕ):cost (wtabIR tb) t=24752:=by
  have a:(14:Word).toNat=14:=rfl
  have b:(15:Word).toNat=15:=rfl
  simp only [wtabIR,row0IR,row0Body,rowIR,rowBody,cost,cost_mulK,cost_invK,blkSteps,
    List.length_cons,List.length_nil,a,b]
  norm_num
theorem cost_bflyIR_13 (tb t:ℕ):cost (bflyIR 13 tb) t=19542329:=by
  rw [cost_bflyIR 13 tb t (by norm_num) (by norm_num)]; norm_num
theorem cost_fwdIR_15 (tb t:ℕ):cost (fwdIR 15 tb) t=90194339:=by
  rw [cost_fwdIR 15 tb t (by norm_num) (by norm_num)]; norm_num
def baseP (l q:ℕ):ℕ:=q / 2 ^ l * 2 ^ (l + 1)
def loP (l q:ℕ):ℕ:=baseP l q + q % 2 ^ l
def hiP (l q:ℕ):ℕ:=loP l q + 2 ^ l
def pairOf (l i:ℕ):ℕ:=i / 2 ^ (l + 1) * 2 ^ l + i % 2 ^ l
theorem divmod_lin {a x P:ℕ} (hx:x < P):(a * P + x) / P=a∧(a * P + x) % P=x:=by
  have hP:0 < P:=by (clear * - P x hx; omega)
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ hP,Nat.div_eq_of_lt hx,Nat.zero_add]
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx]
theorem two_pow_succ_eq (l:ℕ):2 ^ (l + 1)=2 ^ l + 2 ^ l:=by rw [pow_succ]; ring
theorem loP_div (l q:ℕ):loP l q / 2 ^ (l + 1)=q / 2 ^ l ∧
    loP l q % 2 ^ (l + 1)=q % 2 ^ l:=by
  have h:=Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  exact divmod_lin (by rw [two_pow_succ_eq]; (clear * - q l h; omega))
theorem hiP_div (l q:ℕ):hiP l q / 2 ^ (l + 1)=q / 2 ^ l ∧
    hiP l q % 2 ^ (l + 1)=q % 2 ^ l + 2 ^ l:=by
  have h:=Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  have:=divmod_lin (a:=q / 2 ^ l) (x:=q % 2 ^ l + 2 ^ l) (P:=2 ^ (l + 1))
    (by rw [two_pow_succ_eq]; (clear * - q l h; omega))
  simpa [hiP,loP,baseP,Nat.add_assoc] using this
theorem pairOf_loP (l q:ℕ):pairOf l (loP l q)=q:=by
  have hb:loP l q=q % 2 ^ l + q / 2 ^ l * 2 * 2 ^ l:=by rw [loP,baseP,pow_succ]; ring
  rw [pairOf,(loP_div l q).1,show loP l q % 2 ^ l=q % 2 ^ l by
    rw [hb,Nat.add_mul_mod_self_right,Nat.mod_mod]]
  exact Nat.div_add_mod' q _
theorem pairOf_hiP (l q:ℕ):pairOf l (hiP l q)=q:=by
  have hb:hiP l q=q % 2 ^ l + (q / 2 ^ l * 2 + 1) * 2 ^ l:=by
    rw [hiP,loP,baseP,pow_succ]; ring
  rw [pairOf,(hiP_div l q).1,show hiP l q % 2 ^ l=q % 2 ^ l by
    rw [hb,Nat.add_mul_mod_self_right,Nat.mod_mod]]
  exact Nat.div_add_mod' q _
theorem pair_cases {l i q:ℕ} (h:pairOf l i=q):i=loP l q∨i=hiP l q:=by
  subst h
  have hP:0 < 2 ^ l:=by positivity
  have hi:=Nat.div_add_mod' i (2 ^ (l + 1))
  have hr:=Nat.mod_lt i (show 0 < 2 ^ (l + 1) by positivity)
  rw [two_pow_succ_eq] at hr
  have hm:i % 2 ^ l=i % 2 ^ (l + 1) % 2 ^ l:=by
    rw [pow_succ,Nat.mod_mul_right_mod]
  by_cases hx:i % 2 ^ (l + 1) < 2 ^ l
  · left
    have e:i % 2 ^ l=i % 2 ^ (l + 1):=by rw [hm,Nat.mod_eq_of_lt hx]
    obtain ⟨d1,d2⟩:=divmod_lin (a:=i / 2 ^ (l + 1)) hx
    rw [loP,baseP,pairOf,e,d1,d2]
    (clear * - hi; omega)
  · right
    have e:i % 2 ^ l=i % 2 ^ (l + 1) - 2 ^ l:=by
      rw [hm,Nat.mod_eq_sub_mod (by (clear * - hx; omega)),Nat.mod_eq_of_lt (by (clear * - hx; omega))]
    obtain ⟨d1,d2⟩:=divmod_lin (a:=i / 2 ^ (l + 1)) (P:=2 ^ l)
      (x:=i % 2 ^ (l + 1) - 2 ^ l) (by (clear * - hm e; omega))
    rw [hiP,loP,baseP,pairOf,e,d1,d2]
    (clear * - hi hx d2; omega)
theorem hiP_lt {ℓ l q:ℕ} (hl:l < ℓ) (hq:q < 2 ^ (ℓ - 1)):hiP l q < 2 ^ ℓ:=by
  have hP:0 < 2 ^ l:=by positivity
  have e1:2 ^ (ℓ - 1)=2 ^ (ℓ - 1 - l) * 2 ^ l:=by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have e2:2 ^ ℓ=2 ^ (ℓ - 1 - l) * 2 ^ (l + 1):=by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have hd:q / 2 ^ l < 2 ^ (ℓ - 1 - l):=by rw [Nat.div_lt_iff_lt_mul hP,← e1]; exact hq
  have hm:=Nat.mod_lt q hP
  have h3:(q / 2 ^ l + 1) * 2 ^ (l + 1)≤2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) :=
    Nat.mul_le_mul_right _ hd
  have h2:=two_pow_succ_eq l
  rw [hiP,loP,baseP,e2]
  rw [Nat.add_mul,Nat.one_mul] at h3
  (clear * - hm h3; omega)
theorem loP_lt_hiP (l q:ℕ):loP l q < hiP l q:=by
  have:0 < 2 ^ l:=by positivity
  simp only [hiP]; (clear * - l q this; omega)
theorem pairOf_lt {ℓ l i:ℕ} (hl:l < ℓ) (hi:i < 2 ^ ℓ):pairOf l i < 2 ^ (ℓ - 1):=by
  have hP:0 < 2 ^ l:=by positivity
  have e1:2 ^ (ℓ - 1)=2 ^ (ℓ - 1 - l) * 2 ^ l:=by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have e2:2 ^ ℓ=2 ^ (ℓ - 1 - l) * 2 ^ (l + 1):=by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have hd:i / 2 ^ (l + 1) < 2 ^ (ℓ - 1 - l):=by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← e2]; exact hi
  have h3:(i / 2 ^ (l + 1) + 1) * 2 ^ l≤2 ^ (ℓ - 1 - l) * 2 ^ l:=Nat.mul_le_mul_right _ hd
  have hm:=Nat.mod_lt i hP
  rw [pairOf,e1]
  rw [Nat.add_mul,Nat.one_mul] at h3
  (clear * - h3 hm; omega)
theorem bflyLevel_lo (pt:ℕ→BF64) (N l q:ℕ) (Y:ℕ→BF64) :
    bflyLevel pt N 0 l Y (loP l q) =
      Y (loP l q) + wAt pt N l (baseP l q) * (Y (hiP l q) + Y (loP l q)):=by
  have hm:=Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1,d2⟩:=loP_div l q
  simp only [bflyLevel,d1,d2,Nat.mod_mod,if_pos hm,Nat.zero_add]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l=hiP l q by
    simp only [hiP,loP,baseP]; (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)]
  rfl
theorem bflyLevel_hi (pt:ℕ→BF64) (N l q:ℕ) (Y:ℕ→BF64) :
    bflyLevel pt N 0 l Y (hiP l q)=Y (hiP l q) + Y (loP l q):=by
  have hm:=Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1,d2⟩:=hiP_div l q
  simp only [bflyLevel,d1,d2,if_neg (show ¬ (q % 2 ^ l + 2 ^ l < 2 ^ l) by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - q l; omega))),
    Nat.add_mod_right,Nat.mod_mod]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l=hiP l q by
    simp only [hiP,loP,baseP]; (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)]
  rfl
theorem fwdLevel_lo (pt:ℕ→BF64) (N l q:ℕ) (Y:ℕ→BF64) :
    fwdLevel pt N l Y (loP l q)=Y (loP l q) + wAt pt N l (baseP l q) * Y (hiP l q):=by
  have hm:=Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1,d2⟩:=loP_div l q
  simp only [fwdLevel,d1,d2,Nat.mod_mod,if_pos hm]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l=hiP l q by
    simp only [hiP,loP,baseP]; (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)]
  rfl
theorem fwdLevel_hi (pt:ℕ→BF64) (N l q:ℕ) (Y:ℕ→BF64) :
    fwdLevel pt N l Y (hiP l q) =
      Y (loP l q) + wAt pt N l (baseP l q) * Y (hiP l q) + Y (hiP l q):=by
  have hm:=Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1,d2⟩:=hiP_div l q
  simp only [fwdLevel,d1,d2,if_neg (show ¬ (q % 2 ^ l + 2 ^ l < 2 ^ l) by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - q l; omega))),
    Nat.add_mod_right,Nat.mod_mod]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l=hiP l q by
    simp only [hiP,loP,baseP]; (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)]
  rfl
def fwdTop (ℓ:ℕ):ℕ→(ℕ→BF64)→ℕ→BF64
  | 0,Y => Y
  | j + 1,Y => fwdLevel ptK nLog (ℓ - 1 - j) (fwdTop ℓ j Y)
end Lvm.X
