import BipartiteRead
namespace Lvm6.ProjectedTerminalIndex
open RecursionFast Lvm.X Lvm.Bip
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
variable {I:Array Word} {s:St} {p x n y:ℕ}
private theorem store_eq (I:Array Word) (s:St) (a v:ℕ) :
    (semXIR I (.store a v) s).M=storeM s.M a v:=rfl
attribute [local irreducible] semXIR rd entryK runPrims
private theorem walk_hold (hs:Inv s.M) (hp:p < 2^64) (hn:I.getD p 0=toWord n)
    (hx:x+n < 2^64) (hroom:x+n≤s.M.size) (hy:regs≤y) (hlt:y < x) :
    rd (semXIR I (walkIR4 x p) s).M y=rd s.M y:=by
  have hreg:=hs.1
  have hw:=(wf_walkIR4 x p).1
  have hlo:Lo (walkPre4 x p):=by simp +decide [walkPre4,readAt,Lo,Prim.dst,regs,rA,rP,rXA,rN]
  let u:=semXIR I (walkPre4 x p) s
  have hi:Inv u.M:=inv_sem I hw hs
  have hu:u.M.size=s.M.size:=size_sem ..
  have hf:rd u.M y=rd s.M y:=hframe I _ s hlo y hy
  have hz:rd u.M rN=toWord n:=(rd_seq_readAt I _ s hw.1 hs (by decide) hp).trans hn
  have ha:rd u.M rXA=toWord x:=by
    simp only [u,walkPre4,readAt,semXIR,runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by decide),rd_set_ne (by decide),rd_set_self (by rw [size_set]; exact lt_of_lt_of_le (by decide) hreg)]
    rfl
  have loop (m:ℕ) (v:St) (a:ℕ) (hi:Inv v.M)
      (hz:v.M.size=s.M.size) (hax:x≤a) (hfit:a+m=x+n)
      (ha:rd v.M rXA=toWord a) :
      rd (iterL (semXIR I walkBody) rCW m v).M y=rd v.M y:=by
    induction m generalizing a v with
    | zero => rfl
    | succ m ih =>
      obtain ⟨_,ha',hf'⟩:=walkBody_sem I v hi
        (p:=(rd v.M rP).toNat) (by simp [toWord]) ha (BitVec.isLt _) (by omega)
        (by omega) (by omega)
      have he:=hf' y hy
      rw [ite_eq_right (by omega)] at he
      rw [iterL,ih _ (a+1) (inv_decS (inv_sem I wf_walkBody hi) (by decide))
        (by rw [size_decS,size_sem,hz]) (by omega) (by omega)
        (by rw [rd_decS (by decide),ha']),rd_decS (by unfold rCW regs at *;omega),he]
  rw [walkIR4,semXIR_seq]
  change rd (semXIR I (.loopT rCW rN ⟨0,1,5⟩ walkBody) u).M y=_
  simp only [semXIR,rd_entryT (show rCW < u.M.size from lt_of_lt_of_le (by decide) hi.1),
    hz,toNat_toWord (show n < 2^64 by omega)]
  refine (loop n ⟨entryT rCW rN u.M,u.o⟩ x (inv_of_frame hi (size_entryT rCW rN u.M)
    (fun i h => entryT_frame _ (by unfold rCW;omega))) (by rw [size_entryT,hu]) le_rfl rfl
    (by rw [entryT_frame _ (by decide),ha])).trans ?_
  exact (entryT_frame _ (by unfold rCW regs at *;omega)).trans hf
private def beforeWrite:XIR :=
  .seq blockIR (.seq flagsIR (.seq chooseIRT (.seq advIR (.load rV rAd))))
private theorem before_wf:WF beforeWrite :=
  ⟨wf_blockIR,wf_flagsIR,wf_chooseIRT,by simp +decide [advIR,WF,rI,rJ,rAd],by simp +decide [WF]⟩
private theorem before_lo:Lo beforeWrite :=
  ⟨lo_blockIR,lo_flagsIR,lo_chooseIRT,by simp +decide [advIR,Lo,rI,rJ,rAd],by simp +decide [Lo]⟩
private theorem before_keep (i:ℕ) (hi:i=rSrc∨i=rDst∨i=rKk) :
    ¬Writes beforeWrite i:=by
  have hn : ¬Writes chooseIRT i:=nw_chooseIRT i (by rcases hi with rfl|rfl|rfl <;> simp [regL])
  simp only [beforeWrite,Writes,hn,false_or]
  rcases hi with rfl|rfl|rfl <;> simp +decide [blockIR,flagsIR,advIR,minPs,Writes,
    rG,rH,rI,rIE,rJ,rJE,rKk,rV,rT1,rT2,rKc,rAd,rSrc,rDst]
private theorem step_hold {a b k:ℕ} (hs:Inv s.M) (hb:rd s.M rDst=toWord b)
    (ha:rd s.M rSrc=toWord a) (hk:rd s.M rKk=toWord k)
    (hy:regs≤y) (hlt:y < b) (h64:b+k < 2^64) (hroom:b+k < s.M.size) :
    let v:=semXIR I stepIRT s
    rd v.M y=rd s.M y∧rd v.M rDst=toWord b∧rd v.M rSrc=toWord a ∧
      rd v.M rKk=toWord (k+1):=by
  let u:=semXIR I beforeWrite s
  let inc:XIR := .blk [.op .add rAd rDst rKk,.op .add rKk rKk cOne]
  have he:semXIR I stepIRT s=semXIR I (.store rAd rV) (semXIR I inc u):=by
    simp only [inc,u,stepIRT,beforeWrite,tailIR,semXIR_seq]
  have hu:=inv_sem I before_wf (s:=s) hs
  have hreg:regs≤u.M.size:=hu.1
  have hs':rd u.M rSrc=toWord a :=
    (frame I _ _ before_wf hs _ (by decide) (before_keep _ (.inl rfl))).trans ha
  have hd':rd u.M rDst=toWord b :=
    (frame I _ _ before_wf hs _ (by decide) (before_keep _ (.inr (.inl rfl)))).trans hb
  have hk':rd u.M rKk=toWord k :=
    (frame I _ _ before_wf hs _ (by decide) (before_keep _ (.inr (.inr rfl)))).trans hk
  have h1:rd u.M cOne=1:=hu.2 0 (by decide)
  have hw:WF inc:=by simp +decide [inc,WF,Prim.dst,rAd,rKk]
  have hlo:Lo inc:=by simp +decide [inc,Lo,Prim.dst,rAd,rKk,regs]
  have hmi:Inv (semXIR I inc u).M:=inv_sem I hw hu
  have haddr:rd (semXIR I inc u).M rAd=toWord (b+k):=by
    simp only [inc,semXIR,runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by decide),rd_set_self (lt_of_lt_of_le (by decide) hreg),hd',hk',add_toWord]
  have hk'':rd (semXIR I inc u).M rKk=toWord (k+1):=by
    simp only [inc,semXIR,runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by rw [size_set]; exact lt_of_lt_of_le (by decide) hreg),
      rd_set_ne (by decide),rd_set_ne (by decide),hk',h1,add_one_toWord]
  have hf (i:ℕ) (hi:i≠cTmp) (hlo':i < b) :
      rd (semXIR I stepIRT s).M i=rd (semXIR I inc u).M i:=by
    rw [he,store_eq]
    rw [rd_storeM (v:=rV) hmi haddr (by omega) h64
      (by unfold u; rw [size_sem,size_sem];exact hroom) (by decide) (by decide) hi,ite_eq_right (by omega)]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hf y (by unfold cTmp regs at *;omega) hlt,hframe I inc u hlo y hy]
    exact hframe I _ s before_lo y hy
  · rw [hf rDst (by decide) (lt_trans (lt_of_lt_of_le (by decide) hy) hlt),
      frame I inc u hw hu _ (by decide) (by simp +decide [inc,Writes]),hd']
  · rw [hf rSrc (by decide) (lt_trans (lt_of_lt_of_le (by decide) hy) hlt),
      frame I inc u hw hu _ (by decide) (by simp +decide [inc,Writes]),hs']
  · rw [hf rKk (by decide) (lt_trans (lt_of_lt_of_le (by decide) hy) hlt),hk'']
private theorem pass_hold {a b:ℕ} (hs:Inv s.M) (hp:p < 2^64)
    (hn:I.getD p 0=toWord n) (hb:rd s.M rDst=toWord b)
    (ha:rd s.M rSrc=toWord a) (hy:regs≤y) (hlt:y < b)
    (h64:b+n < 2^64) (hroom:b+n≤s.M.size) :
    let v:=semXIR I (passIR4T p) s
    rd v.M y=rd s.M y∧rd v.M rDst=toWord a∧rd v.M rSrc=toWord b:=by
  have hw:WF (passIR4T p):=(wf_idxIR4T 0 p).2.2.2.2.2
  have hstep:WF stepIRT:=hw.1.2.2.2.2
  have hlo:Lo (passPre4 p):=by
    simp +decide [passPre4,readAt,Lo,Prim.dst,regs,rI,rIE,rJ,rJE,rKk,rA,rNS]
  let u:=semXIR I (passPre4 p) s
  have hu:Inv u.M:=inv_sem I hw.1.1 hs
  have hu':u.M.size=s.M.size:=size_sem ..
  have hns:rd u.M rNS=toWord n :=
    (rd_seq_readAt I _ s hw.1.1.1 hs (by decide) hp).trans hn
  have hvals:rd u.M rSrc=toWord a∧rd u.M rDst=toWord b∧rd u.M rKk=toWord 0:=by
    have:=hs.1
    simp only [regs] at this
    simp only [u,passPre4,readAt,semXIR,runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,rKk]; omega))
      only [rd_set_self,rd_set_ne,ha,hb]
    exact ⟨trivial,trivial,rfl⟩
  have stepLoop (m:ℕ) (v:St) (k:ℕ) (hv:Inv v.M)
      (hz:v.M.size=s.M.size) (hfit:k+m=n)
      (ha:rd v.M rSrc=toWord a) (hb:rd v.M rDst=toWord b)
      (hk:rd v.M rKk=toWord k) :
      let w:=iterL (semXIR I stepIRT) rCS m v
      rd w.M y=rd v.M y∧rd w.M rDst=toWord b∧rd w.M rSrc=toWord a:=by
    induction m generalizing v k with
    | zero => exact ⟨rfl,hb,ha⟩
    | succ m ih =>
      obtain ⟨hff,hdd,hss,hkk⟩:=step_hold (I:=I) hv hb ha hk hy hlt (by omega) (by omega)
      obtain ⟨he,hd,hs'⟩:=ih (decS rCS (semXIR I stepIRT v)) (k+1)
        (inv_decS (inv_sem I hstep hv) (by decide))
        (by rw [size_decS,size_sem,hz]) (by omega)
        (by rw [rd_decS (by decide),hss]) (by rw [rd_decS (by decide),hdd])
        (by rw [rd_decS (by decide),hkk])
      exact ⟨he.trans ((rd_decS (by unfold rCS regs at *;omega) _).trans hff),hd,hs'⟩
  let steps:=XIR.loopT rCS rNS ⟨0,1,5⟩ stepIRT
  let z:=semXIR I steps u
  have hz:Inv z.M:=inv_sem I hw.1.2 hu
  have hres:rd z.M y=rd s.M y∧rd z.M rDst=toWord b∧rd z.M rSrc=toWord a:=by
    simp only [z,steps,semXIR,rd_entryT (show rCS < u.M.size from lt_of_lt_of_le (by decide) hu.1),
      hns,toNat_toWord (show n < 2^64 by omega)]
    obtain ⟨he,hd,hs'⟩:=stepLoop n ⟨entryT rCS rNS u.M,u.o⟩ 0
      (inv_of_frame hu (size_entryT rCS rNS u.M) (fun i hi => entryT_frame _ (by unfold rCS;omega)))
      (by rw [size_entryT,hu']) (by omega) (by rw [entryT_frame _ (by decide),hvals.1])
      (by rw [entryT_frame _ (by decide),hvals.2.1]) (by rw [entryT_frame _ (by decide),hvals.2.2])
    exact ⟨he.trans ((entryT_frame _ (by unfold rCS regs at *;omega)).trans
      (hframe I _ s hlo y hy)),hd,hs'⟩
  have hsw:Lo (.blk swapPs):=by
    simp +decide [Lo]
  dsimp only [passIR4T]
  rw [semXIR_seq,semXIR_seq]
  refine ⟨(hframe I _ z hsw y hy).trans hres.1,?_⟩
  change rd (semXIR I (.blk swapPs) z).M rDst=toWord a ∧
    rd (semXIR I (.blk swapPs) z).M rSrc=toWord b
  have:=hz.1
  simp only [regs] at this
  simp only [swapPs,minPs,semXIR,runPrims,List.foldl,List.cons_append,List.nil_append,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,rV,rSrc,rDst];omega))
    only [rd_set_self,rd_set_ne,XOp.eval,BitVec.or_self,hres.2.1,hres.2.2,and_self]
theorem hold (hs:Inv s.M) (hp:p < 2^64) (hn:I.getD p 0=toWord n)
    (hx:x+n+n < 2^64) (hroom:x+n+n≤s.M.size) (hy:regs≤y) (hlt:y < x) :
    rd (semXIR I (idxIR4T x p) s).M y=rd s.M y:=by
  let u:=semXIR I (walkIR4 x p) s
  have hu:Inv u.M:=inv_sem I (wf_walkIR4 x p) hs
  have hf:rd u.M y=rd s.M y:=walk_hold hs hp hn (by omega) (by omega) hy hlt
  have hw:WF (sortIR4T x p):=(wf_idxIR4T x p).2
  have hwpass:WF (passIR4T p):=hw.2.2.2.2
  have hlo:Lo (sortPre4 x p):=by
    simp +decide [sortPre4,readAt,Lo,Prim.dst,rN,rA,rW2,rSrc,rDst,rNP,regs]
  let v:=semXIR I (sortPre4 x p) u
  have hv:Inv v.M:=inv_sem I hw.1 hu
  have hsz:v.M.size=s.M.size:=by unfold v u;rw [size_sem,size_sem]
  have hfv:rd v.M y=rd s.M y:=(hframe I _ u hlo y hy).trans hf
  have hvals:rd v.M rSrc=toWord x∧rd v.M rDst=toWord (x+n):=by
    have hN:=(rd_readAt I u hu (d:=rN) (by decide) hp).trans hn
    unfold v
    rw [sortPre4,semXIR_seq]
    have hs':=hu.1
    simp only [regs] at hs'
    simp only [semXIR,runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,size_sem,rSrc,rDst];omega))
      only [rd_set_self,rd_set_ne,hN]
    constructor <;> first | trivial | exact add_toWord _ _
  have passes (m:ℕ) (v:St) (a b:ℕ) (hi:Inv v.M)
      (hz:v.M.size=s.M.size) (h₁:x≤a) (h₂:a≤x+n)
      (h₃:x≤b) (h₄:b≤x+n)
      (ha:rd v.M rSrc=toWord a) (hb:rd v.M rDst=toWord b) :
      rd (iterL (semXIR I (passIR4T p)) rCP m v).M y=rd v.M y:=by
    induction m generalizing v a b with
    | zero => rfl
    | succ m ih =>
      obtain ⟨hf',ha',hb'⟩:=pass_hold hi hp hn hb ha hy (by omega) (by omega) (by omega)
      rw [iterL,ih _ b a (inv_decS (inv_sem I hwpass hi) (by decide))
        (by rw [size_decS,size_sem,hz]) h₃ h₄ h₁ h₂
        (by rw [rd_decS (by decide),hb']) (by rw [rd_decS (by decide),ha']),
        rd_decS (by unfold rCP regs at *;omega),hf']
  rw [idxIR4T,semXIR_seq,sortIR4T,semXIR_seq]
  change rd (semXIR I (.loopK rCP rNP 64 (passIR4T p)) v).M y=_
  rw [semXIR]
  refine (passes _ ⟨entryK rCP rNP 64 v.M,v.o⟩ x (x+n) (inv_entryK (c:=rCP) (n:=rNP) (K:=64) hv (by decide)) (by rw [size_entryK,hsz])
    le_rfl (by omega) (by omega) le_rfl
    (by rw [entryK_frame _ (by decide) (by decide),hvals.1])
    (by rw [entryK_frame _ (by decide) (by decide),hvals.2])).trans ?_
  exact (entryK_frame _ (by unfold rCP regs at *;omega)
    (by unfold cTmp regs at *;omega)).trans hfv
end Lvm6.ProjectedTerminalIndex
