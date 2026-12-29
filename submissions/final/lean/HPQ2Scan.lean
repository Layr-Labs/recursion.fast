import HPQ2BLD
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan.Dsl
open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2)
                                                   def T (k:ℕ):ℕ:=40 + k
                                               def xR:ℕ:=66
                                              def D (d:ℕ):ℕ:=72 + 2 * d
                                       def V (d:ℕ):ℕ:=152 + d
                                      def C (d:ℕ):ℕ:=192 + d
                                def NR:ℕ:=232
inductive WE where
  | lit (w:Word)
  | col
  | var (j:ℕ)
  | ld (a:WE)
  | op (o:XOp) (a b:WE)
def WE.dep:WE→ℕ
  | .ld a => a.dep
  | .op _ a b => max a.dep (b.dep + 1)
  | _ => 0
def wc:WE→ℕ→XIR
  | .lit w,k => .blk [.const (T k) w]
  | .col,k => .blk [.op .or (T k) xR xR]
  | .var j,k => .blk [.op .or (T k) (V j) (V j)]
  | .ld a,k => .seq (wc a k) (.load (T k) (T k))
  | .op o a b,k => .seq (wc a k) (.seq (wc b (k + 1)) (.blk [.op o (T k) (T k) (T (k + 1))]))
def wden (venv:ℕ→Word) (xw:Word) (hp:ℕ→Word):WE→Word
  | .lit w => w
  | .col => xw
  | .var j => venv j
  | .ld a => hp (wden venv xw hp a).toNat
  | .op o a b => o.eval (wden venv xw hp a) (wden venv xw hp b)
def wok (venv:ℕ→Word) (xw:Word) (hp:ℕ→Word):WE→Prop
  | .ld a => wok venv xw hp a∧regs≤(wden venv xw hp a).toNat
  | .op _ a b => wok venv xw hp a∧wok venv xw hp b
  | _ => True
def WRf (Vs:ℕ→Prop):WE→Prop
  | .var j => Vs j
  | .ld a => WRf Vs a
  | .op _ a b => WRf Vs a∧WRf Vs b
  | _ => True
theorem regs_eq:regs=256:=rfl
theorem wc_wf : ∀ (a:WE) (k:ℕ),WF (wc a k)
  | .lit _,k => by simp [wc,WF,Prim.dst,T]; lia
  | .col,k => by simp [wc,WF,Prim.dst,T]; lia
  | .var _,k => by simp [wc,WF,Prim.dst,T]; lia
  | .ld a,k => ⟨wc_wf a k,by show 4≤T k; simp only [T]; lia⟩
  | .op _ a b,k => ⟨wc_wf a k,wc_wf b (k + 1),by simp [WF,Prim.dst,T]; lia⟩
theorem wc_writes : ∀ (a:WE) (k i:ℕ),Writes (wc a k) i→T k≤ i∧i < T (k + a.dep + 1)
  | .lit _,k,i,h => by simp [wc,Writes,Prim.dst,T,WE.dep] at h ⊢; omega
  | .col,k,i,h => by simp [wc,Writes,Prim.dst,T,WE.dep] at h ⊢; omega
  | .var _,k,i,h => by simp [wc,Writes,Prim.dst,T,WE.dep] at h ⊢; omega
  | .ld a,k,i,h => by
    rcases h with h | h
    · have:=wc_writes a k i h; simp only [WE.dep]; exact this
    · simp only [Writes] at h; subst h; simp only [T,WE.dep]; omega
  | .op _ a b,k,i,h => by
    rcases h with h | h | h
    · have:=wc_writes a k i h; simp only [WE.dep,T] at this ⊢; omega
    · have:=wc_writes b (k + 1) i h; simp only [WE.dep,T] at this ⊢; omega
    · simp [Writes,Prim.dst,T,WE.dep] at h ⊢; omega
theorem wc_lok : ∀ (a:WE) (k:ℕ),k + a.dep < 24→LoK (wc a k)
  | .lit _,k,h => by simp [wc,LoK,Prim.dst,T,regs]; lia
  | .col,k,h => by simp [wc,LoK,Prim.dst,T,regs]; lia
  | .var _,k,h => by simp [wc,LoK,Prim.dst,T,regs]; lia
  | .ld a,k,h => ⟨wc_lok a k (by simpa [WE.dep] using h),by simp only [LoK,T,regs]; lia⟩
  | .op _ a b,k,h => by
    simp only [WE.dep] at h
    exact ⟨wc_lok a k (by lia),wc_lok b (k + 1) (by lia),by simp [LoK,Prim.dst,T,regs]; lia⟩
theorem wc_spec (I:Array Word) {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} {Vs:ℕ→Prop} :
    ∀ (a:WE) (k:ℕ) (s:St),Inv s.M→k + a.dep < 24→WRf Vs a→wok venv xw hp a →
      (∀ j,Vs j→j < 40∧rd s.M (V j)=venv j)→ rd s.M xR=xw→(∀ i,regs≤ i→ rd s.M i=hp i) →
      rd (semXIR I (wc a k) s).M (T k)=wden venv xw hp a
  | .lit w,k,s,hM,hk,_,_,_,_,_ => by
    have hs:=hM.1
    simp only [wc,semXIR,runPrims,List.foldl,Prim.run,wden]
    exact rd_set_self (by simp only [T,regs] at *; lia)
  | .col,k,s,hM,hk,_,_,_,hx,_ => by
    have hs:=hM.1
    simp only [wc,semXIR,runPrims,List.foldl,Prim.run,wden]
    rw [rd_set_self (by simp only [T,regs] at *; lia),hx]; simp
  | .var j,k,s,hM,hk,hR,_,hV,_,_ => by
    have hs:=hM.1
    simp only [wc,semXIR,runPrims,List.foldl,Prim.run,wden]
    rw [rd_set_self (by simp only [T,regs] at *; lia),(hV j hR).2]; simp
  | .ld a,k,s,hM,hk,hR,ho,hV,hx,hh => by
    have hs:=hM.1
    have ha:=wc_spec I a k s hM (by simpa [WE.dep] using hk) hR ho.1 hV hx hh
    have hI1:Inv (semXIR I (wc a k) s).M:=inv_sem I (wc_wf a k) hM
    have hs1:=hI1.1
    show rd ((semXIR I (wc a k) s).M.setIfInBounds (T k)
      (rd (semXIR I (wc a k) s).M (rd (semXIR I (wc a k) s).M (T k)).toNat)) (T k)=_
    rw [rd_set_self (by simp only [T,regs] at *; lia),ha,hframeK I _ s _ _ ho.2,hh _ ho.2]
    · rfl
    · exact wc_lok a k (by simpa [WE.dep] using hk)
  | .op o a b,k,s,hM,hk,hR,ho,hV,hx,hh => by
    simp only [WE.dep] at hk
    have hs:=hM.1
    have ha:=wc_spec I a k s hM (by lia) hR.1 ho.1 hV hx hh
    set s1:=semXIR I (wc a k) s
    have hI1:Inv s1.M:=inv_sem I (wc_wf a k) hM
    have hfr1 : ∀ i,i < regs → ¬ (T k≤ i∧i < T (k + a.dep + 1))→ rd s1.M i=rd s.M i :=
      fun i hi hn => frame I _ s (wc_wf a k) hM i hi fun h => hn (wc_writes a k i h)
    have hV1 : ∀ j,Vs j→j < 40∧rd s1.M (V j)=venv j:=fun j hj =>
      ⟨(hV j hj).1,by rw [hfr1 _ (by have:=(hV j hj).1; simp only [V,regs]; lia)
        (by have:=(hV j hj).1; simp only [V,T]; lia)]; exact (hV j hj).2⟩
    have hx1:rd s1.M xR=xw:=by rw [hfr1 _ (by decide) (by simp only [xR,T]; lia)]; exact hx
    have hh1 : ∀ i,regs≤ i→ rd s1.M i=hp i:=fun i hi => by
      rw [hframeK I _ s (wc_lok a k (by lia)) i hi]; exact hh i hi
    have hb:=wc_spec I b (k + 1) s1 hI1 (by lia) hR.2 ho.2 hV1 hx1 hh1
    set s2:=semXIR I (wc b (k + 1)) s1
    have hI2:Inv s2.M:=inv_sem I (wc_wf b (k + 1)) hI1
    have hs2:=hI2.1
    have ha2:rd s2.M (T k)=wden venv xw hp a:=by
      rw [frame I _ s1 (wc_wf b (k + 1)) hI1 _ (by simp only [T,regs]; lia)
        (fun h => by have:=wc_writes b (k + 1) _ h; simp only [T] at this; lia)]
      exact ha
    show rd (runPrims [.op o (T k) (T k) (T (k + 1))] s2.M) (T k)=_
    simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [T,regs] at *; lia),ha2,hb]
    rfl
inductive EE where
  | cst (a b:Word)
  | cell (A:WE)
  | pt (A:WE)
  | lv (j:ℕ)
  | add (a b:EE)
  | mul (a b:EE)
  | inv (a:EE)
  | sum (n:ℕ) (e:EE)
  | prod (n:ℕ) (e:EE)
  | ite (c:WE) (a b:EE)
  | letE (a b:EE)
  | tau (a:EE)
def EE.dep:EE→ℕ
  | .add a b => max a.dep (b.dep + 1)
  | .mul a b => max a.dep (b.dep + 1)
  | .inv a => a.dep
  | .tau a => a.dep
  | .sum _ e => e.dep + 1
  | .prod _ e => e.dep + 1
  | .ite _ a b => max a.dep b.dep
  | .letE a b => max a.dep (b.dep + 1)
  | _ => 0
def EE.wd:EE→ℕ
  | .cell A => A.dep
  | .pt A => A.dep
  | .add a b => max a.wd b.wd
  | .mul a b => max a.wd b.wd
  | .letE a b => max a.wd b.wd
  | .inv a => a.wd
  | .tau a => a.wd
  | .sum _ a => a.wd
  | .prod _ a => a.wd
  | .ite c a b => max c.dep (max a.wd b.wd)
  | _ => 0
                            def mask32:Word:=toWord (2 ^ 32 - 1)
def movD (d j:ℕ):List Prim:=[.op .or (D d) (D j) (D j),.op .or (D d + 1) (D j + 1) (D j + 1)]
def comp:EE→ℕ→XIR
  | .cst a b,d => .blk [.const (D d) a,.const (D d + 1) b]
  | .cell A,d => .seq (wc A 0) (.seq (.load (D d) (T 0))
      (.seq (.blk [.op .add (T 0) (T 0) cOne]) (.load (D d + 1) (T 0))))
  | .pt A,d => .seq (wc A 0) (.seq (copyPoint (D d) (T 0)) (.blk [.const (D d + 1) 0]))
  | .lv j,d => .blk (movD d j)
  | .add a b,d => .seq (comp a d) (.seq (comp b (d + 1)) (.blk (addE2C (D d) (D d) (D (d + 1)))))
  | .mul a b,d => .seq (comp a d) (.seq (comp b (d + 1)) (.blk (mulE2C (D d) (D d) (D (d + 1)))))
  | .inv a,d => .seq (comp a d) (.blk (invE2C (D d) (D d)))
  | .sum n e,d => .seq (.blk [.const (D d) 0,.const (D d + 1) 0,.const NR (toWord n)])
      (.loopK (C d) NR (toWord n) (.seq (.blk [.op .sub (V d) (C d) cOne])
        (.seq (comp e (d + 1)) (.blk (addE2C (D d) (D d) (D (d + 1)))))))
  | .prod n e,d => .seq (.blk [.const (D d) 1,.const (D d + 1) 0,.const NR (toWord n)])
      (.loopK (C d) NR (toWord n) (.seq (.blk [.op .sub (V d) (C d) cOne])
        (.seq (comp e (d + 1)) (.blk (mulE2C (D d) (D d) (D (d + 1)))))))
  | .ite c a b,d => .seq (wc c 0) (.ite (T 0) (comp a d) (comp b d))
  | .letE a b,d => .seq (comp a d) (.seq (comp b (d + 1)) (.blk (movD d (d + 1))))
  | .tau a,d => .seq (comp a d) (.seq (.blk [.op .or (T 0) (D d) (D d)])
      (.seq (basisCode (T 0) gates.reverse) (.seq (.blk [.const (T 1) mask32,.op .and (T 0) (T 0) (T 1)])
        (.seq (copyPoint (D d) (T 0)) (.blk [.const (D d + 1) 0])))))
noncomputable def eden:EE→ℕ→(ℕ→E2)→(ℕ→Word)→Word→(ℕ→Word)→E2
  | .cst a b,_,_,_,_,_ => ⟨wK a,wK b⟩
  | .cell A,_,_,venv,xw,hp =>
      ⟨wK (hp (wden venv xw hp A).toNat),wK (hp ((wden venv xw hp A).toNat + 1))⟩
  | .pt A,_,_,venv,xw,hp => ⟨wK (toWord (encode (wden venv xw hp A).toNat)),wK 0⟩
  | .lv j,_,env,_,_,_ => env j
  | .add a b,d,env,venv,xw,hp => eden a d env venv xw hp + eden b (d + 1) env venv xw hp
  | .mul a b,d,env,venv,xw,hp => eden a d env venv xw hp * eden b (d + 1) env venv xw hp
  | .inv a,d,env,venv,xw,hp => (eden a d env venv xw hp)⁻¹
  | .sum n e,d,env,venv,xw,hp =>
      ∑ v∈range n,eden e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .prod n e,d,env,venv,xw,hp =>
      ∏ v∈range n,eden e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .ite c a b,d,env,venv,xw,hp =>
      if wden venv xw hp c=0 then eden b d env venv xw hp else eden a d env venv xw hp
  | .letE a b,d,env,venv,xw,hp =>
      eden b (d + 1) (Function.update env d (eden a d env venv xw hp)) venv xw hp
  | .tau a,d,env,venv,xw,hp =>
      ⟨wK (toWord (encode (decode (eden a d env venv xw hp).re.toBitVec.toNat % 2 ^ 32))),wK 0⟩
def eok:EE→ℕ→(ℕ→E2)→(ℕ→Word)→Word→(ℕ→Word)→Prop
  | .cst _ _,_,_,_,_,_ => True
  | .cell A,_,_,venv,xw,hp => wok venv xw hp A∧regs≤(wden venv xw hp A).toNat ∧
      (wden venv xw hp A).toNat + 1 < 2 ^ 64
  | .pt A,_,_,venv,xw,hp => wok venv xw hp A
  | .lv _,_,_,_,_,_ => True
  | .add a b,d,env,venv,xw,hp => eok a d env venv xw hp∧eok b (d + 1) env venv xw hp
  | .mul a b,d,env,venv,xw,hp => eok a d env venv xw hp∧eok b (d + 1) env venv xw hp
  | .inv a,d,env,venv,xw,hp => eok a d env venv xw hp
  | .sum n e,d,env,venv,xw,hp =>
      n < 2 ^ 64 ∧ ∀ v < n,eok e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .prod n e,d,env,venv,xw,hp =>
      n < 2 ^ 64 ∧ ∀ v < n,eok e (d + 1) env (Function.update venv d (toWord v)) xw hp
  | .ite c a b,d,env,venv,xw,hp => wok venv xw hp c ∧
      (if wden venv xw hp c=0 then eok b d env venv xw hp else eok a d env venv xw hp)
  | .letE a b,d,env,venv,xw,hp => eok a d env venv xw hp ∧
      eok b (d + 1) (Function.update env d (eden a d env venv xw hp)) venv xw hp
  | .tau a,d,env,venv,xw,hp => eok a d env venv xw hp
def Rf:EE→ℕ→(ℕ→Prop)→(ℕ→Prop)→Prop
  | .cst _ _,_,_,_ => True
  | .cell A,_,_,Vs => WRf Vs A
  | .pt A,_,_,Vs => WRf Vs A
  | .lv j,_,L,_ => L j
  | .add a b,d,L,Vs => Rf a d L Vs∧Rf b (d + 1) L Vs
  | .mul a b,d,L,Vs => Rf a d L Vs∧Rf b (d + 1) L Vs
  | .inv a,d,L,Vs => Rf a d L Vs
  | .tau a,d,L,Vs => Rf a d L Vs
  | .sum _ e,d,L,Vs => Rf e (d + 1) L (fun j => Vs j∨j=d)
  | .prod _ e,d,L,Vs => Rf e (d + 1) L (fun j => Vs j∨j=d)
  | .ite c a b,d,L,Vs => WRf Vs c∧Rf a d L Vs∧Rf b d L Vs
  | .letE a b,d,L,Vs => Rf a d L Vs∧Rf b (d + 1) (fun j => L j∨j=d) Vs
def InW (d i:ℕ):Prop :=
  (4≤ i∧i < 24)∨(40≤ i∧i < 64)∨(D d≤ i∧i < 152)∨(V d≤ i∧i < 192) ∨
    (C d≤ i∧i < 232)∨i=NR
structure Ctx (d:ℕ) (L Vs:ℕ→Prop) (env:ℕ→E2) (venv:ℕ→Word) (xw:Word)
    (hp:ℕ→Word) (M:Mem):Prop where
  inv:Inv M
  lets : ∀ j,L j→j < d∧rdE2 M (D j)=env j
  vars : ∀ j,Vs j→j < d∧rd M (V j)=venv j
  col:rd M xR=xw
  heap : ∀ i,regs≤ i→ rd M i=hp i
theorem rdE2_congr' {M M':Mem} {a:ℕ} (h0:rd M' a=rd M a) (h1:rd M' (a + 1)=rd M (a + 1)) :
    rdE2 M' a=rdE2 M a:=by
  unfold Lvm6.X.rdE2 rdK
  rw [h0,h1]
theorem Ctx.frame {d:ℕ} {L Vs:ℕ→Prop} {env venv xw hp} {M M':Mem}
    (h:Ctx d L Vs env venv xw hp M) (hd:d≤39) (hI:Inv M')
    (hr : ∀ i,i < regs → ¬ InW d i→ rd M' i=rd M i) (hh : ∀ i,regs≤ i→ rd M' i=rd M i) :
    Ctx d L Vs env venv xw hp M':=by
  refine ⟨hI,fun j hj => ⟨(h.lets j hj).1,?_⟩,fun j hj => ⟨(h.vars j hj).1,?_⟩,?_,fun i hi => ?_⟩
  · have:=(h.lets j hj).1
    rw [rdE2_congr' (hr (D j) (by simp only [D,regs]; omega) (by simp only [InW,D,V,C,NR]; omega))
      (hr (D j + 1) (by simp only [D,regs]; omega) (by simp only [InW,D,V,C,NR]; omega))]
    exact (h.lets j hj).2
  · have:=(h.vars j hj).1
    rw [hr _ (by simp only [V,regs]; omega) (by simp only [InW,D,V,C,NR]; omega)]
    exact (h.vars j hj).2
  · rw [hr _ (by decide) (by simp only [InW,D,V,C,NR,xR]; omega)]; exact h.col
  · rw [hh i hi]; exact h.heap i hi
theorem Ctx.mono {d:ℕ} {L Vs:ℕ→Prop} {env venv xw hp} {M:Mem}
    (h:Ctx d L Vs env venv xw hp M):Ctx (d + 1) L Vs env venv xw hp M :=
  ⟨h.inv,fun j hj => ⟨by have:=(h.lets j hj).1; lia,(h.lets j hj).2⟩,
    fun j hj => ⟨by have:=(h.vars j hj).1; lia,(h.vars j hj).2⟩,h.col,h.heap⟩
theorem Ctx.bindL {d:ℕ} {L Vs:ℕ→Prop} {env venv xw hp} {M:Mem}
    (h:Ctx d L Vs env venv xw hp M) {a:E2} (ha:rdE2 M (D d)=a) :
    Ctx (d + 1) (fun j => L j∨j=d) Vs (Function.update env d a) venv xw hp M:=by
  refine ⟨h.inv,fun j hj => ?_,fun j hj => ⟨by have:=(h.vars j hj).1; lia,(h.vars j hj).2⟩,
    h.col,h.heap⟩
  rcases hj with hj | rfl
  · have:=(h.lets j hj).1
    refine ⟨by lia,?_⟩
    rw [Function.update_of_ne (show j≠d by lia)]; exact (h.lets j hj).2
  · exact ⟨by lia,by rw [Function.update_self]; exact ha⟩
theorem Ctx.bindV {d:ℕ} {L Vs:ℕ→Prop} {env venv xw hp} {M:Mem}
    (h:Ctx d L Vs env venv xw hp M) {w:Word} (hw:rd M (V d)=w) :
    Ctx (d + 1) L (fun j => Vs j∨j=d) env (Function.update venv d w) xw hp M:=by
  refine ⟨h.inv,fun j hj => ⟨by have:=(h.lets j hj).1; lia,(h.lets j hj).2⟩,fun j hj => ?_,
    h.col,h.heap⟩
  rcases hj with hj | rfl
  · have:=(h.vars j hj).1
    refine ⟨by lia,?_⟩
    rw [Function.update_of_ne (show j≠d by lia)]; exact (h.vars j hj).2
  · exact ⟨by lia,by rw [Function.update_self]; exact hw⟩
theorem Ctx.run (I:Array Word) {P:XIR} {d:ℕ} {L Vs:ℕ→Prop} {env venv xw hp} {s:St}
    (h:Ctx d L Vs env venv xw hp s.M) (hd:d≤39) (hwf:WF P) (hlo:LoK P)
    (hw : ∀ i,Writes P i→InW d i):Ctx d L Vs env venv xw hp (semXIR I P s).M :=
  h.frame hd (inv_sem I hwf h.inv) (fun i hi hn => Lvm.X.frame I P s hwf h.inv i hi fun hW => hn (hw i hW))
    (fun i hi => hframeK I P s hlo i hi)
theorem lok_basis (r:ℕ) (hr:r < regs) : ∀ gs,LoK (basisCode r gs)
  | [] => by simp [basisCode,LoK]
  | g :: gs => ⟨by simp [LoK,shearCode,Prim.dst,regs] at hr ⊢; omega,lok_basis r hr gs⟩
theorem writes_basis {r i:ℕ} (gs:List Shear) (h:Writes (basisCode r gs) i) :
    i=r∨i=7∨i=8:=by
  by_contra hn
  simp only [not_or] at hn
  exact basis_no_write r i hn.1 hn.2.1 hn.2.2 gs h
theorem lok_copyPoint (d b:ℕ) (hd:d < regs):LoK (copyPoint d b) :=
  ⟨by simp [LoK,Prim.dst]; exact hd,lok_basis d hd gates⟩
theorem writes_copyPoint {d b i:ℕ} (h:Writes (copyPoint d b) i):i=d∨i=7∨i=8:=by
  rcases h with h | h
  · simp [Writes,Prim.dst] at h; lia
  · exact writes_basis gates h
theorem dstOk_writes {d i:ℕ} {ps:List Prim} (h:DstOk d ps) (hw:Writes (.blk ps) i) :
    (5≤ i∧i < 24)∨i=d∨i=d + 1:=by
  obtain ⟨p,hp,rfl⟩:=hw
  exact h p hp
theorem dstOk_lok {d:ℕ} {ps:List Prim} (h:DstOk d ps) (hd:d + 1 < regs):LoK (.blk ps) :=
  fun p hp => by have:=h p hp; simp only [regs] at *; lia
theorem dstOk_wf {d:ℕ} {ps:List Prim} (h:DstOk d ps) (hd:4≤d):WF (.blk ps) :=
  fun p hp => by have:=h p hp; lia
theorem InW_mono {d i:ℕ} (h:InW (d + 1) i):InW d i:=by
  simp only [InW,D,V,C,NR] at *; omega
theorem wc_InW {A:WE} {d i:ℕ} (hA:A.dep≤20) (h:Writes (wc A 0) i):InW d i:=by
  have:=wc_writes A 0 i h; simp only [InW,T] at *; lia
private theorem dst_in_range {d i:ℕ} {ps:List Prim} (hd:d≤38)
    (h:DstOk (D d) ps) (hw:Writes (.blk ps) i) : InW d i := by
  rcases dstOk_writes h hw with h | h | h
  · exact Or.inl ⟨Nat.le_trans (by decide) h.1,h.2⟩
  · exact Or.inr (Or.inr (Or.inl (by simp only [D] at *; omega)))
  · exact Or.inr (Or.inr (Or.inl (by simp only [D] at *; omega)))

private theorem copy_in_range {d i:ℕ} (hd:d≤38) (h:Writes (copyPoint (D d) (T 0)) i) :
    InW d i := by
  rcases writes_copyPoint h with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (by simp only [D]; omega)))
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
theorem comp_writes : ∀ (e:EE) (d:ℕ),d + e.dep≤38→e.wd≤20 → ∀ i,Writes (comp e d) i→InW d i
  | .cst _ _,d,_,_,i,h => by
    simp [comp,Writes,Prim.dst] at h; simp only [InW,D,V,C,NR] at *; lia
  | .cell A,d,hd,hw,i,h => by
    simp only [EE.wd] at hw
    rcases h with h | h | h | h
    · exact wc_InW hw h
    · simp only [Writes] at h; simp only [InW,D,V,C,NR,EE.dep] at *; lia
    · simp [Writes,Prim.dst,T] at h; simp only [InW]; lia
    · simp only [Writes] at h; simp only [InW,D,V,C,NR,EE.dep] at *; lia
  | .pt A,d,hd,hw,i,h => by
    simp only [EE.wd] at hw
    rcases h with h | h | h
    · exact wc_InW hw h
    · exact copy_in_range (Nat.le_trans (Nat.le_add_right _ _) hd) h
    · simp [Writes,Prim.dst] at h; simp only [InW,D,V,C,NR,EE.dep] at *; lia
  | .lv j,d,hd,_,i,h => by
    simp [comp,movD,Writes,Prim.dst] at h; simp only [InW,D,V,C,NR,EE.dep] at *; lia
  | .add a b,d,hd,hw,i,h => by
    simp only [EE.dep,EE.wd] at hd hw
    rcases h with h | h | h
    · exact comp_writes a d (by lia) (by lia) i h
    · exact InW_mono (comp_writes b (d + 1) (by lia) (by lia) i h)
    · exact dst_in_range (Nat.le_trans (Nat.le_add_right _ _) hd) (addE2C_dst _ _ _) h
  | .mul a b,d,hd,hw,i,h => by
    simp only [EE.dep,EE.wd] at hd hw
    rcases h with h | h | h
    · exact comp_writes a d (by lia) (by lia) i h
    · exact InW_mono (comp_writes b (d + 1) (by lia) (by lia) i h)
    · exact dst_in_range (Nat.le_trans (Nat.le_add_right _ _) hd) (mulE2C_dst _ _ _) h
  | .inv a,d,hd,hw,i,h => by
    simp only [EE.dep,EE.wd] at hd hw
    rcases h with h | h
    · exact comp_writes a d (by lia) (by lia) i h
    · exact dst_in_range (Nat.le_trans (Nat.le_add_right _ _) hd) (invE2C_dst _ _) h
  | .sum n e,d,hd,hw,i,h => by
    simp only [EE.dep,EE.wd] at hd hw
    rcases h with h | h | h | h | h | h
    · simp [Writes,Prim.dst] at h; simp only [InW,D,V,C,NR] at *; lia
    · simp only [InW,D,V,C,NR] at *; lia
    · simp only [cTmp] at h; simp only [InW]; lia
    · simp [Writes,Prim.dst] at h; simp only [InW,D,V,C,NR] at *; lia
    · exact InW_mono (comp_writes e (d + 1) (by lia) hw i h)
    · exact dst_in_range (Nat.le_trans (Nat.le_add_right _ _) hd) (addE2C_dst _ _ _) h
  | .prod n e,d,hd,hw,i,h => by
    simp only [EE.dep,EE.wd] at hd hw
    rcases h with h | h | h | h | h | h
    · simp [Writes,Prim.dst] at h; simp only [InW,D,V,C,NR] at *; lia
    · simp only [InW,D,V,C,NR] at *; lia
    · simp only [cTmp] at h; simp only [InW]; lia
    · simp [Writes,Prim.dst] at h; simp only [InW,D,V,C,NR] at *; lia
    · exact InW_mono (comp_writes e (d + 1) (by lia) hw i h)
    · exact dst_in_range (Nat.le_trans (Nat.le_add_right _ _) hd) (mulE2C_dst _ _ _) h
  | .ite c a b,d,hd,hw,i,h => by
    simp only [EE.dep,EE.wd] at hd hw
    rcases h with h | h | h
    · exact wc_InW (by lia) h
    · exact comp_writes a d (by lia) (by lia) i h
    · exact comp_writes b d (by lia) (by lia) i h
  | .letE a b,d,hd,hw,i,h => by
    simp only [EE.dep,EE.wd] at hd hw
    rcases h with h | h | h
    · exact comp_writes a d (by lia) (by lia) i h
    · exact InW_mono (comp_writes b (d + 1) (by lia) (by lia) i h)
    · simp [movD,Writes,Prim.dst] at h; simp only [InW,D,V,C,NR] at *; lia
  | .tau a,d,hd,hw,i,h => by
    simp only [EE.dep,EE.wd] at hd hw
    rcases h with h | h | h | h | h | h
    · exact comp_writes a d (by lia) (by lia) i h
    · simp [Writes,Prim.dst] at h; simp only [InW,T] at *; lia
    · rcases writes_basis _ h with h | h | h <;> simp only [InW,T] at * <;> omega
    · simp [Writes,Prim.dst] at h; simp only [InW,T] at *; lia
    · exact copy_in_range (Nat.le_trans (Nat.le_add_right _ _) hd) h
    · simp [Writes,Prim.dst] at h; simp only [InW,D,V,C,NR,EE.dep] at *; lia
theorem body_not_C {e:EE} {d:ℕ} (hd:d + 1 + e.dep≤38) (hw:e.wd≤20) (M:List Prim)
    (hM:DstOk (D d) M) :
    ¬ Writes (.seq (.blk [.op .sub (V d) (C d) cOne]) (.seq (comp e (d + 1)) (.blk M))) (C d):=by
  rintro (h | h | h)
  · simp [Writes,Prim.dst,V,C] at h
  · have:=comp_writes e (d + 1) hd hw _ h; simp only [InW,D,V,C,NR] at this; omega
  · rcases dstOk_writes hM h with h | h | h <;> simp only [D,C] at h <;> omega
theorem comp_wf : ∀ (e:EE) (d:ℕ),d + e.dep≤38→e.wd≤20→WF (comp e d)
  | .cst _ _,d,_,_ => by simp [comp,WF,Prim.dst,D]; lia
  | .cell A,d,_,_ => ⟨wc_wf A 0,by show 4≤D d; simp only [D]; lia,
      by simp [WF,Prim.dst,T],by show 4≤D d + 1; simp only [D]; lia⟩
  | .pt A,d,_,_ => ⟨wc_wf A 0,copyPoint_wf _ _ (by simp only [D]; lia),
      by simp [WF,Prim.dst,D]; lia⟩
  | .lv j,d,_,_ => by simp [comp,movD,WF,Prim.dst,D]; lia
  | .add a b,d,hd,hw => by
    simp only [EE.dep,EE.wd] at hd hw
    exact ⟨comp_wf a d (by lia) (by lia),comp_wf b (d + 1) (by lia) (by lia),
      dstOk_wf (addE2C_dst _ _ _) (by simp only [D]; lia)⟩
  | .mul a b,d,hd,hw => by
    simp only [EE.dep,EE.wd] at hd hw
    exact ⟨comp_wf a d (by lia) (by lia),comp_wf b (d + 1) (by lia) (by lia),
      dstOk_wf (mulE2C_dst _ _ _) (by simp only [D]; lia)⟩
  | .inv a,d,hd,hw => by
    simp only [EE.dep,EE.wd] at hd hw
    exact ⟨comp_wf a d (by lia) (by lia),dstOk_wf (invE2C_dst _ _) (by simp only [D]; lia)⟩
  | .sum n e,d,hd,hw => by
    simp only [EE.dep,EE.wd] at hd hw
    refine ⟨by simp [WF,Prim.dst,D,NR]; lia,⟨by simp only [C,NR,cTmp]; lia,
      by simp only [C,regs]; lia,body_not_C (by lia) hw _ (addE2C_dst _ _ _),
      by simp [WF,Prim.dst,V]; lia,comp_wf e (d + 1) (by lia) hw,
      dstOk_wf (addE2C_dst _ _ _) (by simp only [D]; lia)⟩⟩
  | .prod n e,d,hd,hw => by
    simp only [EE.dep,EE.wd] at hd hw
    refine ⟨by simp [WF,Prim.dst,D,NR]; lia,⟨by simp only [C,NR,cTmp]; lia,
      by simp only [C,regs]; lia,body_not_C (by lia) hw _ (mulE2C_dst _ _ _),
      by simp [WF,Prim.dst,V]; lia,comp_wf e (d + 1) (by lia) hw,
      dstOk_wf (mulE2C_dst _ _ _) (by simp only [D]; lia)⟩⟩
  | .ite c a b,d,hd,hw => by
    simp only [EE.dep,EE.wd] at hd hw
    exact ⟨wc_wf c 0,comp_wf a d (by lia) (by lia),comp_wf b d (by lia) (by lia)⟩
  | .letE a b,d,hd,hw => by
    simp only [EE.dep,EE.wd] at hd hw
    exact ⟨comp_wf a d (by lia) (by lia),comp_wf b (d + 1) (by lia) (by lia),
      by simp [movD,WF,Prim.dst,D]; lia⟩
  | .tau a,d,hd,hw => by
    simp only [EE.dep,EE.wd] at hd hw
    exact ⟨comp_wf a d (by lia) (by lia),by simp [WF,Prim.dst,T],
      basis_wf _ (by simp only [T]; lia) _,by simp [WF,Prim.dst,T],
      copyPoint_wf _ _ (by simp only [D]; lia),by simp [WF,Prim.dst,D]; lia⟩
private def regCode : XIR → Prop
  | .seq a b | .ite _ a b => regCode a ∧ regCode b
  | .loopK _ _ _ b => regCode b
  | .store _ _ | .loopT _ _ _ _ => False
  | _ => True

private theorem reg_lok (x:XIR) (hx:regCode x) (hw:∀ i, Writes x i → i < regs) : LoK x := by
  induction x with
  | blk ps => exact fun p hp => hw p.dst ⟨p,hp,rfl⟩
  | load d _ | input d _ => exact hw d rfl
  | store | loopT => exact False.elim hx
  | out => exact trivial
  | seq a b ha hb | ite _ a b ha hb =>
    exact ⟨ha hx.1 (fun i h => hw i (Or.inl h)),hb hx.2 (fun i h => hw i (Or.inr h))⟩
  | loopK c n k b hb =>
    exact ⟨hw c (Or.inl rfl),hb hx (fun i h => hw i (Or.inr (Or.inr h)))⟩

private theorem wc_reg (a:WE) (k:ℕ) : regCode (wc a k) := by
  induction a generalizing k <;> simp only [wc,regCode, *,and_self]

private theorem basis_reg (d:ℕ) (gs:List Shear) : regCode (basisCode d gs) := by
  induction gs <;> simp only [basisCode,regCode, *,and_self]

private theorem comp_reg (e:EE) (d:ℕ) : regCode (comp e d) := by
  induction e generalizing d <;> simp only [comp,regCode,copyPoint,wc_reg,basis_reg, *,and_self]

theorem comp_lok : ∀ (e:EE) (d:ℕ),d + e.dep≤38→e.wd≤20→LoK (comp e d) := by
  intro e d hd hw
  apply reg_lok _ (comp_reg e d)
  intro i h
  have hi:=comp_writes e d hd hw i h
  simp only [InW,NR,regs] at hi ⊢
  omega
theorem rdE2_mk (M:Mem) (r:ℕ):rdE2 M r=⟨wK (rd M r),wK (rd M (r + 1))⟩:=rfl
theorem sem_blk (I:Array Word) (ps:List Prim) (t:St):semXIR I (.blk ps) t=⟨runPrims ps t.M,t.o⟩ :=
  rfl
theorem sem_seq (I:Array Word) (p q:XIR) (t:St):semXIR I (.seq p q) t=semXIR I q (semXIR I p t) :=
  rfl
theorem sem_load (I:Array Word) (d a:ℕ) (t:St) :
    semXIR I (.load d a) t=⟨t.M.setIfInBounds d (rd t.M (rd t.M a).toNat),t.o⟩:=rfl
theorem Ctx.wcV {d:ℕ} {L Vs:ℕ→Prop} {env venv xw hp} {M:Mem} (h:Ctx d L Vs env venv xw hp M)
    (hd:d≤39) : ∀ j,Vs j→j < 40∧rd M (V j)=venv j :=
  fun j hj => ⟨by have:=(h.vars j hj).1; lia,(h.vars j hj).2⟩
theorem cOne_val {M:Mem} (hM:Inv M):rd M cOne=1:=hM.2 0 (by decide)
theorem toNat_add_one {w:Word} (h:w.toNat + 1 < 2 ^ 64):(XOp.add.eval w 1).toNat=w.toNat + 1:=by
  show (w + 1).toNat=_
  rw [BitVec.toNat_add,show (1:Word).toNat=1 from rfl,Nat.mod_eq_of_lt h]
theorem and_mask_toNat {n:ℕ} (hn:n < 2 ^ 64):(XOp.and.eval (toWord n) mask32).toNat=n % 2 ^ 32:=by
  show (toWord n &&& toWord (2 ^ 32 - 1)).toNat=_
  rw [BitVec.toNat_and,toNat_toWord hn,toNat_toWord (by norm_num),Nat.and_two_pow_sub_one_eq_mod]
theorem sub_one_word {m:ℕ} (hm:m + 1 < 2 ^ 64):XOp.sub.eval (toWord (m + 1)) 1=toWord m:=by
  rw [show (1:Word)=toWord 1 from rfl,sub_toWord hm (by lia)]; rfl
theorem loop_fold (I:Array Word) {d n:ℕ} {e:EE} {L Vs:ℕ→Prop} {env venv xw hp}
    (hn:n < 2 ^ 64) (hd:d + 1 + e.dep≤38) (hw:e.wd≤20) (f:ℕ→E2)
    (IH : ∀ v < n,∀ t:St,Ctx (d + 1) L (fun j => Vs j∨j=d) env (Function.update venv d (toWord v)) xw hp t.M →
      rdE2 (semXIR I (comp e (d + 1)) t).M (D (d + 1))=f v)
    (Mc:List Prim) (hMc:DstOk (D d) Mc) (g:E2→E2→E2)
    (hg : ∀ M:Mem,Inv M→ rdE2 (runPrims Mc M) (D d)=g (rdE2 M (D d)) (rdE2 M (D (d + 1))))
    (F:ℕ→E2) (hF : ∀ m < n,F m=g (F (m + 1)) (f m))
    (s:St) (hs:Ctx d L Vs env venv xw hp s.M) (h0:rdE2 s.M (D d)=F n) (hN:rd s.M NR=toWord n) :
    let r:=semXIR I (.loopK (C d) NR (toWord n) (.seq (.blk [.op .sub (V d) (C d) cOne])
      (.seq (comp e (d + 1)) (.blk Mc)))) s
    rdE2 r.M (D d)=F 0∧Ctx d L Vs env venv xw hp r.M:=by
  intro r
  have hd39:d≤39:=by lia
  let P:ℕ→St→Prop:=fun j t =>
    Ctx d L Vs env venv xw hp t.M∧rd t.M (C d)=toWord (n - j)∧rdE2 t.M (D d)=F (n - j)
  have hfin:P n r:=by
    refine loopK_run I _ P s hs.inv (by simp only [C]; lia) (by simp only [C,regs]; lia)
      (by simp only [NR,C]; lia) hN hn ?_ ?_
    · have hfr : ∀ i,i≠C d→i≠cTmp→ rd (entryK (C d) NR (toWord n) s.M) i=rd s.M i :=
        fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
      refine ⟨hs.frame hd39 (inv_entryK hs.inv (by simp only [C]; lia))
        (fun i _ hn' => hfr i (fun h => hn' (by simp only [InW,h,C]; lia))
          (fun h => hn' (by simp only [InW,h,cTmp]; lia)))
        (fun i hi => hfr i (by simp only [C,regs] at *; lia) (by simp only [cTmp,regs] at *; lia)),
        ?_,?_⟩
      · exact entryK_count hs.inv (by simp only [C]; lia) (by simp only [C,regs]; lia)
          (by simp only [NR,C]; lia) hN
      · show rdE2 (entryK (C d) NR (toWord n) s.M) (D d)=F (n - 0)
        rw [rdE2_congr' (hfr _ (by simp only [D,C]; lia) (by simp only [D,cTmp]; lia))
          (hfr _ (by simp only [D,C]; lia) (by simp only [D,cTmp]; lia)),h0,Nat.sub_zero]
    · intro j t hj ⟨hc,hC,hA⟩
      have hs:=hc.inv.1
      set m:=n - j - 1 with hm
      have hnj:n - j=m + 1:=by lia
      set t1:=semXIR I (.blk [.op .sub (V d) (C d) cOne]) t
      have hv1:rd t1.M (V d)=toWord m:=by
        show rd (runPrims [.op .sub (V d) (C d) cOne] t.M) (V d)=_
        simp only [runPrims,List.foldl,Prim.run]
        rw [rd_set_self (by simp only [V,regs] at *; lia),hC,cOne_val hc.inv,hnj,
          sub_one_word (by lia)]
      have hfr1 : ∀ i,i≠V d→ rd t1.M i=rd t.M i:=fun i hi => by
        show rd (runPrims [.op .sub (V d) (C d) cOne] t.M) i=_
        simp only [runPrims,List.foldl,Prim.run]; exact rd_set_ne (Ne.symm hi)
      have hw1:WF (.blk [.op .sub (V d) (C d) cOne]):=by simp [WF,Prim.dst,V]; lia
      have hl1:LoK (.blk [.op .sub (V d) (C d) cOne]):=by simp [LoK,Prim.dst,V,regs]; lia
      have hc1:Ctx d L Vs env venv xw hp t1.M:=hc.run I hd39 hw1 hl1 (fun i h => by
        obtain ⟨p,hp,rfl⟩:=h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        subst hp; simp only [InW,Prim.dst,V]; lia)
      set t2:=semXIR I (comp e (d + 1)) t1
      have hval:=IH m (by lia) t1 (hc1.bindV hv1)
      have hwf2:=comp_wf e (d + 1) (by lia) hw
      have hfr2 : ∀ i,i < regs → ¬ InW (d + 1) i→ rd t2.M i=rd t1.M i:=fun i hi hn' =>
        Lvm.X.frame I _ t1 hwf2 hc1.inv i hi fun h => hn' (comp_writes e (d + 1) (by lia) hw i h)
      have hc2:Ctx d L Vs env venv xw hp t2.M:=hc1.run I hd39 hwf2 (comp_lok e (d + 1) (by lia) hw)
        (fun i h => InW_mono (comp_writes e (d + 1) (by lia) hw i h))
      have hA2:rdE2 t2.M (D d)=F (m + 1):=by
        rw [rdE2_congr' (hfr2 _ (by simp only [D,regs]; lia) (by simp only [InW,D,V,C,NR]; lia))
          (hfr2 _ (by simp only [D,regs]; lia) (by simp only [InW,D,V,C,NR]; lia)),
          rdE2_congr' (hfr1 _ (by simp only [D,V]; lia)) (hfr1 _ (by simp only [D,V]; lia)),hA,hnj]
      have hC2:rd t2.M (C d)=toWord (m + 1):=by
        rw [hfr2 _ (by simp only [C,regs]; lia) (by simp only [InW,D,V,C,NR]; lia),
          hfr1 _ (by simp only [C,V]; lia),hC,hnj]
      set t3:=semXIR I (.blk Mc) t2
      have hA3:rdE2 t3.M (D d)=F m:=by
        show rdE2 (runPrims Mc t2.M) (D d)=_
        rw [hg _ hc2.inv,hA2,hval,← hF m (by lia)]
      have hc3:Ctx d L Vs env venv xw hp t3.M:=hc2.run I hd39 (dstOk_wf hMc (by simp only [D]; lia))
        (dstOk_lok hMc (by simp only [D,regs]; lia))
        (fun i h => by rcases dstOk_writes hMc h with h | h | h <;> simp only [InW,D] at h ⊢ <;> omega)
      have hC3:rd t3.M (C d)=toWord (m + 1):=by
        rw [show t3.M=runPrims Mc t2.M from rfl,
          frame_of_dstOk hMc _ (by simp only [C]; lia) (by simp only [C,D]; lia)
            (by simp only [C,D]; lia),hC2]
      have e3:semXIR I (.seq (.blk [.op .sub (V d) (C d) cOne]) (.seq (comp e (d + 1)) (.blk Mc))) t=t3 :=
        rfl
      rw [e3]
      have hs3:=hc3.inv.1
      refine ⟨hc3.frame hd39 (inv_decS hc3.inv (by simp only [C]; lia))
        (fun i _ hn' => rd_decS (fun h => hn' (by simp only [InW,← h,C]; lia)) _)
        (fun i hi => rd_decS (by simp only [C,regs] at *; lia) _),?_,?_⟩
      · rw [show n - (j + 1)=m by lia]
        exact rd_decS_self hc3.inv (by simp only [C,regs]; lia) hC3 (by lia)
      · rw [show n - (j + 1)=m by lia,rdE2_congr' (rd_decS (by simp only [C,D]; lia) _)
          (rd_decS (by simp only [C,D]; lia) _)]
        exact hA3
  obtain ⟨hc,-,hA⟩:=hfin
  rw [Nat.sub_self] at hA
  exact ⟨hA,hc⟩
theorem e2_zero:(⟨wK 0,wK 0⟩:E2)=0:=rfl
theorem e2_one:(⟨wK 1,wK 0⟩:E2)=1:=rfl
theorem Ctx.runC (I:Array Word) {e:EE} {d:ℕ} {L Vs:ℕ→Prop} {env venv xw hp} {s:St}
    (h:Ctx d L Vs env venv xw hp s.M) (hd:d + e.dep≤38) (hw:e.wd≤20) :
    Ctx d L Vs env venv xw hp (semXIR I (comp e d) s).M :=
  h.run I (by lia) (comp_wf e d hd hw) (comp_lok e d hd hw) (comp_writes e d hd hw)
theorem comp_keepD (I:Array Word) {b:EE} {d:ℕ} (hd:d + 1 + b.dep≤38) (hw:b.wd≤20) (t:St)
    (ht:Inv t.M):rdE2 (semXIR I (comp b (d + 1)) t).M (D d)=rdE2 t.M (D d):=by
  have hfr : ∀ i,i < regs → ¬ InW (d + 1) i→ rd (semXIR I (comp b (d + 1)) t).M i=rd t.M i :=
    fun i hi hn' => Lvm.X.frame I _ t (comp_wf b (d + 1) hd hw) ht i hi fun h =>
      hn' (comp_writes b (d + 1) hd hw i h)
  exact rdE2_congr' (hfr _ (by simp only [D,regs]; omega) (by simp only [InW,D,V,C,NR]; omega))
    (hfr _ (by simp only [D,regs]; omega) (by simp only [InW,D,V,C,NR]; omega))
theorem opnd_D {d:ℕ} (hd:d≤39):E2K.Opnd (D d):=by simp only [E2K.Opnd,D,regs]; lia
theorem rd_load_self (I:Array Word) {d a:ℕ} {t:St} (hd:d < t.M.size) :
    rd (semXIR I (.load d a) t).M d=rd t.M (rd t.M a).toNat:=rd_set_self hd
theorem rd_load_ne (I:Array Word) {d a i:ℕ} {t:St} (hi:d≠i) :
    rd (semXIR I (.load d a) t).M i=rd t.M i:=rd_set_ne hi
theorem size_load (I:Array Word) (d a:ℕ) (t:St):(semXIR I (.load d a) t).M.size=t.M.size :=
  size_set ..
theorem rd_op_self (I:Array Word) {o:XOp} {d a b:ℕ} {t:St} (hd:d < t.M.size) :
    rd (semXIR I (.blk [.op o d a b]) t).M d=o.eval (rd t.M a) (rd t.M b):=rd_set_self hd
theorem rd_op_ne (I:Array Word) {o:XOp} {d a b i:ℕ} {t:St} (hi:d≠i) :
    rd (semXIR I (.blk [.op o d a b]) t).M i=rd t.M i:=rd_set_ne hi
theorem movD_spec {M:Mem} (hM:Inv M) {d j:ℕ} (hd:D d + 1 < regs) (hj:D d≠D j + 1) :
    rdE2 (runPrims (movD d j) M) (D d)=rdE2 M (D j):=by
  have hs:=hM.1
  have h1:D d < M.size:=by omega
  have h2:D d + 1 < M.size:=by omega
  have n1:D d + 1≠D d:=by omega
  rw [rdE2_mk,rdE2_mk]
  simp [movD,runPrims,Prim.run,rd_set,h1,h2,n1,hj]
theorem init_spec (I:Array Word) {d:ℕ} {L Vs:ℕ→Prop} {env venv xw hp} {s:St}
    (h:Ctx d L Vs env venv xw hp s.M) (hd:d≤38) (a:Word) (n:ℕ) :
    let t:=semXIR I (.blk [.const (D d) a,.const (D d + 1) 0,.const NR (toWord n)]) s
    Ctx d L Vs env venv xw hp t.M∧rdE2 t.M (D d)=⟨wK a,wK 0⟩∧rd t.M NR=toWord n:=by
  intro t
  have hs:=h.inv.1
  refine ⟨h.run I (by omega) (by simp [WF,Prim.dst,D,NR]; omega) (by simp [LoK,Prim.dst,D,NR,regs]; omega)
    (fun i hW => by
      obtain ⟨p,hp',rfl⟩:=hW
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp'
      rcases hp' with rfl | rfl | rfl <;> simp only [Prim.dst,InW,D,V,C,NR] <;> first | omega | simp),?_,?_⟩
  · have h1:D d < s.M.size:=by simp only [D,regs] at *; omega
    have h2:D d + 1 < s.M.size:=by simp only [D,regs] at *; omega
    have h3:NR < s.M.size:=by simp only [NR,regs] at *; omega
    have n1:D d + 1≠D d:=by omega
    have n2:NR≠D d:=by simp only [NR,D]; omega
    have n3:NR≠D d + 1:=by simp only [NR,D]; omega
    show rdE2 (runPrims _ s.M) (D d)=_
    rw [rdE2_mk]
    simp [runPrims,Prim.run,rd_set,h1,h2,h3,n1,n2,n3]
  · have h3:NR < s.M.size:=by simp only [NR,regs] at *; omega
    show rd (runPrims _ s.M) NR=_
    simp [runPrims,Prim.run,rd_set,h3]
theorem comp_spec (I:Array Word) : ∀ (e:EE) (d:ℕ) (L Vs:ℕ→Prop) (env:ℕ→E2) (venv:ℕ→Word)
    (xw:Word) (hp:ℕ→Word) (s:St),Ctx d L Vs env venv xw hp s.M→Rf e d L Vs →
      eok e d env venv xw hp→d + e.dep≤38→e.wd≤20 →
      rdE2 (semXIR I (comp e d) s).M (D d)=eden e d env venv xw hp
  | .cst a b,d,L,Vs,env,venv,xw,hp,s,h,_,_,hd,_ => by
    have hs:=h.inv.1
    show rdE2 (runPrims [.const (D d) a,.const (D d + 1) b] s.M) (D d)=_
    rw [rdE2_mk]
    simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by simp only [D]; lia),rd_set_self (by simp only [size_set,D,regs,EE.dep] at *; lia),
      rd_set_self (by simp only [size_set,D,regs,EE.dep] at *; lia)]
    rfl
  | .cell A,d,L,Vs,env,venv,xw,hp,s,h,hR,ho,hd,hw => by
    simp only [EE.dep,EE.wd,Rf,eok] at hd hw hR ho
    obtain ⟨hoA,hge,hlt⟩:=ho
    have hs:=h.inv.1
    have hc1:=h.run I (by lia) (wc_wf A 0) (wc_lok A 0 (by lia)) (fun i hW => wc_InW (d:=d) hw hW)
    have hT:=wc_spec I A 0 s h.inv (by lia) hR hoA (h.wcV (by lia)) h.col h.heap
    have hs1:=hc1.inv.1
    have h2:rd (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M (D d) =
        hp (wden venv xw hp A).toNat:=by
      rw [rd_load_self I (by simp only [D,regs] at *; lia),hT,hc1.heap _ hge]
    have hT2:rd (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M (T 0)=wden venv xw hp A:=by
      rw [rd_load_ne I (by simp only [D,T]; lia),hT]
    have h1':rd (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M cOne=1:=by
      rw [rd_load_ne I (by simp only [D,cOne]; lia)]; exact cOne_val hc1.inv
    have hsz2:regs≤(semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)).M.size:=by
      rw [size_load]; exact hs1
    have hT3:(rd (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M (T 0)).toNat =
        (wden venv xw hp A).toNat + 1:=by
      rw [rd_op_self I (by simp only [T,regs] at *; lia),hT2,h1']
      exact toNat_add_one hlt
    have h3:rd (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M (D d)=hp (wden venv xw hp A).toNat:=by
      rw [rd_op_ne I (by simp only [D,T]; lia),h2]
    have hh3:rd (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M ((wden venv xw hp A).toNat + 1) =
        hp ((wden venv xw hp A).toNat + 1):=by
      rw [rd_op_ne I (by simp only [T,regs] at *; lia),rd_load_ne I (by simp only [D,regs] at *; lia)]
      exact hc1.heap _ (by lia)
    have hsz3:regs≤(semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s))).M.size:=by
      show regs≤(runPrims _ _).size
      rw [size_runPrims]; exact hsz2
    show rdE2 (semXIR I (.load (D d + 1) (T 0)) (semXIR I (.blk [.op .add (T 0) (T 0) cOne])
        (semXIR I (.load (D d) (T 0)) (semXIR I (wc A 0) s)))).M (D d)=_
    rw [rdE2_mk,rd_load_ne I (by lia),rd_load_self I (by simp only [D,regs] at *; lia),h3,hT3,hh3]
    rfl
  | .pt A,d,L,Vs,env,venv,xw,hp,s,h,hR,ho,hd,hw => by
    simp only [EE.dep,EE.wd,Rf,eok] at hd hw hR ho
    have hc1:=h.run I (by lia) (wc_wf A 0) (wc_lok A 0 (by lia)) (fun i hW => wc_InW (d:=d) hw hW)
    have hT:=wc_spec I A 0 s h.inv (by lia) hR ho (h.wcV (by lia)) h.col h.heap
    have hcp:=copyPoint_eq (D d) (T 0) (by simp only [D]; lia) (by simp only [D,regs]; lia) I _ hc1.inv
    have hI2:=inv_sem I (copyPoint_wf (D d) (T 0) (by simp only [D]; lia)) hc1.inv
    have hs2:=hI2.1
    simp only [comp,sem_seq,sem_blk]
    rw [rdE2_mk]; simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by lia),rd_set_self (by simp only [D,regs] at *; lia),hcp,hT]
    rfl
  | .lv j,d,L,Vs,env,venv,xw,hp,s,h,hR,_,hd,_ => by
    simp only [Rf] at hR
    have hj:=(h.lets j hR).1
    simp only [comp,sem_seq,sem_blk]
    rw [movD_spec h.inv (by simp only [D,regs]; lia) (by simp only [D]; lia)]
    exact (h.lets j hR).2
  | .add a b,d,L,Vs,env,venv,xw,hp,s,h,hR,ho,hd,hw => by
    simp only [EE.dep,EE.wd,Rf,eok] at hd hw hR ho
    have ha:=comp_spec I a d L Vs env venv xw hp s h hR.1 ho.1 (by lia) (by lia)
    have hc1:=h.runC I (e:=a) (by lia) (by lia)
    have hb:=comp_spec I b (d + 1) L Vs env venv xw hp _ hc1.mono hR.2 ho.2 (by lia) (by lia)
    have hk:=comp_keepD I (b:=b) (d:=d) (by lia) (by lia) _ hc1.inv
    have hI2:=inv_sem I (comp_wf b (d + 1) (by lia) (by lia)) hc1.inv
    simp only [comp,sem_seq,sem_blk]
    rw [addE2C_spec hI2 (opnd_D (by lia)) (opnd_D (by lia)) (opnd_D (by lia)) (by simp only [D]; lia)
      (by simp only [D]; lia),hk,ha,hb]
    rfl
  | .mul a b,d,L,Vs,env,venv,xw,hp,s,h,hR,ho,hd,hw => by
    simp only [EE.dep,EE.wd,Rf,eok] at hd hw hR ho
    have ha:=comp_spec I a d L Vs env venv xw hp s h hR.1 ho.1 (by lia) (by lia)
    have hc1:=h.runC I (e:=a) (by lia) (by lia)
    have hb:=comp_spec I b (d + 1) L Vs env venv xw hp _ hc1.mono hR.2 ho.2 (by lia) (by lia)
    have hk:=comp_keepD I (b:=b) (d:=d) (by lia) (by lia) _ hc1.inv
    have hI2:=inv_sem I (comp_wf b (d + 1) (by lia) (by lia)) hc1.inv
    simp only [comp,sem_seq,sem_blk]
    rw [mulE2C_spec hI2 (opnd_D (by lia)) (opnd_D (by lia)) (opnd_D (by lia)),hk,ha,hb]
    rfl
  | .inv a,d,L,Vs,env,venv,xw,hp,s,h,hR,ho,hd,hw => by
    simp only [EE.dep,EE.wd,Rf,eok] at hd hw hR ho
    have ha:=comp_spec I a d L Vs env venv xw hp s h hR ho (by lia) (by lia)
    have hc1:=h.runC I (e:=a) (by lia) (by lia)
    simp only [comp,sem_seq,sem_blk]
    rw [invE2C_spec hc1.inv (opnd_D (by lia)) (opnd_D (by lia)),ha]
    rfl
  | .sum n e,d,L,Vs,env,venv,xw,hp,s,h,hR,ho,hd,hw => by
    simp only [EE.dep,EE.wd,Rf,eok] at hd hw hR ho
    obtain ⟨hn,ho⟩:=ho
    obtain ⟨hc1,h0,hN⟩:=init_spec I h (by lia) 0 n
    have hl:=loop_fold I hn (by lia) hw (fun v => eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun v hv t ht => comp_spec I e (d + 1) L _ env _ xw hp t ht hR (ho v hv) (by lia) hw)
      (addE2C (D d) (D d) (D (d + 1))) (addE2C_dst _ _ _) (· + ·)
      (fun M hM => addE2C_spec hM (opnd_D (by lia)) (opnd_D (by lia)) (opnd_D (by lia))
        (by simp only [D]; lia) (by simp only [D]; lia))
      (fun m => ∑ v∈Ico m n,eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun m hm => by rw [Finset.sum_eq_sum_Ico_succ_bot hm,add_comm])
      _ hc1 (by rw [h0,Finset.Ico_self,sum_empty]; rfl) hN
    exact hl.1.trans (by simp only [eden,range_eq_Ico])
  | .prod n e,d,L,Vs,env,venv,xw,hp,s,h,hR,ho,hd,hw => by
    simp only [EE.dep,EE.wd,Rf,eok] at hd hw hR ho
    obtain ⟨hn,ho⟩:=ho
    obtain ⟨hc1,h0,hN⟩:=init_spec I h (by lia) 1 n
    have hl:=loop_fold I hn (by lia) hw (fun v => eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun v hv t ht => comp_spec I e (d + 1) L _ env _ xw hp t ht hR (ho v hv) (by lia) hw)
      (mulE2C (D d) (D d) (D (d + 1))) (mulE2C_dst _ _ _) (· * ·)
      (fun M hM => mulE2C_spec hM (opnd_D (by lia)) (opnd_D (by lia)) (opnd_D (by lia)))
      (fun m => ∏ v∈Ico m n,eden e (d + 1) env (Function.update venv d (toWord v)) xw hp)
      (fun m hm => by rw [Finset.prod_eq_prod_Ico_succ_bot hm,mul_comm])
      _ hc1 (by rw [h0,Finset.Ico_self,prod_empty]; rfl) hN
    exact hl.1.trans (by simp only [eden,range_eq_Ico])
  | .ite c a b,d,L,Vs,env,venv,xw,hp,s,h,hR,ho,hd,hw => by
    simp only [EE.dep,EE.wd,Rf,eok] at hd hw hR ho
    have hc1:=h.run I (by lia) (wc_wf c 0) (wc_lok c 0 (by lia))
      (fun i hW => wc_InW (d:=d) (by lia) hW)
    have hT:=wc_spec I c 0 s h.inv (by lia) hR.1 ho.1 (h.wcV (by lia)) h.col h.heap
    rw [show comp (.ite c a b) d = .seq (wc c 0) (.ite (T 0) (comp a d) (comp b d)) from rfl,sem_seq,
      show ∀ t,semXIR I (.ite (T 0) (comp a d) (comp b d)) t =
        if rd t.M (T 0)=0 then semXIR I (comp b d) t else semXIR I (comp a d) t from fun _ => rfl,hT]
    simp only [eden]
    have ho2:=ho.2
    split_ifs with hz
    · rw [if_pos hz] at ho2
      exact comp_spec I b d L Vs env venv xw hp _ hc1 hR.2.2 ho2 (by lia) (by lia)
    · rw [if_neg hz] at ho2
      exact comp_spec I a d L Vs env venv xw hp _ hc1 hR.2.1 ho2 (by lia) (by lia)
  | .letE a b,d,L,Vs,env,venv,xw,hp,s,h,hR,ho,hd,hw => by
    simp only [EE.dep,EE.wd,Rf,eok] at hd hw hR ho
    have ha:=comp_spec I a d L Vs env venv xw hp s h hR.1 ho.1 (by lia) (by lia)
    have hc1:=h.runC I (e:=a) (by lia) (by lia)
    have hb:=comp_spec I b (d + 1) _ Vs _ venv xw hp _ (hc1.bindL ha) hR.2 ho.2 (by lia) (by lia)
    have hI2:=inv_sem I (comp_wf b (d + 1) (by lia) (by lia)) hc1.inv
    simp only [comp,sem_seq,sem_blk]
    rw [movD_spec hI2 (by simp only [D,regs]; lia) (by simp only [D]; lia),hb]
    rfl
  | .tau a,d,L,Vs,env,venv,xw,hp,s,h,hR,ho,hd,hw => by
    simp only [EE.dep,EE.wd,Rf,eok] at hd hw hR ho
    have ha:=comp_spec I a d L Vs env venv xw hp s h hR ho (by lia) (by lia)
    have hc1:=h.runC I (e:=a) (by lia) (by lia)
    have hs1:=hc1.inv.1
    have hI2:=inv_sem I (P := .blk [.op .or (T 0) (D d) (D d)]) (by simp [WF,Prim.dst,T]) hc1.inv
    have h2:rd (semXIR I (.blk [.op .or (T 0) (D d) (D d)]) (semXIR I (comp a d) s)).M (T 0) =
        rd (semXIR I (comp a d) s).M (D d):=by
      rw [rd_op_self I (by simp only [T,regs] at *; lia)]; simp only [eval_or,BitVec.or_self]
    have hg : ∀ g∈gates.reverse,g.Good∧g.bit < 64:=fun g hg => gates_bounded g (List.mem_reverse.mp hg)
    have h3:=basis_sem (T 0) (by simp only [T]; lia) (by simp only [T]; lia) gates.reverse hg I _ hI2
    rw [h2] at h3
    have hI3:=inv_sem I (basis_wf (T 0) (by simp only [T]; lia) gates.reverse) hI2
    have hs3:=hI3.1
    have hdec:decode (rd (semXIR I (comp a d) s).M (D d)).toNat < 2 ^ 64 :=
      change_bounded (fun g hg' => (hg g hg').1) (rd _ _).isLt
    have h4:(rd (semXIR I (.blk [.const (T 1) mask32,.op .and (T 0) (T 0) (T 1)])
        (semXIR I (basisCode (T 0) gates.reverse) (semXIR I (.blk [.op .or (T 0) (D d) (D d)])
          (semXIR I (comp a d) s)))).M (T 0)).toNat=decode (rd (semXIR I (comp a d) s).M (D d)).toNat % 2 ^ 32:=by
      have a0:T 0 < (semXIR I (basisCode (T 0) gates.reverse) (semXIR I (.blk [.op .or (T 0) (D d) (D d)])
          (semXIR I (comp a d) s))).M.size:=by simp only [T,regs] at *; lia
      have a1:T 1 < (semXIR I (basisCode (T 0) gates.reverse) (semXIR I (.blk [.op .or (T 0) (D d) (D d)])
          (semXIR I (comp a d) s))).M.size:=by simp only [T,regs] at *; lia
      rw [sem_blk]
      simp only [runPrims,List.foldl,Prim.run,rd_set,size_set,a0,a1,and_true,if_true,
        show T 1≠T 0 by simp only [T]; lia,if_false,show T 0≠T 1 by simp only [T]; lia]
      rw [h3]
      exact and_mask_toNat hdec
    have hI4:=inv_sem I (P := .blk [.const (T 1) mask32,.op .and (T 0) (T 0) (T 1)])
      (by simp [WF,Prim.dst,T]) hI3
    have h5:=copyPoint_eq (D d) (T 0) (by simp only [D]; lia) (by simp only [D,regs]; lia) I _ hI4
    have hI5:=inv_sem I (copyPoint_wf (D d) (T 0) (by simp only [D]; lia)) hI4
    have hs5:=hI5.1
    simp only [comp,sem_seq]
    rw [sem_blk,rdE2_mk]
    simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (by lia),rd_set_self (by simp only [D,regs] at *; lia),h5,h4]
    simp only [eden,← ha]
    rw [show (rdE2 (semXIR I (comp a d) s).M (D d)).re=rdK (semXIR I (comp a d) s).M (D d) from rfl,rdK_word]
end Lvm6.Whir.PQ.BLD.Scan.Dsl
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan
open Polynomial Finset LeanVM.Parameters Lvm6.PQFields Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
  Lvm6.Whir.PQ.BLD
theorem lagrange_eval {n:ℕ} (y:Fin n→E2) (hy:Function.Injective y) (f:E2[X])
    (hf:f.degree < n) (z:E2) :
    f.eval z = ∑ r,f.eval (y r) * ∏ s∈univ.erase r,(z - y s) / (y r - y s):=by
  have hinj:Set.InjOn y (univ:Finset (Fin n)):=fun a _ b _ h => hy h
  have h:=Lagrange.eq_interpolate hinj (f:=f) (by rw [card_univ,Fintype.card_fin]; exact hf)
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply,eval_finsetSum]
  refine sum_congr rfl fun r _ => ?_
  rw [eval_mul,eval_C,Lagrange.basis,eval_prod]
  congr 1
  refine prod_congr rfl fun s _ => ?_
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,div_eq_inv_mul]
noncomputable def uN (s:Fin 16):E2:=algebraMap K E2 (Lvm6.Subfield32.point s)
noncomputable def zN (r:Fin 16):E2:=omega + uN r
theorem uN_im (s:Fin 16):(uN s).im=0:=rfl
theorem uN_inj:Function.Injective uN:=fun a b h => by
  have ha:(a:ℕ) < 2 ^ 64:=lt_trans a.isLt (by norm_num)
  have hb:(b:ℕ) < 2 ^ 64:=lt_trans b.isLt (by norm_num)
  exact Fin.ext (Lvm6.Subfield32.point_injOn ha hb ((algebraMap K E2).injective h))
theorem zN_inj:Function.Injective zN:=fun a b h => uN_inj (add_left_cancel h)
noncomputable def W4E:E2[X]:=W4B.map (algebraMap B32 E2)
theorem W4E_monic:W4E.Monic:=W4B_monic.map _
theorem natDegree_W4E:W4E.natDegree=16:=by
  exact natDegree_W4map
theorem W4E_eval (z:E2):W4E.eval z = ∏ v∈range 16,(z + algebraMap K E2 (Lvm6.Subfield32.point v)):=by
  rw [W4E,W4B,vanB,Polynomial.map_prod,eval_prod]
  refine prod_congr rfl fun v hv => ?_
  have hv':v < 2 ^ 32:=lt_trans (mem_range.1 hv) (by norm_num)
  rw [Polynomial.map_add,map_X,map_C,eval_add,eval_X,eval_C]
  congr 1
  exact ptB_coe hv'
theorem W4E_eval_uN (s:Fin 16):W4E.eval (uN s)=0:=by
  rw [W4E_eval]
  refine prod_eq_zero (mem_range.2 s.isLt) ?_
  rw [uN,← map_add,CharTwo.add_self_eq_zero,map_zero]
theorem W4E_eval_zN_ne (r:Fin 16):W4E.eval (zN r)≠0:=by
  rw [W4E_eval,prod_ne_zero_iff]
  intro v _ h
  have:=congrArg QuadraticAlgebra.im h
  simp only [zN,uN,QuadraticAlgebra.im_add,omega_im,QuadraticAlgebra.im_zero] at this
  have e : ∀ k:K,(algebraMap K E2 k).im=0:=fun _ => rfl
  rw [e,e] at this
  simp at this
theorem Nz_eq (z:E2):Nz z=W4E - C z:=rfl
theorem degree_W4E:W4E.degree=16:=by
  rw [degree_eq_natDegree W4E_monic.ne_zero,natDegree_W4E]; rfl
theorem modNz_split (P:E2[X]) (hP:P.natDegree < 32) (z:E2) :
    P %ₘ Nz z=P %ₘ W4E + C z * (P /ₘ W4E):=by
  have hAB:=modByMonic_add_div P W4E
  refine ((div_modByMonic_unique (P /ₘ W4E) _ (Nz_monic z) ⟨?_,?_⟩).2)
  · rw [Nz_eq]; linear_combination hAB
  · rw [degree_eq_natDegree (Nz_monic z).ne_zero,natDegree_Nz]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have:=degree_modByMonic_lt P W4E_monic
      rwa [degree_W4E] at this
    · refine degree_le_natDegree.trans_lt ?_
      have h1:=natDegree_C_mul_le z (P /ₘ W4E)
      have h2:=natDegree_divByMonic P W4E_monic
      rw [natDegree_W4E] at h2
      exact_mod_cast (show (C z * (P /ₘ W4E)).natDegree < 16 by omega)
noncomputable def lag {n:ℕ} (y:Fin n→E2) (r:Fin n) (x:E2):E2 :=
  ∏ s∈univ.erase r,(x - y s) / (y r - y s)
noncomputable def aN (P:E2[X]) (y:E2):E2 := ∑ s,P.eval (uN s) * lag uN s y
noncomputable def wN (P:E2[X]) (z:E2) (r:Fin 16):E2 :=
  aN P (zN r) + z * ((P.eval (zN r) - aN P (zN r)) / W4E.eval (zN r))
theorem degree_lt16 {f:E2[X]} (h:f.natDegree < 16):f.degree < ((16:ℕ):WithBot ℕ) :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)
theorem eval_modW4 (P:E2[X]) (y:E2):(P %ₘ W4E).eval y=aN P y:=by
  have hd:=degree_modByMonic_lt P W4E_monic
  rw [degree_W4E] at hd
  rw [lagrange_eval uN uN_inj _ hd y,aN]
  refine sum_congr rfl fun s _ => ?_
  have hAB:=congrArg (eval (uN s)) (modByMonic_add_div P W4E)
  rw [eval_add,eval_mul,W4E_eval_uN,zero_mul,add_zero] at hAB
  rw [hAB]; rfl
theorem wpol_eval (P:E2[X]) (hP:P.natDegree < 32) (z x:E2) :
    (P %ₘ Nz z).eval x = ∑ r,wN P z r * lag zN r x:=by
  have hd:(P %ₘ Nz z).degree < ((16:Fin 16→E2) |> fun _ => ((16:ℕ):WithBot ℕ)):=by
    have:=degree_modByMonic_lt P (Nz_monic z)
    rwa [degree_eq_natDegree (Nz_monic z).ne_zero,natDegree_Nz] at this
  rw [lagrange_eval zN zN_inj _ hd x]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  rw [modNz_split P hP,eval_add,eval_mul,eval_C,eval_modW4,wN]
  congr 2
  have hAB:=congrArg (eval (zN r)) (modByMonic_add_div P W4E)
  rw [eval_add,eval_mul,eval_modW4] at hAB
  rw [eq_div_iff (W4E_eval_zN_ne r),← hAB]
  ring
noncomputable def uK (v:ℕ):E2:=algebraMap K E2 (Lvm6.Subfield32.point v)
noncomputable def ph (i:ℕ) (y:E2):E2 := ∏ v∈range (2 ^ i),(y + uK v)
noncomputable def whE (i:ℕ) (y:E2):E2:=ph i y / ph i (uK (2 ^ i))
noncomputable def novE (n u:ℕ) (y:E2):E2 := ∏ i∈range n,if u.testBit i then whE i y else 1
theorem vanB_eval {i:ℕ} (hi:i≤31) (y:E2):((vanB i).map (algebraMap B32 E2)).eval y=ph i y:=by
  rw [vanB,Polynomial.map_prod,eval_prod,ph]
  refine prod_congr rfl fun v hv => ?_
  have hv':v < 2 ^ 32:=lt_trans (mem_range.1 hv) (Nat.pow_lt_pow_right (by norm_num) (by lia))
  rw [Polynomial.map_add,map_X,map_C,eval_add,eval_X,eval_C]
  exact congrArg _ (ptB_coe hv')
theorem cB_ph {i:ℕ} (hi:i≤31):((cB i:B32):E2)=ph i (uK (2 ^ i)):=by
  have h2:2 ^ i < 2 ^ 32:=Nat.pow_lt_pow_right (by norm_num) (by lia)
  rw [← vanB_eval hi,cB,eval_map,uK,← ptB_coe h2]
  exact (Polynomial.eval₂_at_apply (p:=vanB i) (algebraMap B32 E2) (ptB (2 ^ i))).symm
theorem whB_eval {i:ℕ} (hi:i≤31) (y:E2):((WhB i).map (algebraMap B32 E2)).eval y=whE i y:=by
  rw [WhB,Polynomial.map_mul,map_C,eval_mul,eval_C,vanB_eval hi,whE,div_eq_inv_mul,← cB_ph hi]
  rfl
theorem novelB_eval (u:ℕ) (y:E2):((novelB u).map (algebraMap B32 E2)).eval y=novE 4 u y:=by
  rw [novelB,Polynomial.map_prod,eval_prod,novE]
  refine prod_congr rfl fun i hi => ?_
  have hi':i≤31:=by have:=mem_range.1 hi; lia
  split_ifs
  · exact whB_eval hi' y
  · simp
theorem novel8_eval (c:ℕ) (y:E2):((novel8 c).map (algebraMap B32 E2)).eval y=novE 8 c y:=by
  rw [novel8,Polynomial.map_prod,eval_prod,novE]
  refine prod_congr rfl fun i hi => ?_
  have hi':i≤31:=by have:=mem_range.1 hi; lia
  split_ifs
  · exact whB_eval hi' y
  · simp
theorem resp_eval (rv:List E2) (y:E2) :
    (RespD rv).eval y = ∑ c∈range 255,uK (codeAt rv c) * novE 8 c y:=by
  rw [RespD,respB,Polynomial.map_sum,eval_finsetSum]
  refine sum_congr rfl fun c _ => ?_
  rw [Polynomial.map_mul,map_C,eval_mul,eval_C,novel8_eval]
  congr 1
  refine ptB_coe ?_
  unfold codeAt; split_ifs <;> exact Nat.mod_lt _ (by norm_num)
theorem gam0_eval (γ:Fin (95 + 1)→E2) (y:E2) :
    (gam0 γ).eval y = ∑ u:Fin 16,γ ⟨80 + u,by omega⟩ * novE 4 u y:=by
  rw [gam0,eval_finsetSum]
  refine sum_congr rfl fun u _ => ?_
  rw [eval_mul,eval_C,novelB_eval]
theorem vpol_eval (bo:OutD) (y:E2) :
    (VpolE bo).eval y = ∑ u:Fin 16,bo.V.getD u 0 * novE 4 u y:=by
  rw [VpolE,eval_finsetSum]
  refine sum_congr rfl fun u _ => ?_
  rw [eval_mul,eval_C,novelB_eval]
theorem nhat_eval (bo:OutD) (x:E2):NhatE bo x=whE 4 x + bo.ζ:=by
  rw [NhatE,whB_eval (by norm_num)]
theorem natDegree_P (γ:Fin (95 + 1)→E2) (bo:OutD):(gam0 γ * VpolE bo).natDegree < 32:=by
  have h1:(gam0 γ).natDegree≤15:=natDegree_sum_le_of_forall_le _ _ fun u _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_novelB_map u.isLt).le.trans (by lia))
  have h2:(VpolE bo).natDegree≤15:=natDegree_sum_le_of_forall_le _ _ fun u _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_novelB_map u.isLt).le.trans (by lia))
  have:=natDegree_mul_le (p:=gam0 γ) (q:=VpolE bo)
  lia
noncomputable def pE (γ:Fin (95 + 1)→E2) (bo:OutD) (y:E2):E2 :=
  (∑ u:Fin 16,γ ⟨80 + u,by lia⟩ * novE 4 u y) * ∑ u:Fin 16,bo.V.getD u 0 * novE 4 u y
noncomputable def wNE (γ:Fin (95 + 1)→E2) (bo:OutD) (r:Fin 16):E2 :=
  let a := ∑ s,pE γ bo (uN s) * lag uN s (zN r)
  a + zeta' bo * ((pE γ bo (zN r) - a) / ph 4 (zN r))
theorem eval_gamV (γ:Fin (95 + 1)→E2) (bo:OutD) (y:E2):(gam0 γ * VpolE bo).eval y=pE γ bo y:=by
  rw [eval_mul,gam0_eval,vpol_eval]; rfl
theorem wN_eq (γ:Fin (95 + 1)→E2) (bo:OutD) (r:Fin 16) :
    wN (gam0 γ * VpolE bo) (zeta' bo) r=wNE γ bo r:=by
  have hw:W4E.eval (zN r)=ph 4 (zN r):=by rw [W4E,W4B]; exact vanB_eval (by norm_num) _
  rw [wN,wNE,hw]
  simp only [aN,eval_gamV]
theorem wpolE_eval (bo:OutD) (γ:Fin (95 + 1)→E2) (x:E2) :
    (WpolE bo γ).eval x = ∑ r,wNE γ bo r * lag zN r x:=by
  rw [WpolE,wpol_eval _ (natDegree_P γ bo)]
  refine sum_congr rfl fun r _ => ?_
  rw [wN_eq]
theorem ge_closed (G:(Fin (0 + 4)→Bool)→E2) (s:Fin (159 + 1)→E2) (v:List E2) (bo:OutD)
    (γ:Fin (95 + 1)→E2) (x:E2) :
    GE G s v bo γ x =
      (∑ t:Fin 80,γ ⟨t,by lia⟩ * (SE G (alC s t) + v.getD t 0) / (x + xiC s t)) +
        ((∑ u:Fin 16,γ ⟨80 + u,by lia⟩ * novE 4 u x) * LrE bo G + ∑ r,wNE γ bo r * lag zN r x) /
          (whE 4 x + bo.ζ):=by
  rw [GE,wpolE_eval,nhat_eval,gam0_eval]
end Lvm6.Whir.PQ.BLD.Scan
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace Lvm6.Whir.PQ.BLD.Scan
open RecursionFast Lvm.X Lvm6.Whir.PQ.Rep Lvm6.Whir.PQ.BLD
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters (E2)
                                  def rC:ℕ:=64
                                def rN:ℕ:=65
                       def rX:ℕ:=66
                                           def rK:ℕ:=67
                                     def rP:ℕ:=68
               def rF:ℕ:=69
               def rG:ℕ:=70
                           def r512:ℕ:=71
                                   def rR:ℕ:=72
                                             def rQ:ℕ:=73
                              @[irreducible] def nCol:ℕ:=2 ^ 22
theorem nCol_eq:nCol=2 ^ 22:=by unfold nCol; rfl
def recIR:XIR :=
  .seq (.blk [.op .eq rF rR rQ,.op .ltu rG rK r512,.op .and rF rF rG])
    (.seq (.ite rF (.seq (.store rP rX) (.seq (.blk [.op .add rK rK cOne]) (.blk [.op .add rP rP cOne])))
      (.blk []))
      (.blk [.op .add rX rX cOne]))
def initPs:List Prim :=
  [.const rX 0,.const rK 0,.const rP (toWord xsB),.const r512 696,.const rN (toWord nCol)]
def mkScan (pre col:XIR):XIR :=
  .seq pre (.seq (.blk initPs) (.loopK rC rN (toWord nCol) (.seq col recIR)))
def PreW (i:ℕ):Prop:=4≤ i
def ColW (i:ℕ):Prop:=4≤ i∧(i < 64∨72≤ i)
structure PartOK (P:XIR) (R:ℕ→Prop):Prop where
  wf:WF P
  wr : ∀ i,i < regs→Writes P i→R i
  heap : ∀ (I:Array Word) (s:St),Inv s.M→2 ^ 34≤s.M.size →
    (semXIR I P s).o=s.o ∧ ∀ i,regs≤ i → ¬ (scS≤ i∧i < scM)→ rd (semXIR I P s).M i=rd s.M i
def AgN (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (o:TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22))
    (l2:List Ev) (x:ℕ):Prop :=
  ∃ h:x < 2 ^ 22,(⟨x,h⟩:Fin (2 ^ 22))∈agreeOf cs o l2
abbrev PreT:Type :=
  List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)→TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22)→List Ev →
    Mem→Prop
def PreSpec (pre:XIR) (Pre:PreT):Prop :=
  ∀ (I:Array Word) (s:St) cs o l2,Inv s.M→2 ^ 34≤s.M.size →
    BldIn (Lvm6.Whir.PQ.CNPD2.V2 bFmt) s.M cs o l2→LogRS l2→Lvm6.Whir.PQ.CNPD.admD (decBo (l2Val l2)) →
      Pre cs o l2 (semXIR I pre s).M
def ColSpec (col:XIR) (Pre:PreT):Prop :=
  ∀ (I:Array Word) (s:St) cs o l2 (x:ℕ),Inv s.M→2 ^ 34≤s.M.size→Pre cs o l2 s.M →
    rd s.M rX=toWord x→x < 2 ^ 22 →
      Pre cs o l2 (semXIR I col s).M ∧
        (rd (semXIR I col s).M rR=rd (semXIR I col s).M rQ↔AgN cs o l2 x)
def RecW (i:ℕ):Prop:=i=cTmp∨(64≤ i∧i < 72)∨(xsB≤ i∧i < xsB + 696)
def PreStable (Pre:PreT):Prop :=
  ∀ cs o l2 (M M':Mem),M'.size=M.size→(∀ i,¬ RecW i→ rd M' i=rd M i)→Pre cs o l2 M →
    Pre cs o l2 M'
theorem scB_eq:scB=8300000000:=rfl
theorem xsB_eq:xsB=8300000000:=rfl
theorem scS_eq:scS=8300001024:=rfl
theorem scM_eq:scM=8400000000:=rfl
theorem tw_inj {a b:ℕ} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:toWord a=toWord b):a=b:=by
  rw [← toNat_toWord ha,← toNat_toWord hb,h]
@[irreducible] noncomputable def agL (A:ℕ→Prop) (j:ℕ):List ℕ :=
  by classical exact (List.range j).filter fun x ↦ decide (A x)
theorem agL_succ (A:ℕ→Prop) (j:ℕ) :
    agL A (j + 1)=agL A j ++ (by classical exact if A j then [j] else []):=by
  classical
  simp only [agL,List.range_succ,List.filter_append,List.filter_cons,List.filter_nil]
  by_cases h:A j <;> simp [h]
theorem agL_mem {A:ℕ→Prop} {j x:ℕ} (h:x∈agL A j):x < j∧A x:=by
  classical
  simp only [agL,List.mem_filter,List.mem_range,decide_eq_true_eq] at h
  exact h
theorem agL_pairwise (A:ℕ→Prop) (j:ℕ):(agL A j).Pairwise (· < ·):=by
  classical
  unfold agL
  exact (List.pairwise_lt_range).filter _
noncomputable def kOf (A:ℕ→Prop) (j:ℕ):ℕ:=min 696 (agL A j).length
theorem kOf_le (A:ℕ→Prop) (j:ℕ):kOf A j≤(agL A j).length:=min_le_right _ _
theorem kOf_le512 (A:ℕ→Prop) (j:ℕ):kOf A j≤696:=min_le_left _ _
def RecOK (A:ℕ→Prop) (j:ℕ) (M:Mem):Prop :=
  ∀ i (h:i < kOf A j),(rd M (xsB + i)).toNat=(agL A j)[i]'(lt_of_lt_of_le h (kOf_le A j))
section Rec
attribute [local irreducible] entryK storeM
variable (I:Array Word) (s:St)
theorem regs_le_size {M:Mem} (hM:Inv M):regs≤M.size:=hM.1
theorem flag_sem (hM:Inv s.M) {k:ℕ} (hK:rd s.M rK=toWord k) (h512:rd s.M r512=696)
    (hk:k≤696) :
    let M₁:=runPrims [.op .eq rF rR rQ,.op .ltu rG rK r512,.op .and rF rF rG] s.M
    (rd M₁ rF=0 ↔ ¬ (rd s.M rR=rd s.M rQ∧k < 696)) ∧
      ∀ i,i≠rF→i≠rG→ rd M₁ i=rd s.M i:=by
  have hs:=hM.1
  simp only [regs] at hs
  intro M₁
  have hlt:(toWord k < BitVec.ofNat 64 696)↔k < 696:=by
    rw [BitVec.lt_def,toNat_toWord (by lia)]; rfl
  refine ⟨?_,fun i h1 h2 => ?_⟩
  · have h69:rF < s.M.size:=by simp only [rF]; lia
    have h70:rG < s.M.size:=by simp only [rG]; lia
    simp only [M₁,runPrims,List.foldl,Prim.run,rd_set,size_set,h69,h70,and_true,
      show rG≠rF by decide,show rF≠rK by decide,show rF≠r512 by decide,
      show rG≠rK by decide,show rG≠r512 by decide,show rF≠rR by decide,
      show rF≠rQ by decide,ite_true,ite_false,hK,h512,XOp.eval]
    by_cases e:rd s.M rR=rd s.M rQ <;> by_cases e2:k < 696 <;> simp [e,e2,hlt]
  · simp only [M₁,runPrims,List.foldl,Prim.run]
    rw [rd_set_ne (Ne.symm h1),rd_set_ne (Ne.symm h2),rd_set_ne (Ne.symm h1)]
theorem wf_recIR:WF recIR:=by
  simp +decide [recIR,WF,Prim.dst,rF,rG,rK,rP,rX,cTmp]
theorem hasOutF_recIR:Lvm6.FD.hasOutF recIR=false:=rfl
theorem op1 {M:Mem} (hM:Inv M) {o:XOp} {d a b:ℕ} (hd:d < regs) (i:ℕ) :
    rd (runPrims [.op o d a b] M) i=if i=d then o.eval (rd M a) (rd M b) else rd M i:=by
  have hs:=hM.1
  simp only [runPrims,List.foldl,Prim.run,rd_set,show d < M.size by lia,and_true]
  by_cases h:i=d
  · subst h; simp
  · simp [Ne.symm h,h]
theorem sem_blk1 (ps:List Prim) (t:St):semXIR I (.blk ps) t=⟨runPrims ps t.M,t.o⟩:=rfl
theorem add1 (x:ℕ):XOp.add.eval (toWord x) (toWord 1)=toWord (x + 1):=add_toWord x 1
theorem recIR_sem (hM:Inv s.M) (hsz:2 ^ 34≤s.M.size) {j k:ℕ} (hX:rd s.M rX=toWord j)
    (hK:rd s.M rK=toWord k) (hP:rd s.M rP=toWord (xsB + k)) (h512:rd s.M r512=696)
    (hk:k≤696) (hj:j < 2 ^ 22) :
    let s':=semXIR I recIR s
    let b:=rd s.M rR=rd s.M rQ∧k < 696
    Inv s'.M∧s'.o=s.o∧s'.M.size=s.M.size∧rd s'.M rX=toWord (j + 1) ∧
      rd s'.M rK=toWord (if b then k + 1 else k) ∧
      rd s'.M rP=toWord (xsB + if b then k + 1 else k)∧rd s'.M r512=696 ∧
      (∀ i,¬ RecW i→ rd s'.M i=rd s.M i) ∧
      (∀ i,xsB≤ i→i < xsB + k→ rd s'.M i=rd s.M i) ∧
      (b→ rd s'.M (xsB + k)=toWord j):=by
  intro s' b
  have hs:=hM.1
  simp only [regs] at hs
  obtain ⟨hF,hfr⟩:=flag_sem s hM hK h512 hk
  set M₁:=runPrims [.op .eq rF rR rQ,.op .ltu rG rK r512,.op .and rF rF rG] s.M with hM₁
  have hI₁:Inv M₁:=inv_runPrims (by simp +decide [Prim.dst,rF,rG]) hM
  have hsz₁:M₁.size=s.M.size:=size_runPrims ..
  have hxs:xsB + k < 2 ^ 64:=by simp only [xsB_eq]; lia
  have hxsz:xsB + k < M₁.size:=by rw [hsz₁]; simp only [xsB_eq]; lia
  have hreg:regs≤xsB + k:=by simp only [xsB_eq,regs]; lia
  have hP₁:rd M₁ rP=toWord (xsB + k):=by rw [hfr rP (by decide) (by decide),hP]
  have hX₁:rd M₁ rX=toWord j:=by rw [hfr rX (by decide) (by decide),hX]
  have hK₁:rd M₁ rK=toWord k:=by rw [hfr rK (by decide) (by decide),hK]
  have h512₁:rd M₁ r512=696:=by rw [hfr r512 (by decide) (by decide),h512]
  have hfrR : ∀ i,¬ RecW i→ rd M₁ i=rd s.M i:=fun i hi =>
    hfr i (fun h => hi (Or.inr (Or.inl (by subst h; decide))))
      (fun h => hi (Or.inr (Or.inl (by subst h; decide))))
  have hfrX : ∀ i,xsB≤ i→ rd M₁ i=rd s.M i:=fun i hi =>
    hfr i (by simp only [xsB_eq,rF] at *; lia) (by simp only [xsB_eq,rG] at *; lia)
  have e0:s'=semXIR I (.blk [.op .add rX rX cOne])
      (if rd M₁ rF=0 then ⟨M₁,s.o⟩ else
        semXIR I (.seq (.blk [.op .add rK rK cOne]) (.blk [.op .add rP rP cOne]))
          (semXIR I (.store rP rX) ⟨M₁,s.o⟩)):=by
    show semXIR I _ (semXIR I _ (semXIR I (.blk _) s))=_
    rw [sem_blk1 I _ s,← hM₁]
    simp only [semXIR]
    split <;> rfl
  refine ⟨inv_sem I wf_recIR hM,Lvm6.FD.sem_oF I recIR s hasOutF_recIR,size_sem I recIR s,?_⟩
  obtain ⟨N,hN,hNI,hNsz,hNX,hNK,hNP,hN512,hNf,hNx,hNb⟩ : ∃ N:St,
      s'=semXIR I (.blk [.op .add rX rX cOne]) N∧Inv N.M∧N.M.size=s.M.size ∧
      rd N.M rX=toWord j∧rd N.M rK=toWord (if b then k + 1 else k) ∧
      rd N.M rP=toWord (xsB + if b then k + 1 else k)∧rd N.M r512=696 ∧
      (∀ i,¬ RecW i→ rd N.M i=rd s.M i) ∧
      (∀ i,xsB≤ i→i < xsB + k→ rd N.M i=rd s.M i) ∧
      (b→ rd N.M (xsB + k)=toWord j):=by
    by_cases hb:b
    · have hF0:rd M₁ rF≠0:=fun h => (hF.1 h) hb
      rw [if_neg hF0] at e0
      obtain ⟨st1,st2,st3⟩:=store_sem I ⟨M₁,s.o⟩ hI₁ (p:=rP) (v:=rX) (by decide) (by decide) hP₁ hreg hxs hxsz
      set N₂:=semXIR I (.store rP rX) ⟨M₁,s.o⟩ with hN₂
      have hsz₂:N₂.M.size=s.M.size:=by rw [hN₂,size_sem]; exact hsz₁
      have h2 : ∀ i,i≠xsB + k→i≠cTmp→ rd N₂.M i=rd M₁ i:=st2
      have hK₂:rd N₂.M rK=toWord k:=by
        rw [h2 rK (by simp only [xsB_eq,rK]; lia) (by decide),hK₁]
      have hP₂:rd N₂.M rP=toWord (xsB + k):=by
        rw [h2 rP (by simp only [xsB_eq,rP]; lia) (by decide),hP₁]
      have h1₂:rd N₂.M cOne=toWord 1:=st3.2 0 (by decide)
      set N₃:=semXIR I (.blk [.op .add rK rK cOne]) N₂ with hN₃
      have hI₃:Inv N₃.M:=inv_runPrims (by simp +decide [Prim.dst,rK]) st3
      have h3 : ∀ i,rd N₃.M i=if i=rK then toWord (k + 1) else rd N₂.M i:=fun i => by
        rw [hN₃,sem_blk1,op1 st3 (by decide),hK₂,h1₂,add1]
      have hP₃:rd N₃.M rP=toWord (xsB + k):=by rw [h3,if_neg (by decide),hP₂]
      have h1₃:rd N₃.M cOne=toWord 1:=hI₃.2 0 (by decide)
      refine ⟨semXIR I (.blk [.op .add rP rP cOne]) N₃,e0,inv_runPrims (by simp +decide [Prim.dst,rP]) hI₃,
        by rw [sem_blk1,size_runPrims,hN₃,sem_blk1,size_runPrims]; exact hsz₂,?_⟩
      have h4 : ∀ i,rd (semXIR I (.blk [.op .add rP rP cOne]) N₃).M i =
          if i=rP then toWord (xsB + k + 1) else rd N₃.M i:=fun i => by
        rw [sem_blk1,op1 hI₃ (by decide),hP₃,h1₃,add1]
      have hX₂:rd N₂.M rX=toWord j:=by
        rw [h2 rX (by simp only [xsB_eq,rX]; lia) (by decide),hX₁]
      have h512₂:rd N₂.M r512=696:=by
        rw [h2 r512 (by simp only [xsB_eq,r512]; lia) (by decide),h512₁]
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · rw [h4,h3,if_neg (by decide),if_neg (by decide),hX₂]
      · rw [h4,h3,if_neg (by decide),if_pos rfl,if_pos hb]
      · rw [h4,if_pos rfl,if_pos hb,Nat.add_assoc]
      · rw [h4,h3,if_neg (by decide),if_neg (by decide),h512₂]
      · intro i hi
        have a1:i≠rP:=fun h => hi (Or.inr (Or.inl (by subst h; decide)))
        have a2:i≠rK:=fun h => hi (Or.inr (Or.inl (by subst h; decide)))
        rw [h4,h3,if_neg a1,if_neg a2,h2 i (fun h => hi (Or.inr (Or.inr (by subst h; lia))))
          (fun h => hi (Or.inl h)),hfrR i hi]
      · intro i hi1 hi2
        rw [h4,h3,if_neg (by simp only [xsB_eq,rP] at *; lia),if_neg (by simp only [xsB_eq,rK] at *; lia),
          h2 i (by lia) (by simp only [xsB_eq,cTmp] at *; lia),hfrX i hi1]
      · intro _
        rw [h4,h3,if_neg (by simp only [xsB_eq,rP]; lia),if_neg (by simp only [xsB_eq,rK]; lia),st1]
        exact hX₁
    · have hF0:rd M₁ rF=0:=by
        by_contra h; exact hb (by by_contra h'; exact h (hF.2 h'))
      rw [if_pos hF0] at e0
      refine ⟨⟨M₁,s.o⟩,e0,hI₁,hsz₁,hX₁,by rw [if_neg hb]; exact hK₁,by rw [if_neg hb]; exact hP₁,
        h512₁,hfrR,fun i hi _ => hfrX i hi,fun h => absurd h hb⟩
  have h5 : ∀ i,rd s'.M i=if i=rX then toWord (j + 1) else rd N.M i:=fun i => by
    rw [hN,sem_blk1,op1 hNI (by decide),hNX,show rd N.M cOne=toWord 1 from hNI.2 0 (by decide),add1]
  refine ⟨by rw [h5,if_pos rfl],by rw [h5,if_neg (by decide)]; exact hNK,
    by rw [h5,if_neg (by decide)]; exact hNP,
    by rw [h5,if_neg (by decide)]; exact hN512,fun i hi => ?_,fun i hi1 hi2 => ?_,fun h => ?_⟩ <;> rw [h5]
  · rw [if_neg (fun h => hi (Or.inr (Or.inl (by subst h; decide)))),hNf i hi]
  · rw [if_neg (by simp only [xsB_eq,rX] at *; lia),hNx i hi1 hi2]
  · rw [if_neg (by simp only [xsB_eq,rX]; lia),hNb h]
end Rec
theorem agL_length_gen {N:ℕ} (S:Finset (Fin N)) (A:ℕ→Prop) (hA : ∀ x,A x ↔ ∃ h:x < N,⟨x,h⟩∈S) :
    (agL A N).length=S.card:=by
  classical
  have e1:(agL A N).length=((Finset.range N).filter A).card:=by
    simp only [agL,Finset.card,Finset.filter_val,Finset.range_val,Multiset.range,Multiset.filter_coe,
      Multiset.coe_card]
  rw [e1,← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_map,Fin.valEmbedding_apply,hA]
  constructor
  · rintro ⟨h,h',hm⟩; exact ⟨⟨x,h⟩,hm,rfl⟩
  · rintro ⟨y,hy,rfl⟩; exact ⟨y.isLt,y.isLt,hy⟩
theorem agL_length (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (o:TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22)) (l2:List Ev) :
    (agL (AgN cs o l2) nCol).length=(agreeOf cs o l2).card:=by
  rw [nCol_eq]; exact agL_length_gen _ _ fun _ => Iff.rfl
theorem kOf_succ (A:ℕ→Prop) (j:ℕ) [Decidable (A j)] :
    kOf A (j + 1)=if A j∧kOf A j < 696 then kOf A j + 1 else kOf A j:=by
  classical
  unfold kOf
  rw [agL_succ]
  by_cases h:A j
  · simp only [h,if_true,List.length_append,List.length_singleton,true_and]
    by_cases h2:min 696 (agL A j).length < 696
    · rw [if_pos h2]; lia
    · rw [if_neg h2]; lia
  · simp [h]
theorem agL_get_succ_left (A:ℕ→Prop) (j i:ℕ) (h:i < (agL A j).length) :
    (agL A (j + 1))[i]'(by classical rw [agL_succ,List.length_append]; lia)=(agL A j)[i]:=by
  classical
  simp only [agL_succ]
  exact List.getElem_append_left h
theorem agL_get_succ_new (A:ℕ→Prop) (j:ℕ) (hA:A j) :
    (agL A (j + 1))[(agL A j).length]'(by classical rw [agL_succ,if_pos hA]; simp)=j:=by
  classical
  simp only [agL_succ,if_pos hA]
  simp
section Main
attribute [local irreducible] entryK storeM
theorem not_writes_recIR_rC : ¬ Writes recIR rC:=by
  simp +decide [recIR,Writes,Prim.dst,rC,rF,rG,rK,rP,rX,cTmp]
theorem wf_body {col:XIR} (hc:WF col) (hcw : ¬ Writes col rC) :
    WF (.loopK rC rN (toWord nCol) (.seq col recIR)) :=
  ⟨⟨by decide,by decide,by decide⟩,by decide,fun h => h.elim hcw not_writes_recIR_rC,hc,wf_recIR⟩
theorem wf_initPs:WF (.blk initPs):=by simp +decide [WF,initPs,Prim.dst,rX,rK,rP,r512,rN]
theorem decS_o (c:ℕ) (t:St):(decS c t).o=t.o:=rfl
def LoopQ (I:Array Word) (s0:St) (Corr:Prop) (A:ℕ→Prop) (Pre:Mem→Prop) (j:ℕ) (t:St):Prop :=
  Inv t.M∧t.M.size=s0.M.size∧t.o=s0.o∧rd t.M rX=toWord j∧rd t.M r512=696 ∧
    (∀ i,regs≤ i→i < scB→ rd t.M i=rd s0.M i) ∧
    ∃ k≤696,rd t.M rK=toWord k∧rd t.M rP=toWord (xsB + k) ∧
      (Corr→k=kOf A j∧RecOK A j t.M∧Pre t.M)
theorem rd_init {M:Mem} (hM:Inv M) (i:ℕ) :
    rd (runPrims initPs M) i =
      if i=rN then toWord nCol else if i=r512 then 696 else if i=rP then toWord xsB
      else if i=rK then 0 else if i=rX then 0 else rd M i:=by
  have hs:=hM.1
  simp only [regs] at hs
  have a1:65 < M.size:=by lia
  have a2:66 < M.size:=by lia
  have a3:67 < M.size:=by lia
  have a4:68 < M.size:=by lia
  have a5:71 < M.size:=by lia
  simp only [initPs,runPrims,List.foldl,Prim.run,rd_set,size_set,rX,rK,rP,r512,rN,a1,a2,a3,
    a4,a5,and_true]
  by_cases h1:i=65
  · subst h1; simp
  by_cases h2:i=71
  · subst h2; simp
  by_cases h3:i=68
  · subst h3; simp
  by_cases h4:i=67
  · subst h4; simp
  by_cases h5:i=66
  · subst h5; simp
  simp [h1,h2,h3,h4,h5,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5]
theorem final_xs (A:ℕ→Prop) (S:Finset (Fin (2 ^ 22))) (hA : ∀ x,A x ↔ ∃ h:x < 2 ^ 22,⟨x,h⟩∈S)
    (M:Mem) (hrec:RecOK A nCol M) (h512:kOf A nCol=696) :
    ∃ xs:ℕ→Fin (2 ^ 22),(∀ k < 696,xs k∈S)∧XsAt M xs:=by
  have hl:696≤(agL A nCol).length:=h512 ▸ kOf_le A nCol
  have hb : ∀ i (hi:i < (agL A nCol).length),(agL A nCol)[i] < 2 ^ 22:=fun i hi =>
    lt_of_lt_of_eq (agL_mem (List.getElem_mem hi)).1 nCol_eq
  refine ⟨fun i => if h:i < (agL A nCol).length then ⟨(agL A nCol)[i],hb i h⟩ else 0,
    fun i hi => ?_,fun i hi => ?_,fun i i' hii hi' => ?_⟩
  · have h:i < (agL A nCol).length:=by lia
    obtain ⟨h1,h2⟩:=(hA _).1 (agL_mem (List.getElem_mem h)).2
    simp only [dif_pos h]
    exact h2
  · simp only [dif_pos (show i < (agL A nCol).length by lia)]
    exact hrec i (by lia)
  · simp only [dif_pos (show i < (agL A nCol).length by lia),
      dif_pos (show i' < (agL A nCol).length by lia),Fin.mk_lt_mk]
    exact List.pairwise_iff_getElem.1 (agL_pairwise A nCol) i i' (by lia) (by lia) hii
theorem scanOK_of {pre col:XIR} {Pre:PreT} (hp:PartOK pre PreW) (hc:PartOK col ColW)
    (hps:PreSpec pre Pre) (hcs:ColSpec col Pre) (hst:PreStable Pre):ScanOK (mkScan pre col):=by
  intro I s cs o l2 hInv hsz hB
  classical
  set A:=AgN cs o l2 with hA
  set Corr:=LogRS l2∧Lvm6.Whir.PQ.CNPD.admD (decBo (l2Val l2)) with hCorr
  have hcw : ¬ Writes col rC:=fun h => by
    have:=hc.wr rC (by decide) h; simp only [ColW,rC] at this; lia
  set s1:=semXIR I pre s with hs1
  have hI1:Inv s1.M:=inv_sem I hp.wf hInv
  have hsz1:s1.M.size=s.M.size:=size_sem I pre s
  obtain ⟨ho1,hf1⟩:=hp.heap I s hInv hsz
  have hpre1:Corr→Pre cs o l2 s1.M:=fun ⟨h1,h2⟩ => hps I s cs o l2 hInv hsz hB h1 h2
  set s2:=semXIR I (.blk initPs) s1 with hs2
  have hI2:Inv s2.M:=inv_sem I wf_initPs hI1
  have hsz2:s2.M.size=s.M.size:=by rw [hs2,size_sem]; exact hsz1
  have hr2 : ∀ i,rd s2.M i=_:=fun i => rd_init hI1 i
  have hf2 : ∀ i,¬ RecW i→ rd s2.M i=rd s1.M i:=fun i hi => by
    rw [hr2]
    have : ∀ r,64≤r→ r < 72→i≠r:=fun r h1 h2 h => hi (Or.inr (Or.inl ⟨h ▸ h1,h ▸ h2⟩))
    simp only [rN,r512,rP,rK,rX]
    simp only [this 65 (by lia) (by lia),this 71 (by lia) (by lia),
      this 68 (by lia) (by lia),this 67 (by lia) (by lia),this 66 (by lia) (by lia),ite_false]
  have hN2:rd s2.M rN=toWord nCol:=by rw [hr2,if_pos rfl]
  have hloop:=loopK_run I (c:=rC) (n:=rN) (.seq col recIR) (LoopQ I s Corr A (Pre cs o l2)) s2 hI2 (by decide) (by decide)
    (by decide) hN2 (by rw [nCol_eq]; norm_num) ?h0 ?hstep
  case h0 =>
    have he : ∀ i,i≠rC→i≠cTmp→ rd (entryK rC rN (toWord nCol) s2.M) i=rd s2.M i :=
      fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    refine ⟨inv_entryK hI2 (by decide),by rw [size_entryK]; exact hsz2,ho1,?_,?_,?_,0,
      by lia,?_,?_,?_⟩
    · show rd (entryK _ _ _ _) rX=_
      rw [he rX (by decide) (by decide),hr2]; simp +decide
    · show rd (entryK _ _ _ _) r512=_
      rw [he r512 (by decide) (by decide),hr2]; simp +decide
    · intro i h1 h2
      show rd (entryK _ _ _ _) i=_
      have hnr : ¬ RecW i:=by
        simp only [RecW,cTmp,xsB_eq,scB_eq,regs] at *; lia
      rw [he i (by simp only [rC,regs] at *; lia) (by simp only [cTmp,regs] at *; lia),
        hf2 i hnr,hf1 i h1 (by simp only [scS_eq,scB_eq] at *; lia)]
    · show rd (entryK _ _ _ _) rK=_
      rw [he rK (by decide) (by decide),hr2]; simp +decide
    · show rd (entryK _ _ _ _) rP=_
      rw [he rP (by decide) (by decide),hr2]; simp +decide
    · intro hC
      refine ⟨by simp [kOf,agL],fun i h => absurd h (by simp [kOf,agL]),?_⟩
      refine hst cs o l2 s1.M _ (by show (entryK _ _ _ _).size=_; rw [size_entryK,hsz2,hsz1])
        (fun i hi => ?_) (hpre1 hC)
      show rd (entryK _ _ _ _) i=_
      rw [he i (fun h => hi (Or.inr (Or.inl (by subst h; decide)))) (fun h => hi (Or.inl h)),hf2 i hi]
  case hstep =>
    intro j t hj ⟨hI,hsz',ho,hX,h512,hfr,k,hk,hK,hP,hcorr⟩
    have hj':j < 2 ^ 22:=nCol_eq ▸ hj
    set t1:=semXIR I col t with ht1
    have hI1:Inv t1.M:=inv_sem I hc.wf hI
    have hsz1:t1.M.size=s.M.size:=by rw [ht1,size_sem]; exact hsz'
    obtain ⟨ho1,hh1⟩:=hc.heap I t hI (by rw [hsz']; exact hsz)
    have hreg1 : ∀ i,i < regs → ¬ ColW i→ rd t1.M i=rd t.M i:=fun i hi hw =>
      frame I col t hc.wf hI i hi (fun h => hw (hc.wr i hi h))
    have nc : ∀ i,64≤ i→i < 72 → ¬ ColW i:=fun i h1 h2 h => by simp only [ColW] at h; lia
    have hX1:rd t1.M rX=toWord j:=by rw [hreg1 rX (by decide) (nc _ (by decide) (by decide)),hX]
    have hK1:rd t1.M rK=toWord k:=by rw [hreg1 rK (by decide) (nc _ (by decide) (by decide)),hK]
    have hP1:rd t1.M rP=toWord (xsB + k):=by
      rw [hreg1 rP (by decide) (nc _ (by decide) (by decide)),hP]
    have h5121:rd t1.M r512=696:=by rw [hreg1 r512 (by decide) (nc _ (by decide) (by decide)),h512]
    obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9,r10⟩ :=
      recIR_sem I t1 hI1 (by rw [hsz1]; exact hsz) hX1 hK1 hP1 h5121 hk hj'
    set t2:=semXIR I recIR t1 with ht2
    have e12:semXIR I (.seq col recIR) t=t2:=rfl
    rw [e12]
    set b:=rd t1.M rR=rd t1.M rQ∧k < 696 with hb
    have hd : ∀ i,i≠rC→ rd (decS rC t2).M i=rd t2.M i:=fun i h => rd_decS (Ne.symm h) _
    refine ⟨inv_decS r1 (by decide),by rw [size_decS,r3,hsz1],by rw [decS_o,r2,ho1,ho],
      by rw [hd rX (by decide),r4],by rw [hd r512 (by decide),r7],?_,if b then k + 1 else k,
      by split <;> lia,by rw [hd rK (by decide),r5],by rw [hd rP (by decide),r6],?_⟩
    · intro i h1 h2
      have hnr : ¬ RecW i:=by simp only [RecW,cTmp,xsB_eq,scB_eq,regs] at *; lia
      rw [hd i (by simp only [rC,regs] at *; lia),r8 i hnr,
        hh1 i h1 (by simp only [scS_eq,scB_eq] at *; lia),hfr i h1 h2]
    · intro hC
      obtain ⟨hkk,hrec,hpre⟩:=hcorr hC
      obtain ⟨hpre1,hag⟩:=hcs I t cs o l2 j hI (by rw [hsz']; exact hsz) hpre hX hj'
      have hbA:b↔(A j∧kOf A j < 696):=by rw [hb,hag,hkk]
      have hkn:(if b then k + 1 else k)=kOf A (j + 1):=by
        rw [kOf_succ]
        by_cases h:b
        · rw [if_pos h,if_pos (hbA.1 h),hkk]
        · rw [if_neg h,if_neg (fun h' => h (hbA.2 h')),hkk]
      refine ⟨hkn,fun i hi => ?_,?_⟩
      · rw [hd (xsB + i) (by simp only [xsB_eq,rC]; lia)]
        have hl:=kOf_le A j
        by_cases hik:i < k
        · rw [r9 (xsB + i) (by lia) (by lia),
            hh1 (xsB + i) (by simp only [xsB_eq,regs]; lia) (by simp only [xsB_eq,scS_eq]; lia),
            hrec i (by lia),agL_get_succ_left A j i (by lia)]
        · have hbt:b:=by
            by_contra h; rw [← hkn,if_neg h] at hi; lia
          have hik':i=k:=by rw [← hkn,if_pos hbt] at hi; lia
          subst hik'
          have hlen:i=(agL A j).length:=by
            have:=(hbA.1 hbt).2; unfold kOf at this hkk; lia
          rw [r10 hbt,toNat_toWord (by lia)]
          have:=agL_get_succ_new A j (hbA.1 hbt).1
          simp only [hlen]; exact this.symm
      · have h2:Pre cs o l2 t2.M:=hst cs o l2 t1.M t2.M r3 r8 hpre1
        exact hst cs o l2 t2.M (decS rC t2).M (size_decS ..)
          (fun i hi => hd i (fun h => hi (Or.inr (Or.inl (by subst h; decide))))) h2
  have e:semXIR I (mkScan pre col) s=semXIR I (.loopK rC rN (toWord nCol) (.seq col recIR)) s2:=rfl
  rw [e]
  obtain ⟨hI,-,ho,-,-,hfr,k,-,-,-,hcorr⟩:=hloop
  refine ⟨⟨hI,ho,fun x h1 h2 => hfr x h1 h2⟩,fun hR hadm hcard => ?_⟩
  obtain ⟨hkk,hrec,-⟩:=hcorr ⟨hR,hadm⟩
  have hlen:=agL_length cs o l2
  have h512:kOf A nCol=696:=by unfold kOf; rw [hlen]; lia
  exact final_xs A (agreeOf cs o l2) (fun _ => Iff.rfl) _ hrec h512
end Main
theorem recIR_cost:cost recIR 0=17∧sizeIR recIR=19:=by decide
theorem initPs_cost:blkSteps initPs.length=9:=rfl
theorem toNat_nCol:(toWord nCol).toNat=2 ^ 22:=by rw [nCol_eq]; rfl
theorem checked_mkScan {pre col:XIR} {Cp Zp Cc Zc:ℕ} (hp:Checked pre Cp Zp) (hc:Checked col Cc Zc)
    (hcw : ¬ Writes col rC) :
    Checked (mkScan pre col) (Cp + 2 ^ 22 * (Cc + 25) + 19) (Zp + Zc + 45):=by
  obtain ⟨w,f,o,c,z⟩:=hp
  obtain ⟨w',f',o',c',z'⟩:=hc
  have hW:WF (mkScan pre col) :=
    ⟨(Lvm6.Subfield32.Static.wellFormed_iff _).1 w,wf_initPs,
      wf_body ((Lvm6.Subfield32.Static.wellFormed_iff _).1 w') hcw⟩
  refine ⟨(Lvm6.Subfield32.Static.wellFormed_iff _).2 hW,?_,?_,?_,?_⟩
  · simp only [mkScan,Lvm6.Subfield32.Static.fixed,f,f',Bool.true_and,Bool.and_true]; rfl
  · simp only [mkScan,Lvm6.FD.hasOutF,o,o',Bool.false_or,Bool.or_false]; rfl
  · simp only [mkScan,cost,recIR_cost.1,initPs_cost,toNat_nCol]
    generalize (2:ℕ) ^ 22=T
    have:=Nat.mul_le_mul_left T (show cost col 0 + 17 + 1 + 3≤Cc + 25 by omega)
    linarith
  · simp only [mkScan,sizeIR,recIR_cost.2,initPs_cost]
    omega
theorem checked_mkScan_caps {pre col:XIR} {Cp Zp Cc Zc:ℕ} (hp:Checked pre Cp Zp)
    (hc:Checked col Cc Zc) (hcw : ¬ Writes col rC) (hCp:Cp≤10 ^ 12) (hCc:Cc≤2 * 10 ^ 7)
    (hZ:Zp + Zc + 45≤zScan):Checked (mkScan pre col) cScan zScan:=by
  obtain ⟨w,f,o,c,z⟩:=checked_mkScan hp hc hcw
  refine ⟨w,f,o,?_,z.trans hZ⟩
  have:=Nat.mul_le_mul_left (2 ^ 22) (show Cc + 25≤2 * 10 ^ 7 + 25 by lia)
  have e:cScan=85000000000000:=rfl
  rw [e]
  have e2:(2:ℕ) ^ 22 * (2 * 10 ^ 7 + 25)=83886184857600:=by norm_num
  linarith
end Lvm6.Whir.PQ.BLD.Scan
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan
open Polynomial Finset LeanVM.Parameters Lvm6.PQFields Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
  Lvm6.Whir.PQ.BLD RecursionFast Lvm.X Lvm6.X Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
noncomputable def eM (M:Mem) (k:ℕ):E2:=rdE2 M (Rep.bL2 + 2 * k)
noncomputable def gM (M:Mem) (x:ℕ) (u:Fin (0 + 4)→Bool):E2 :=
  rdE2 M (XGB.wB6 2 + 2 * (x * 2 ^ (0 + 4) + LeanVM.Protocol.Whir.bitsToNat u))
noncomputable def sM (M:Mem) (k:Fin (159 + 1)):E2:=rdE2 M (Rep.bS + 2 * (k:ℕ))
noncomputable def vM (M:Mem):List E2:=List.ofFn fun t:Fin 80 => rdE2 M (Rep.bV + 2 * (t:ℕ))
noncomputable def respV (M:Mem) (x:ℕ):E2 :=
  ∑ c∈range 255,uK (codeAt (decRv (eM M)) c) * novE 8 c (uK x)
noncomputable def gV (M:Mem) (x:ℕ):E2 :=
  let bo:=decBo (eM M)
  let γ:Fin (95 + 1)→E2:=gv (decGam (eM M))
  let s:=sM M
  let G:=gM M x
  let y:=uK x
  (∑ t:Fin 80,γ ⟨t,by lia⟩ * (SE G (alC s t) + (vM M).getD t 0) / (y + xiC s t)) +
    ((∑ u:Fin 16,γ ⟨80 + u,by lia⟩ * novE 4 u y) * LrE bo G + ∑ r,wNE γ bo r * lag zN r y) /
      (whE 4 y + bo.ζ)
noncomputable def qV (M:Mem) (x:ℕ):E2 :=
  uK (Lvm6.Subfield32.decode (gV M x).re.toBitVec.toNat % 2 ^ 32)
theorem decBo_congr {e e':ℕ→E2} (h : ∀ k < 306,e k=e' k):decBo e=decBo e':=by
  simp only [decBo]
  have h1:(List.ofFn fun r:Fin 12 ↦ e (4 * r + 3))=List.ofFn fun r:Fin 12 ↦ e' (4 * r + 3) :=
    List.ofFn_inj.2 (funext fun r => h _ (by lia))
  have h2:(List.ofFn fun c:Fin 16 ↦ e (48 + c))=List.ofFn fun c:Fin 16 ↦ e' (48 + c) :=
    List.ofFn_inj.2 (funext fun c => h _ (by lia))
  have h3:(List.ofFn fun u:Fin 15 ↦ e (66 + u))=List.ofFn fun u:Fin 15 ↦ e' (66 + u) :=
    List.ofFn_inj.2 (funext fun u => h _ (by lia))
  rw [h1,h2,h3,h 65 (by lia)]
theorem decGam_congr {e e':ℕ→E2} (h : ∀ k < 306,e k=e' k):decGam e=decGam e' :=
  List.ofFn_inj.2 (funext fun k => h _ (by omega))
theorem decRv_congr {e e':ℕ→E2} (h : ∀ k < 306,e k=e' k):decRv e=decRv e' :=
  List.ofFn_inj.2 (funext fun k => h _ (by omega))
theorem l2Val_eM {M:Mem} {cs o l2} (hB:BldIn (V2 bFmt) M cs o l2) (hR:LogRS l2) :
    ∀ k < 306,l2Val l2 k=eM M k:=fun k hk => by
  rcases hR k hk with ⟨x,hx⟩ | ⟨x,hx⟩
  · have:=hB.evs k hk _ hx
    simp only [l2Val,hx,eM]; exact this.symm
  · have:=hB.evs k hk _ hx
    simp only [l2Val,hx,eM]; exact this.symm
theorem vM_getD (M:Mem) {cs o l2} (hB:BldIn (V2 bFmt) M cs o l2) (t:ℕ) (ht:t < 80) :
    (vM M).getD t 0=o.v.getD t 0:=by
  rw [vM,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact ht),List.getElem_ofFn]
  exact hB.ans t ht
theorem GE_congr_v (G:(Fin (0 + 4)→Bool)→E2) (s:Fin (159 + 1)→E2) {v v':List E2}
    (h : ∀ t < 80,v.getD t 0=v'.getD t 0) (bo:OutD) (γ:Fin (95 + 1)→E2) (y:E2) :
    GE G s v bo γ y=GE G s v' bo γ y:=by
  unfold GE
  rw [sum_congr rfl fun t _ => by rw [h t t.isLt]]
set_option maxRecDepth 20000 in
theorem mem_agreeOf (cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (o:TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22)) (l2:List Ev) (j:Fin (2 ^ 22)) :
    j∈agreeOf cs o l2↔(RespD (decRv (l2Val l2))).eval (uK j) =
      qwD bFmt (wordOf cs) o.s o.v (decBo (l2Val l2)) (gv (decGam (l2Val l2))) j :=
  Finset.mem_filter.trans (and_iff_right (mem_univ _))
set_option maxRecDepth 20000 in
theorem agN_iff {M:Mem} {cs o l2} (hB:BldIn (V2 bFmt) M cs o l2) (hR:LogRS l2)
    (hadm:admD (decBo (l2Val l2))) {x:ℕ} (hx:x < 2 ^ 22) :
    AgN cs o l2 x↔respV M x=qV M x:=by
  have he:=l2Val_eM hB hR
  rw [decBo_congr he] at hadm
  have hmem : ∀ h:x < 2 ^ 22,(⟨x,h⟩:Fin (2 ^ 22))∈agreeOf cs o l2↔respV M x=qV M x:=by
    intro h
    have hGf:(fun u => wordOf cs u ⟨x,h⟩)=gM M x:=funext fun u => (hB.word ⟨x,h⟩ u).symm
    have hs:o.s=sM M:=funext fun k => (hB.smp k).symm
    have hG:GE (gM M x) (sM M) (vM M) (decBo (eM M)) (gv (decGam (eM M))) (uK x)=gV M x:=by
      rw [ge_closed]; rfl
    have hq:qwD bFmt (wordOf cs) o.s o.v (decBo (eM M)) (gv (decGam (eM M))) ⟨x,h⟩=qV M x:=by
      rw [qwClosed _ _ _ _ _ _ hadm,tau_fmt]
      change uK _=uK _
      rw [show (algebraMap K E2 (Lvm6.Subfield32.point x))=uK x from rfl,hGf,hs,
        GE_congr_v _ _ (fun t ht => (vM_getD M hB t ht).symm),hG]
    rw [mem_agreeOf,decRv_congr he,decBo_congr he,decGam_congr he,resp_eval,hq]
    rfl
  exact ⟨fun ⟨h,hm⟩ => (hmem h).1 hm,fun hv => ⟨hx,(hmem hx).2 hv⟩⟩
end Lvm6.Whir.PQ.BLD.Scan
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan
open Polynomial Finset LeanVM.Parameters Lvm6.PQFields Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
  Lvm6.Whir.PQ.BLD RecursionFast Lvm.X Lvm6.X Lvm6.Whir.PQ.Rep
open LeanVM.Protocol.Compile (Ev)
def InP:PreT:=fun cs o l2 M =>
  BldIn (V2 bFmt) M cs o l2∧LogRS l2∧admD (decBo (l2Val l2))
theorem rdE2_congr {M M':Mem} {a:ℕ} (h0:rd M' a=rd M a) (h1:rd M' (a + 1)=rd M (a + 1)) :
    rdE2 M' a=rdE2 M a:=by
  unfold Lvm6.X.rdE2 rdK
  rw [h0,h1]
theorem bitsToNat_lt (u:Fin (0 + 4)→Bool):LeanVM.Protocol.Whir.bitsToNat u < 2 ^ (0 + 4) :=
  LeanVM.Protocol.Whir.bitsToNat_lt u
theorem bldIn_frame {M M':Mem} {cs o l2} (hB:BldIn (V2 bFmt) M cs o l2)
    (h : ∀ i,regs≤ i→i < scB→ rd M' i=rd M i):BldIn (V2 bFmt) M' cs o l2:=by
  have hb : ∀ a,regs≤a→a + 1 < scB→ rdE2 M' a=rdE2 M a:=fun a h1 h2 =>
    rdE2_congr (h a h1 (by lia)) (h (a + 1) (by lia) h2)
  have e1:XGB.wB6 2=2617245696:=rfl
  refine ⟨fun p u => ?_,fun k => ?_,fun k hk => ?_,fun k hk e he => ?_⟩
  · have:=bitsToNat_lt u
    have hp:=p.isLt
    rw [hb _ (by simp only [regs,e1]; lia) (by simp only [scB_eq,e1] at *; lia)]
    exact hB.word p u
  · have:=k.isLt
    rw [hb _ (by simp only [regs,Rep.bS]; lia) (by simp only [scB_eq,Rep.bS]; lia)]
    exact hB.smp k
  · rw [hb _ (by simp only [regs,Rep.bV]; lia) (by simp only [scB_eq,Rep.bV]; lia)]
    exact hB.ans k hk
  · have:=hB.evs k hk e he
    have hk':k < 306:=hk
    cases e with
    | read x =>
      show rdE2 M' _=_
      rw [hb _ (by simp only [regs,Rep.bL2]; lia) (by simp only [scB_eq,Rep.bL2]; lia)]; exact this
    | sample x =>
      show rdE2 M' _=_
      rw [hb _ (by simp only [regs,Rep.bL2]; lia) (by simp only [scB_eq,Rep.bL2]; lia)]; exact this
    | _ => trivial
theorem inP_stable:PreStable InP:=fun cs o l2 M M' _ h ⟨hB,hR,ha⟩ =>
  ⟨bldIn_frame hB fun i h1 h2 => h i (by simp only [RecW,cTmp,xsB_eq,scB_eq,regs] at *; omega),hR,ha⟩
theorem preSpec_nil:PreSpec (.blk []) InP:=fun _ _ _ _ _ _ _ hB hR ha => ⟨hB,hR,ha⟩
theorem partOK_nil:PartOK (.blk []) PreW :=
  ⟨by simp [WF],fun i _ h => by simp [Writes] at h,fun _ _ _ _ => ⟨rfl,fun _ _ _ => rfl⟩⟩
def cmpIR (RA RB:ℕ):XIR :=
  .blk [.op .eq rR RA RB,.op .eq rQ (RA + 1) (RB + 1),.op .and rR rR rQ,.const rQ 1]
def ColVal (colC:XIR) (RA RB:ℕ):Prop :=
  ∀ (I:Array Word) (s:St) cs o l2 (x:ℕ),Inv s.M→2 ^ 34≤s.M.size→InP cs o l2 s.M →
    rd s.M rX=toWord x→x < 2 ^ 22 →
      (rdE2 (semXIR I colC s).M RA=rdE2 (semXIR I colC s).M RB↔respV s.M x=qV s.M x)
theorem wK_inj {a b:Word} (h:wK a=wK b):a=b:=by
  have:=congrArg BF64.toBitVec h
  simpa [wK] using this
theorem rdE2_eq_iff (M:Mem) (a b:ℕ) :
    rdE2 M a=rdE2 M b↔rd M a=rd M b∧rd M (a + 1)=rd M (b + 1):=by
  constructor
  · intro h
    have h0:=congrArg QuadraticAlgebra.re h
    have h1:=congrArg QuadraticAlgebra.im h
    exact ⟨wK_inj h0,wK_inj h1⟩
  · rintro ⟨h0,h1⟩
    simp only [Lvm6.X.rdE2,rdK,h0,h1]
theorem eq_and_one (p q:Prop) [Decidable p] [Decidable q] :
    ((if p then (1:Word) else 0) &&& (if q then 1 else 0))=1↔p∧q:=by
  by_cases hp:p <;> by_cases hq:q <;> simp [hp,hq]
theorem cmp_sem (I:Array Word) (t:St) (hM:Inv t.M) {RA RB:ℕ} (hA:RA + 1 < regs)
    (hB:RB + 1 < regs) (hA':RA + 1 < rR∨rQ < RA) (hB':RB + 1 < rR∨rQ < RB) :
    (rd (semXIR I (cmpIR RA RB) t).M rR=rd (semXIR I (cmpIR RA RB) t).M rQ ↔
      rdE2 t.M RA=rdE2 t.M RB) ∧
    ∀ i,i≠rR→i≠rQ→ rd (semXIR I (cmpIR RA RB) t).M i=rd t.M i:=by
  have hs:=hM.1
  simp only [regs] at hs hA hB
  have a1:rR < t.M.size:=by simp only [rR]; lia
  have a2:rQ < t.M.size:=by simp only [rQ]; lia
  refine ⟨?_,fun i h1 h2 => ?_⟩
  · rw [rdE2_eq_iff]
    simp only [cmpIR,sem_blk1,runPrims,List.foldl,Prim.run,rd_set,size_set,a1,a2,and_true,
      if_true,show rQ≠rR by decide,if_false]
    have n1:rR≠RA + 1:=by simp only [rR,rQ] at *; lia
    have n2:rR≠RB + 1:=by simp only [rR,rQ] at *; lia
    rw [if_neg n1,if_neg n2]
    exact eq_and_one _ _
  · simp only [cmpIR,sem_blk1,runPrims,List.foldl,Prim.run,rd_set,size_set,a1,a2,and_true,
      Ne.symm h1,Ne.symm h2,if_false]
def colOf (colC:XIR) (RA RB:ℕ):XIR := .seq colC (cmpIR RA RB)
theorem partOK_col {colC:XIR} (hc:PartOK colC ColW) (RA RB:ℕ):PartOK (colOf colC RA RB) ColW:=by
  refine ⟨⟨hc.wf,?_⟩,fun i hi h => ?_,fun I s hM hsz => ?_⟩
  · simp only [cmpIR,WF,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      Prim.dst,rR,rQ]; decide
  · rcases h with h | h
    · exact hc.wr i hi h
    · simp only [cmpIR,Writes,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,
        exists_eq_left,Prim.dst,rR,rQ,exists_false] at h
      simp only [ColW]; lia
  · obtain ⟨ho,hh⟩:=hc.heap I s hM hsz
    have hIt:Inv (semXIR I colC s).M:=inv_sem I hc.wf hM
    refine ⟨ho,fun i h1 h2 => ?_⟩
    have hs:=hIt.1
    show rd (runPrims _ (semXIR I colC s).M) i=rd s.M i
    rw [← hh i h1 h2]
    refine rd_runPrims_of_not_writes (fun p hp => ?_) _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    simp only [regs] at h1
    rcases hp with rfl | rfl | rfl | rfl <;> simp only [Prim.dst,rR,rQ] <;> omega
theorem colSpec_col {colC:XIR} {RA RB:ℕ} (hc:PartOK colC ColW) (hv:ColVal colC RA RB)
    (hA:RA + 1 < regs) (hB:RB + 1 < regs) (hA':RA + 1 < rR∨rQ < RA) (hB':RB + 1 < rR∨rQ < RB) :
    ColSpec (colOf colC RA RB) InP:=by
  intro I s cs o l2 x hI hsz hP hX hx
  obtain ⟨ho,hh⟩:=hc.heap I s hI hsz
  have hIt:Inv (semXIR I colC s).M:=inv_sem I hc.wf hI
  obtain ⟨hcmp,hfr⟩:=cmp_sem I (semXIR I colC s) hIt hA hB hA' hB'
  have e:semXIR I (colOf colC RA RB) s=semXIR I (cmpIR RA RB) (semXIR I colC s):=rfl
  rw [e]
  obtain ⟨hB0,hR,ha⟩:=hP
  refine ⟨⟨bldIn_frame hB0 fun i i1 i2 => ?_,hR,ha⟩,?_⟩
  · rw [hfr i (by simp only [rR,regs] at *; lia) (by simp only [rQ,regs] at *; lia),
      hh i i1 (by simp only [scS_eq,scB_eq] at *; lia)]
  · rw [hcmp,hv I s cs o l2 x hI hsz ⟨hB0,hR,ha⟩ hX hx]
    exact (agN_iff hB0 hR ha hx).symm
theorem not_writes_col {colC:XIR} (hc:PartOK colC ColW) (RA RB:ℕ) : ¬ Writes (colOf colC RA RB) rC :=
  fun h => by have:=(partOK_col hc RA RB).wr rC (by decide) h; simp only [ColW,rC] at this; lia
theorem scanOK_col {colC:XIR} {RA RB:ℕ} (hc:PartOK colC ColW) (hv:ColVal colC RA RB)
    (hA:RA + 1 < regs) (hB:RB + 1 < regs) (hA':RA + 1 < rR∨rQ < RA) (hB':RB + 1 < rR∨rQ < RB) :
    ScanOK (mkScan (.blk []) (colOf colC RA RB)) :=
  scanOK_of partOK_nil (partOK_col hc RA RB) preSpec_nil (colSpec_col hc hv hA hB hA' hB') inP_stable
theorem checked_nil:Checked (.blk []) 1 1:=by
  refine ⟨?_,rfl,rfl,by decide,by decide⟩
  exact (Lvm6.Subfield32.Static.wellFormed_iff _).2 (by simp [WF])
theorem checked_col {colC:XIR} {Cc Zc:ℕ} (hc:Checked colC Cc Zc) (RA RB:ℕ)
    (hw:WF (colOf colC RA RB)):Checked (colOf colC RA RB) (Cc + 8) (Zc + 8):=by
  obtain ⟨w,f,o,c,z⟩:=hc
  refine ⟨(Lvm6.Subfield32.Static.wellFormed_iff _).2 hw,?_,?_,?_,?_⟩
  · simp only [colOf,Lvm6.Subfield32.Static.fixed,f,Bool.true_and]; rfl
  · simp only [colOf,Lvm6.FD.hasOutF,o,Bool.false_or]; rfl
  · show cost colC 0 + cost (cmpIR RA RB) 0 + 1≤_
    have:cost (cmpIR RA RB) 0=7:=rfl
    lia
  · show sizeIR colC + sizeIR (cmpIR RA RB) + 1≤_
    have:sizeIR (cmpIR RA RB)=7:=rfl
    lia
theorem scan_col {colC:XIR} {RA RB Cc Zc:ℕ} (hc:PartOK colC ColW) (hv:ColVal colC RA RB)
    (hk:Checked colC Cc Zc) (hCc:Cc + 8≤2 * 10 ^ 7) (hZc:1 + (Zc + 8) + 45≤zScan)
    (hA:RA + 1 < regs) (hB:RB + 1 < regs) (hA':RA + 1 < rR∨rQ < RA) (hB':RB + 1 < rR∨rQ < RB) :
    ScanOK (mkScan (.blk []) (colOf colC RA RB))∧Checked (mkScan (.blk []) (colOf colC RA RB)) cScan zScan :=
  ⟨scanOK_col hc hv hA hB hA' hB',
    checked_mkScan_caps checked_nil (checked_col hk RA RB (partOK_col hc RA RB).wf) (not_writes_col hc RA RB)
      (by norm_num) hCc hZc⟩
end Lvm6.Whir.PQ.BLD.Scan
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan.Dsl
open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Whir.PQ.BLD
theorem toNat_tw {n:ℕ} (h:n < 2 ^ 64):(toWord n).toNat=n:=toNat_toWord h
theorem tw_add (a b:ℕ):XOp.add.eval (toWord a) (toWord b)=toWord (a + b):=by
  apply BitVec.eq_of_toNat_eq; simp [XOp.eval,toWord,BitVec.toNat_add,Nat.add_mod]
theorem tw_mul (a b:ℕ):XOp.mul.eval (toWord a) (toWord b)=toWord (a * b):=by
  apply BitVec.eq_of_toNat_eq; simp [XOp.eval,toWord,BitVec.toNat_mul,Nat.mul_mod]
def bitW (A:WE) (k:ℕ):WE := .op .and (.op .shr A (.lit (toWord k))) (.lit 1)
theorem bitW_val (venv:ℕ→Word) (xw:Word) (hp:ℕ→Word) (A:WE) {k:ℕ} (hk:k < 64) :
    wden venv xw hp (bitW A k)=0 ↔ ¬ (wden venv xw hp A).toNat.testBit k:=by
  have ha:=(wden venv xw hp A).isLt
  have e:wden venv xw hp A=toWord (wden venv xw hp A).toNat:=(BitVec.eq_of_toNat_eq (by rw [toNat_tw (wden venv xw hp A).isLt])).symm
  simp only [bitW,wden]
  rw [e,shr_toWord ((toNat_tw ha).symm ▸ ha) hk,and_one_toWord (lt_of_le_of_lt (Nat.div_le_self _ _)
    ((toNat_tw ha).symm ▸ ha)),bit_eq,toNat_tw ha]
  split_ifs with h <;> simp [h,toWord]
theorem uK_eq (n:ℕ):uK n=⟨wK (toWord (encode n)),wK 0⟩:=rfl
theorem uK_two_pow {j:ℕ} (hj:j < 64):uK (2 ^ j)=⟨wK (toWord coordinates[j]!),wK 0⟩:=by
  rw [uK_eq,coordinates_exact ⟨j,hj⟩]
theorem uK_xor (a b:ℕ):uK (a ^^^ b)=uK a + uK b:=by
  rw [uK,uK,uK,point_xor,map_add]
theorem uK_zero:uK 0=0:=by rw [uK,point_zero,map_zero]
theorem mod_two_pow_succ' (n k:ℕ) :
    n % 2 ^ (k + 1)=(n % 2 ^ k) ^^^ (if n.testBit k then 2 ^ k else 0):=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_mod_two_pow]
  split_ifs with h
  · rw [Nat.testBit_two_pow]
    rcases lt_trichotomy i k with hi | rfl | hi
    · simp [hi,show i < k + 1 by lia,Nat.ne_of_gt hi]
    · simp [h]
    · simp [show ¬ i < k + 1 by lia,show ¬ i < k by lia,show k≠i by lia]
  · rw [Nat.zero_testBit]
    rcases lt_trichotomy i k with hi | rfl | hi
    · simp [hi,show i < k + 1 by lia]
    · simp [h]
    · simp [show ¬ i < k + 1 by lia,show ¬ i < k by lia]
def ukE (A:WE):ℕ→EE
  | 0 => .cst 0 0
  | k + 1 => .add (ukE A k) (.ite (bitW A k) (.cst (toWord coordinates[k]!) 0) (.cst 0 0))
theorem ukE_dep (A:WE) : ∀ k,(ukE A k).dep≤1
  | 0 => by simp [ukE,EE.dep]
  | k + 1 => by simp only [ukE,EE.dep]; have:=ukE_dep A k; omega
theorem ukE_wd (A:WE) : ∀ k,(ukE A k).wd≤A.dep + 1
  | 0 => by simp [ukE,EE.wd]
  | k + 1 => by simp only [ukE,EE.wd,bitW,WE.dep]; have:=ukE_wd A k; omega
theorem ukE_rf (A:WE) {L Vs:ℕ→Prop} (hA:WRf Vs A) : ∀ k d,Rf (ukE A k) d L Vs
  | 0,_ => trivial
  | k + 1,d => ⟨ukE_rf A hA k d,by simp only [Rf,bitW,WRf]; exact ⟨⟨⟨hA,trivial⟩,trivial⟩,trivial,trivial⟩⟩
theorem ukE_val (A:WE) (env:ℕ→E2) (venv:ℕ→Word) (xw:Word) (hp:ℕ→Word)
    (hA:wok venv xw hp A) : ∀ k,k≤64 → ∀ d,eok (ukE A k) d env venv xw hp ∧
      eden (ukE A k) d env venv xw hp=uK ((wden venv xw hp A).toNat % 2 ^ k)
  | 0,_,d => ⟨trivial,by simp only [ukE,eden,Nat.pow_zero,Nat.mod_one,uK_zero]; rfl⟩
  | k + 1,hk,d => by
    obtain ⟨h1,h2⟩:=ukE_val A env venv xw hp hA k (by lia) d
    refine ⟨⟨h1,⟨⟨hA,trivial⟩,trivial⟩,by split_ifs <;> trivial⟩,?_⟩
    simp only [ukE,eden]
    rw [h2,mod_two_pow_succ',uK_xor]
    congr 1
    by_cases hb:(wden venv xw hp A).toNat.testBit k
    · rw [if_neg ((not_congr (bitW_val venv xw hp A (by lia))).2 (not_not.2 hb)),if_pos hb,
        uK_two_pow (by lia)]
    · rw [if_pos ((bitW_val venv xw hp A (by lia)).2 hb),if_neg hb,uK_zero]; rfl
section unfold
variable (d:ℕ) (env:ℕ→E2) (venv:ℕ→Word) (xw:Word) (hp:ℕ→Word)
theorem eden_add (a b:EE):eden (.add a b) d env venv xw hp=eden a d env venv xw hp + eden b (d + 1) env venv xw hp:=rfl
theorem eden_mul (a b:EE):eden (.mul a b) d env venv xw hp=eden a d env venv xw hp * eden b (d + 1) env venv xw hp:=rfl
theorem eden_inv (a:EE):eden (.inv a) d env venv xw hp=(eden a d env venv xw hp)⁻¹:=rfl
theorem eden_sum (n:ℕ) (e:EE):eden (.sum n e) d env venv xw hp =
    ∑ v∈range n,eden e (d + 1) env (Function.update venv d (toWord v)) xw hp:=rfl
theorem eden_prod (n:ℕ) (e:EE):eden (.prod n e) d env venv xw hp =
    ∏ v∈range n,eden e (d + 1) env (Function.update venv d (toWord v)) xw hp:=rfl
theorem eden_letE (a b:EE):eden (.letE a b) d env venv xw hp =
    eden b (d + 1) (Function.update env d (eden a d env venv xw hp)) venv xw hp:=rfl
theorem eden_tau (a:EE):eden (.tau a) d env venv xw hp =
    ⟨wK (toWord (encode (decode (eden a d env venv xw hp).re.toBitVec.toNat % 2 ^ 32))),wK 0⟩:=rfl
theorem eok_add (a b:EE):eok (.add a b) d env venv xw hp=(eok a d env venv xw hp∧eok b (d + 1) env venv xw hp):=rfl
theorem eok_mul (a b:EE):eok (.mul a b) d env venv xw hp=(eok a d env venv xw hp∧eok b (d + 1) env venv xw hp):=rfl
theorem eok_inv (a:EE):eok (.inv a) d env venv xw hp=eok a d env venv xw hp:=rfl
theorem eok_sum (n:ℕ) (e:EE):eok (.sum n e) d env venv xw hp =
    (n < 2 ^ 64 ∧ ∀ v < n,eok e (d + 1) env (Function.update venv d (toWord v)) xw hp):=rfl
theorem eok_prod (n:ℕ) (e:EE):eok (.prod n e) d env venv xw hp =
    (n < 2 ^ 64 ∧ ∀ v < n,eok e (d + 1) env (Function.update venv d (toWord v)) xw hp):=rfl
theorem eok_letE (a b:EE):eok (.letE a b) d env venv xw hp=(eok a d env venv xw hp ∧
    eok b (d + 1) (Function.update env d (eden a d env venv xw hp)) venv xw hp):=rfl
end unfold
def EV (e:EE) (env:ℕ→E2) (venv:ℕ→Word) (xw:Word) (hp:ℕ→Word) (v:E2):Prop :=
  ∀ d,eok e d env venv xw hp∧eden e d env venv xw hp=v
theorem ukE_ev (A:WE) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
    (hA:wok venv xw hp A) {k:ℕ} (hk:k≤64) :
    EV (ukE A k) env venv xw hp (uK ((wden venv xw hp A).toNat % 2 ^ k)) :=
  fun d => ukE_val A env venv xw hp hA k hk d
def pchain (f:ℕ→EE):ℕ→EE
  | 0 => .cst 1 0
  | n + 1 => .mul (pchain f n) (f n)
def schain (f:ℕ→EE):ℕ→EE
  | 0 => .cst 0 0
  | n + 1 => .add (schain f n) (f n)
theorem pchain_ev {f:ℕ→EE} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
    {g:ℕ→E2} : ∀ n,(∀ i < n,EV (f i) env venv xw hp (g i)) →
      EV (pchain f n) env venv xw hp (∏ i∈range n,g i)
  | 0,_ => fun d => ⟨trivial,by simp only [pchain,eden,prod_range_zero]; rfl⟩
  | n + 1,h => fun d => by
    obtain ⟨a1,a2⟩:=pchain_ev n (fun i hi => h i (by lia)) d
    obtain ⟨b1,b2⟩:=h n (by lia) (d + 1)
    exact ⟨⟨a1,b1⟩,by simp only [pchain,eden]; rw [a2,b2,prod_range_succ]⟩
theorem schain_ev {f:ℕ→EE} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
    {g:ℕ→E2} : ∀ n,(∀ i < n,EV (f i) env venv xw hp (g i)) →
      EV (schain f n) env venv xw hp (∑ i∈range n,g i)
  | 0,_ => fun d => ⟨trivial,by simp only [schain,eden,sum_range_zero]; rfl⟩
  | n + 1,h => fun d => by
    obtain ⟨a1,a2⟩:=schain_ev n (fun i hi => h i (by lia)) d
    obtain ⟨b1,b2⟩:=h n (by lia) (d + 1)
    exact ⟨⟨a1,b1⟩,by simp only [schain,eden]; rw [a2,b2,sum_range_succ]⟩
theorem pchain_dep {f:ℕ→EE} : ∀ n,(∀ i < n,(f i).dep=0)→(pchain f n).dep≤1
  | 0,_ => by simp [pchain,EE.dep]
  | n + 1,h => by simp only [pchain,EE.dep,h n (by omega)]; have:=pchain_dep n (fun i hi => h i (by omega)); omega
theorem schain_dep {f:ℕ→EE} : ∀ n,(∀ i < n,(f i).dep=0)→(schain f n).dep≤1
  | 0,_ => by simp [schain,EE.dep]
  | n + 1,h => by simp only [schain,EE.dep,h n (by omega)]; have:=schain_dep n (fun i hi => h i (by omega)); omega
theorem pchain_wd {f:ℕ→EE} {w:ℕ} : ∀ n,(∀ i < n,(f i).wd≤w)→(pchain f n).wd≤w
  | 0,_ => by simp [pchain,EE.wd]
  | n + 1,h => by simp only [pchain,EE.wd]; have:=pchain_wd n (fun i hi => h i (by omega)); have:=h n (by omega); omega
theorem schain_wd {f:ℕ→EE} {w:ℕ} : ∀ n,(∀ i < n,(f i).wd≤w)→(schain f n).wd≤w
  | 0,_ => by simp [schain,EE.wd]
  | n + 1,h => by simp only [schain,EE.wd]; have:=schain_wd n (fun i hi => h i (by omega)); have:=h n (by omega); omega
theorem pchain_rf {f:ℕ→EE} {L Vs:ℕ→Prop} : ∀ n,(∀ i < n,∀ d,Rf (f i) d L Vs) → ∀ d,Rf (pchain f n) d L Vs
  | 0,_,_ => trivial
  | n + 1,h,d => ⟨pchain_rf n (fun i hi => h i (by omega)) d,h n (by omega) _⟩
theorem schain_rf {f:ℕ→EE} {L Vs:ℕ→Prop} : ∀ n,(∀ i < n,∀ d,Rf (f i) d L Vs) → ∀ d,Rf (schain f n) d L Vs
  | 0,_,_ => trivial
  | n + 1,h,d => ⟨schain_rf n (fun i hi => h i (by omega)) d,h n (by omega) _⟩
def novB (A:WE) (b n:ℕ):EE:=pchain (fun i => .ite (bitW A i) (.lv (b + i)) (.cst 1 0)) n
theorem ite_ev {c:WE} {a b:EE} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} {va vb:E2}
    (hc:wok venv xw hp c) (ha:EV a env venv xw hp va) (hb:EV b env venv xw hp vb) :
    EV (.ite c a b) env venv xw hp (if wden venv xw hp c=0 then vb else va):=fun d => by
  refine ⟨⟨hc,?_⟩,?_⟩
  · split_ifs
    exacts [(hb d).1,(ha d).1]
  · simp only [eden]; split_ifs
    exacts [(hb d).2,(ha d).2]
theorem bit_ite_ev (A:WE) {k:ℕ} (hk:k < 64) {a b:EE} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word}
    {hp:ℕ→Word} {va vb:E2} (hA:wok venv xw hp A) (ha:EV a env venv xw hp va) (hb:EV b env venv xw hp vb) :
    EV (.ite (bitW A k) a b) env venv xw hp (if (wden venv xw hp A).toNat.testBit k then va else vb):=by
  have:=ite_ev (c:=bitW A k) ⟨⟨hA,trivial⟩,trivial⟩ ha hb
  by_cases h:(wden venv xw hp A).toNat.testBit k
  · rw [if_pos h]; rwa [if_neg ((not_congr (bitW_val venv xw hp A hk)).2 (not_not.2 h))] at this
  · rw [if_neg h]; rwa [if_pos ((bitW_val venv xw hp A hk).2 h)] at this
theorem lv_ev (j:ℕ) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} :
    EV (.lv j) env venv xw hp (env j):=fun _ => ⟨trivial,rfl⟩
theorem cst_ev (a b:Word) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} :
    EV (.cst a b) env venv xw hp ⟨wK a,wK b⟩:=fun _ => ⟨trivial,rfl⟩
theorem one_ev {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} :
    EV (.cst 1 0) env venv xw hp 1:=cst_ev 1 0
theorem zero_ev {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} :
    EV (.cst 0 0) env venv xw hp 0:=cst_ev 0 0
theorem novB_ev (A:WE) (b:ℕ) {n:ℕ} (hn:n≤64) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word}
    {hp:ℕ→Word} (hA:wok venv xw hp A) :
    EV (novB A b n) env venv xw hp
      (∏ i∈range n,if (wden venv xw hp A).toNat.testBit i then env (b + i) else 1) :=
  pchain_ev n fun i hi => bit_ite_ev A (by lia) hA (lv_ev _) one_ev
theorem add_ev {a b:EE} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} {va vb:E2}
    (ha:EV a env venv xw hp va) (hb:EV b env venv xw hp vb):EV (.add a b) env venv xw hp (va + vb) :=
  fun d => ⟨⟨(ha d).1,(hb (d + 1)).1⟩,by simp only [eden]; rw [(ha d).2,(hb (d + 1)).2]⟩
theorem mul_ev {a b:EE} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} {va vb:E2}
    (ha:EV a env venv xw hp va) (hb:EV b env venv xw hp vb):EV (.mul a b) env venv xw hp (va * vb) :=
  fun d => ⟨⟨(ha d).1,(hb (d + 1)).1⟩,by simp only [eden]; rw [(ha d).2,(hb (d + 1)).2]⟩
theorem inv_ev {a:EE} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} {va:E2}
    (ha:EV a env venv xw hp va):EV (.inv a) env venv xw hp va⁻¹ :=
  fun d => ⟨(ha d).1,by simp only [eden]; rw [(ha d).2]⟩
def adr (b k j:ℕ):WE := .op .add (.lit (toWord b)) (.op .mul (.lit (toWord k)) (.var j))
theorem adr_val {b k j v:ℕ} {venv:ℕ→Word} (xw:Word) (hp:ℕ→Word) (hj:venv j=toWord v) :
    wden venv xw hp (adr b k j)=toWord (b + k * v):=by
  simp only [adr,wden,hj,tw_mul,tw_add]
noncomputable def hpE (hp:ℕ→Word) (n:ℕ):E2:=⟨wK (hp n),wK (hp (n + 1))⟩
theorem cell_ev {A:WE} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} {n:ℕ}
    (hA:wok venv xw hp A) (hv:wden venv xw hp A=toWord n) (h1:regs≤n) (h2:n + 1 < 2 ^ 64) :
    EV (.cell A) env venv xw hp (hpE hp n):=fun _ => by
  have:(wden venv xw hp A).toNat=n:=by rw [hv,toNat_tw (by lia)]
  exact ⟨⟨hA,by lia,by lia⟩,by simp only [eden,this]; rfl⟩
theorem cellL_ev {n:ℕ} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
    (h1:regs≤n) (h2:n + 1 < 2 ^ 64):EV (.cell (.lit (toWord n))) env venv xw hp (hpE hp n) :=
  cell_ev trivial rfl h1 h2
theorem cellA_ev {b k j v:ℕ} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
    (hj:venv j=toWord v) (h1:regs≤b) (h2:b + k * v + 1 < 2 ^ 64) :
    EV (.cell (adr b k j)) env venv xw hp (hpE hp (b + k * v)) :=
  cell_ev ⟨trivial,trivial,trivial⟩ (adr_val xw hp hj) (by lia) h2
def PH (i:ℕ) (Z:EE) (d:ℕ):EE := .prod (2 ^ i) (.add Z (ukE (.var d) 7))
theorem upd_self (venv:ℕ→Word) (d:ℕ) (w:Word):Function.update venv d w d=w :=
  Function.update_self ..
theorem PH_val {i:ℕ} (hi:i≤7) {Z:EE} {d:ℕ} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word}
    {hp:ℕ→Word} {z:E2} (hZ : ∀ v < 2 ^ i,EV Z env (Function.update venv d (toWord v)) xw hp z) :
    eok (PH i Z d) d env venv xw hp∧eden (PH i Z d) d env venv xw hp=Scan.ph i z:=by
  have h2:2 ^ i≤2 ^ 7:=Nat.pow_le_pow_right (by norm_num) hi
  have hk : ∀ v < 2 ^ i,EV (ukE (.var d) 7) env (Function.update venv d (toWord v)) xw hp (uK v):=by
    intro v hv
    have:=ukE_ev (.var d) (env:=env) (venv:=Function.update venv d (toWord v)) (xw:=xw) (hp:=hp)
      trivial (k:=7) (by norm_num)
    simp only [wden,upd_self,toNat_tw (show v < 2 ^ 64 by lia),Nat.mod_eq_of_lt (show v < 2 ^ 7 by lia)]
      at this
    exact this
  refine ⟨⟨by lia,fun v hv => (add_ev (hZ v hv) (hk v hv) (d + 1)).1⟩,?_⟩
  simp only [PH,eden,Scan.ph]
  exact prod_congr rfl fun v hv => (add_ev (hZ v (mem_range.1 hv)) (hk v (mem_range.1 hv)) (d + 1)).2
def CODE (j:ℕ):WE :=
  .op .and (.op .shr (.ld (.op .add (.lit (toWord (Rep.bL2 + 356)))
    (.op .mul (.lit (toWord 2)) (.op .shr (.var j) (.lit (toWord 1))))))
    (.op .mul (.op .and (.var j) (.lit 1)) (.lit (toWord 32)))) (.lit mask32)
theorem CODE_val {j c:ℕ} (hc:c < 256) {venv:ℕ→Word} (xw:Word) (hp:ℕ→Word)
    (hj:venv j=toWord c) :
    (wden venv xw hp (CODE j)).toNat=(hp (Rep.bL2 + 356 + 2 * (c / 2))).toNat / 2 ^ (c % 2 * 32) % 2 ^ 32:=by
  have hw : ∀ w:Word,w=toWord w.toNat:=fun w =>
    (BitVec.eq_of_toNat_eq (by rw [toNat_tw w.isLt])).symm
  simp only [CODE,wden,hj]
  rw [shr_toWord (by lia) (by norm_num),tw_mul,tw_add,and_one_toWord (by lia),tw_mul,pow_one]
  rw [hw (hp _),shr_toWord (hp _).isLt (by lia),
    and_mask_toNat (lt_of_le_of_lt (Nat.div_le_self _ _) (hp _).isLt),toNat_tw (by unfold Rep.bL2; lia)]
theorem CODE_ok {j c:ℕ} (hc:c < 256) {venv:ℕ→Word} (xw:Word) (hp:ℕ→Word)
    (hj:venv j=toWord c):wok venv xw hp (CODE j):=by
  simp only [CODE,wok,wden,hj,and_true,true_and]
  rw [shr_toWord (by lia) (by norm_num),tw_mul,tw_add,toNat_tw (by unfold Rep.bL2; lia)]
  unfold Rep.bL2 regs; lia
theorem getD_ofFn {n:ℕ} (f:Fin n→E2) {k:ℕ} (hk:k < n):(List.ofFn f).getD k 0=f ⟨k,hk⟩:=by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk),List.getElem_ofFn]
theorem codeAt_eM (M:Mem) {c:ℕ} (hc:c < 256) :
    codeAt (decRv (eM M)) c=(rd M (Rep.bL2 + 356 + 2 * (c / 2))).toNat / 2 ^ (c % 2 * 32) % 2 ^ 32:=by
  rw [codeAt,decRv,getD_ofFn _ (by lia)]
  have e:(eM M (178 + c / 2)).re.toBitVec.toNat=(rd M (Rep.bL2 + 356 + 2 * (c / 2))).toNat:=by
    show (rdK M _).toBitVec.toNat=_
    rw [rdK_word]; congr 2; lia
  simp only [e]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
def eR:EE := .sum 255 (.mul (ukE (CODE 17) 32) (novB (.var 17) 7 8))
theorem eR_val (M:Mem) (x:ℕ) (env:ℕ→E2) (venv:ℕ→Word)
    (hW : ∀ i < 8,env (7 + i)=whE i (uK x)) :
    eok eR 17 env venv (toWord x) (rd M)∧eden eR 17 env venv (toWord x) (rd M)=respV M x:=by
  have key : ∀ c < 255,EV (.mul (ukE (CODE 17) 32) (novB (.var 17) 7 8)) env
      (Function.update venv 17 (toWord c)) (toWord x) (rd M)
      (uK (codeAt (decRv (eM M)) c) * novE 8 c (uK x)):=by
    intro c hc
    have h1:=ukE_ev (CODE 17) (env:=env) (venv:=Function.update venv 17 (toWord c)) (xw:=toWord x)
      (hp:=rd M) (CODE_ok (c:=c) (by lia) _ _ (upd_self _ _ _)) (k:=32) (by norm_num)
    have h2:=novB_ev (.var 17) 7 (n:=8) (by norm_num) (env:=env)
      (venv:=Function.update venv 17 (toWord c)) (xw:=toWord x) (hp:=rd M) trivial
    rw [CODE_val (c:=c) (by lia) _ _ (upd_self _ _ _),Nat.mod_mod,← codeAt_eM M (by lia)] at h1
    simp only [wden,upd_self,toNat_tw (show c < 2 ^ 64 by lia)] at h2
    convert mul_ev h1 h2 using 2
    simp only [novE]
    exact prod_congr rfl fun i hi => by rw [hW i (mem_range.1 hi)]
  refine ⟨⟨by norm_num,fun c hc => (key c hc 18).1⟩,?_⟩
  simp only [eR,eden,respV]
  exact sum_congr rfl fun c hc => (key c (mem_range.1 hc) 18).2
end Lvm6.Whir.PQ.BLD.Scan.Dsl
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan.Dsl
open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Whir.PQ.BLD
                    def KK (i:ℕ):EE := .cst (toWord coordinates[i]!) 0
                                            def eMc (k:ℕ):EE := .cell (.lit (toWord (Rep.bL2 + 2 * k)))
theorem KK_ev {i:ℕ} (hi:i < 64) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} :
    EV (KK i) env venv xw hp (uK (2 ^ i)):=by
  rw [uK_two_pow hi]; exact cst_ev _ _
theorem eMc_ev (M:Mem) {k:ℕ} (hk:k < 2 ^ 40) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} :
    EV (eMc k) env venv xw (rd M) (eM M k) :=
  cellL_ev (by unfold Rep.bL2 regs; lia) (by unfold Rep.bL2; lia)
theorem eM_hp (M:Mem) {n k:ℕ} (h:n=Rep.bL2 + 2 * k):hpE (rd M) n=eM M k:=by subst h; rfl
theorem cellE_ev (M:Mem) {b j v k:ℕ} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word}
    (hj:venv j=toWord v) (hb:b=Rep.bL2 + 2 * k) (hk:k + v < 2 ^ 40) :
    EV (.cell (adr b 2 j)) env venv xw (rd M) (eM M (k + v)):=by
  have:=cellA_ev (b:=b) (k:=2) (env:=env) (xw:=xw) (hp:=rd M) hj (by subst hb; unfold Rep.bL2 regs; lia)
    (by subst hb; unfold Rep.bL2; lia)
  rwa [eM_hp M (k:=k + v) (by lia)] at this
theorem uK_map (n:ℕ):algebraMap K E2 (point n)=uK n:=rfl
theorem van_map (i:ℕ) (a:K) :
    algebraMap K E2 (Lvm6.Subfield32.Whir.vanishingAt i a)=Scan.ph i (algebraMap K E2 a):=by
  rw [Lvm6.Subfield32.Whir.vanishingAt,map_prod,Scan.ph]
  exact prod_congr rfl fun v _ => by rw [map_add]; rfl
theorem gam_map (j:ℕ) :
    algebraMap K E2 (gam' j)=Scan.ph 4 (uK (2 ^ (4 + j))) * (Scan.ph 4 (uK (2 ^ 4)))⁻¹:=by
  rw [gam',Lvm6.Subfield32.Whir.normVanishingAt,map_mul,map_inv₀,van_map,van_map]; rfl
def eGp (j d:ℕ):EE := .mul (PH 4 (KK (4 + j)) d) (.lv 5)
theorem eGp_val {j d:ℕ} (hj:j < 4) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
    (hC:env 5=(Scan.ph 4 (uK (2 ^ 4)))⁻¹) :
    eok (eGp j d) d env venv xw hp∧eden (eGp j d) d env venv xw hp=algebraMap K E2 (gam' j):=by
  have h:=PH_val (i:=4) (by norm_num) (Z:=KK (4 + j)) (d:=d) (env:=env) (venv:=venv) (xw:=xw)
    (hp:=hp) (fun v _ => KK_ev (by omega))
  refine ⟨⟨h.1,trivial⟩,?_⟩
  simp only [eGp,eden]; rw [h.2,gam_map,← hC]
def eSP (k j:ℕ):EE:=schain (fun i => .ite (bitW (.var j) i) (.lv (15 + i)) (.cst 0 0)) k
theorem eSP_ev {k j v:ℕ} (hk:k≤4) (hv:v < 2 ^ 64) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word}
    {hp:ℕ→Word} (hj:venv j=toWord v) (hG : ∀ i < 4,env (15 + i)=algebraMap K E2 (gam' i)) :
    EV (eSP k j) env venv xw hp (algebraMap K E2 (spanPt k v)):=by
  have:=schain_ev (f:=fun i => .ite (bitW (.var j) i) (.lv (15 + i)) (.cst 0 0)) (env:=env) (venv:=venv)
    (xw:=xw) (hp:=hp) (g:=fun i => if v.testBit i then env (15 + i) else 0) k fun i hi => by
      have:=bit_ite_ev (.var j) (k:=i) (by lia) (env:=env) (venv:=venv) (xw:=xw) (hp:=hp) trivial
        (lv_ev (15 + i)) zero_ev
      simpa only [wden,hj,toNat_tw hv] using this
  rw [spanPt,map_sum]
  show EV (schain _ k) _ _ _ _ _
  convert this using 2 with i hi
  rw [apply_ite (algebraMap K E2),map_zero,hG i (by have:=mem_range.1 hi; lia)]
def ePk (k d:ℕ):EE :=
  .mul (.prod (2 ^ k) (.add (eMc 65) (eSP k d))) (.inv (.prod (2 ^ k) (.add (.lv (15 + k)) (eSP k (d + 1)))))
theorem ePk_val (M:Mem) {k d:ℕ} (hk:k < 4) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word}
    (hG : ∀ i < 4,env (15 + i)=algebraMap K E2 (gam' i)) :
    eok (ePk k d) d env venv xw (rd M)∧eden (ePk k d) d env venv xw (rd M)=Pk k (eM M 65):=by
  have h2:2 ^ k≤2 ^ 3:=Nat.pow_le_pow_right (by norm_num) (by lia)
  have hA : ∀ v < 2 ^ k,EV (.add (eMc 65) (eSP k d)) env (Function.update venv d (toWord v)) xw (rd M)
      (eM M 65 + algebraMap K E2 (spanPt k v)):=fun v hv =>
    add_ev (eMc_ev M (by norm_num)) (eSP_ev (by lia) (by lia) (upd_self _ _ _) hG)
  have hB : ∀ v < 2 ^ k,EV (.add (.lv (15 + k)) (eSP k (d + 1))) env (Function.update venv (d + 1) (toWord v))
      xw (rd M) (algebraMap K E2 (gam' k) + algebraMap K E2 (spanPt k v)):=fun v hv => by
    have:=add_ev (lv_ev (15 + k)) (eSP_ev (k:=k) (j:=d + 1) (v:=v) (by lia) (by lia) (upd_self venv _ _) hG)
      (env:=env) (xw:=xw) (hp:=rd M)
    rwa [hG k hk] at this
  refine ⟨⟨⟨by lia,fun v hv => (hA v hv _).1⟩,by lia,fun v hv => (hB v hv _).1⟩,?_⟩
  simp only [ePk,eden_mul,eden_prod,eden_inv,Pk,div_eq_mul_inv,map_prod,map_add]
  rw [prod_congr rfl fun v hv => (hA v (mem_range.1 hv) _).2,
    prod_congr rfl fun v hv => (hB v (mem_range.1 hv) _).2]
theorem letE_val {a b:EE} {d:ℕ} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} {va vb:E2}
    (ha:eok a d env venv xw hp∧eden a d env venv xw hp=va)
    (hb:eok b (d + 1) (Function.update env d va) venv xw hp∧eden b (d + 1) (Function.update env d va) venv xw hp=vb) :
    eok (.letE a b) d env venv xw hp∧eden (.letE a b) d env venv xw hp=vb:=by
  rw [eok_letE,eden_letE,ha.2]; exact ⟨⟨ha.1,hb.1⟩,hb.2⟩
theorem upd_ne {env:ℕ→E2} {a b:ℕ} (v:E2) (h:b≠a):Function.update env a v b=env b :=
  Function.update_of_ne h ..
section dec
variable (e:ℕ→E2)
theorem rs_len:(decBo e).rs.length=12:=by simp [decBo]
theorem rs_getD {i:ℕ} (hi:i < 12):(decBo e).rs.getD i 0=e (4 * i + 3):=by
  simp only [decBo]; rw [getD_ofFn _ hi]
theorem h_getD {c:ℕ} (hc:c < 16):(decBo e).h.getD c 0=e (48 + c):=by
  simp only [decBo]; rw [getD_ofFn _ hc]
theorem zeta_eq:(decBo e).ζ=e 65:=rfl
theorem V_getD {u:ℕ} (hu:u < 15):(decBo e).V.getD u 0=e (66 + u):=by
  simp only [decBo]
  rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hu),getD_ofFn _ hu]
theorem V_getD15:(decBo e).V.getD 15 0 =
    v15 (decBo e).rs (decBo e).h (List.ofFn fun u:Fin 15 ↦ e (66 + u)) (e 65):=by
  simp only [decBo]
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn])]
  simp
theorem eqAt4 {l:List E2} (hl:l.length=4) {f:ℕ→E2} (hf : ∀ i < 4,l.getD i 0=f i) (b:ℕ) :
    eqAt l b = ∏ i∈range 4,if b.testBit i then f i else 1 + f i:=by
  rw [eqAt,hl]
  exact prod_congr rfl fun i hi => by rw [hf i (mem_range.1 hi)]
theorem eqAt_lo (b:ℕ):eqAt ((decBo e).rs.take 4) b = ∏ i∈range 4,if b.testBit i then e (3 + 4 * i) else 1 + e (3 + 4 * i) :=
  eqAt4 (by rw [List.length_take,rs_len]; rfl) (fun i hi => by
    rw [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi,← List.getD_eq_getElem?_getD,rs_getD e (by lia)]
    congr 1; lia) b
theorem eqAt_hi (b:ℕ):eqAt (((decBo e).rs.drop 4).take 4) b =
    ∏ i∈range 4,if b.testBit i then e (19 + 4 * i) else 1 + e (19 + 4 * i) :=
  eqAt4 (by rw [List.length_take,List.length_drop,rs_len]; rfl) (fun i hi => by
    rw [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi,List.getElem?_drop,← List.getD_eq_getElem?_getD,
      rs_getD e (by lia)]
    congr 1; lia) b
theorem r58_eq:r58 (decBo e).rs = ∏ i∈range 4,e (19 + 4 * i):=by
  rw [r58,rs_getD e (by norm_num),rs_getD e (by norm_num),rs_getD e (by norm_num),rs_getD e (by norm_num)]
  simp [prod_range_succ]
end dec
def eEQ (b j:ℕ):EE:=pchain (fun i => .ite (bitW (.var j) i) (eMc (b + 4 * i)) (.add (.cst 1 0) (eMc (b + 4 * i)))) 4
theorem eEQ_ev (M:Mem) {b j v:ℕ} (hb:b < 2 ^ 30) (hv:v < 2 ^ 64) {env:ℕ→E2} {venv:ℕ→Word}
    {xw:Word} (hj:venv j=toWord v) :
    EV (eEQ b j) env venv xw (rd M) (∏ i∈range 4,if v.testBit i then eM M (b + 4 * i) else 1 + eM M (b + 4 * i)) :=
  pchain_ev 4 fun i hi => by
    have:=bit_ite_ev (.var j) (k:=i) (by lia) (env:=env) (venv:=venv) (xw:=xw) (hp:=rd M) trivial
      (eMc_ev M (k:=b + 4 * i) (by lia)) (add_ev one_ev (eMc_ev M (k:=b + 4 * i) (by lia)))
    simpa only [wden,hj,toNat_tw hv] using this
def eHAT:EE := .sum 16 (.mul (.cell (adr (Rep.bL2 + 96) 2 23)) (novB (.var 23) 19 4))
def eS15:EE := .sum 15 (.mul (eEQ 19 24) (.cell (adr (Rep.bL2 + 132) 2 24)))
def eR58:EE:=pchain (fun i => eMc (19 + 4 * i)) 4
def eV15b:EE := .mul (.add eHAT eS15) (.inv eR58)
theorem eV15b_val (M:Mem) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word}
    (hP : ∀ k < 4,env (19 + k)=Pk k (eM M 65)) :
    eok eV15b 23 env venv xw (rd M)∧eden eV15b 23 env venv xw (rd M)=(decBo (eM M)).V.getD 15 0:=by
  have hH : ∀ c < 16,EV (.mul (.cell (adr (Rep.bL2 + 96) 2 23)) (novB (.var 23) 19 4)) env
      (Function.update venv 23 (toWord c)) xw (rd M) (eM M (48 + c) * Xp c (eM M 65)):=fun c hc => by
    have h1:=cellE_ev M (b:=Rep.bL2 + 96) (j:=23) (k:=48) (v:=c) (env:=env) (xw:=xw) (upd_self venv _ _) (by lia) (by lia)
    have h2:=novB_ev (.var 23) 19 (n:=4) (by norm_num) (env:=env) (venv:=Function.update venv 23 (toWord c))
      (xw:=xw) (hp:=rd M) trivial
    simp only [wden,upd_self,toNat_tw (show c < 2 ^ 64 by lia)] at h2
    convert mul_ev h1 h2 using 2
    rw [Xp]; exact prod_congr rfl fun k hk => by rw [hP k (mem_range.1 hk)]
  have hS : ∀ u < 15,EV (.mul (eEQ 19 24) (.cell (adr (Rep.bL2 + 132) 2 24))) env
      (Function.update venv 24 (toWord u)) xw (rd M)
      (eqAt (((decBo (eM M)).rs.drop 4).take 4) u * (List.ofFn fun u:Fin 15 ↦ eM M (66 + u)).getD u 0):=fun u hu => by
    have h1:=eEQ_ev M (b:=19) (j:=24) (v:=u) (by norm_num) (by lia) (env:=env) (xw:=xw) (upd_self venv _ _)
    have h2:=cellE_ev M (b:=Rep.bL2 + 132) (j:=24) (k:=66) (v:=u) (env:=env) (xw:=xw) (upd_self venv _ _) (by lia) (by lia)
    rw [eqAt_hi,getD_ofFn _ hu]
    exact mul_ev h1 h2
  have hR:=pchain_ev (f:=fun i => eMc (19 + 4 * i)) (env:=env) (venv:=venv) (xw:=xw) (hp:=rd M)
    (g:=fun i => eM M (19 + 4 * i)) 4 fun i hi => eMc_ev M (by lia)
  refine ⟨⟨⟨⟨by norm_num,fun c hc => (hH c hc _).1⟩,by norm_num,fun u hu => (hS u hu _).1⟩,(hR _).1⟩,?_⟩
  rw [eV15b,eden_mul,eden_add,eden_inv,eHAT,eden_sum,eS15,eden_sum]
  rw [sum_congr rfl fun c hc => (hH c (mem_range.1 hc) _).2,sum_congr rfl fun u hu => (hS u (mem_range.1 hu) _).2,
    eR58,(hR _).2,V_getD15,v15,hAt,r58_eq,div_eq_mul_inv]
  have e1 : ∑ c∈range 16,(decBo (eM M)).h.getD c 0 * Xp c (eM M 65) =
      ∑ c∈range 16,eM M (48 + c) * Xp c (eM M 65) :=
    sum_congr rfl fun c hc => by rw [h_getD (eM M) (mem_range.1 hc)]
  rw [e1]
def eV15:EE := .letE (eGp 0 15) (.letE (eGp 1 16) (.letE (eGp 2 17) (.letE (eGp 3 18)
  (.letE (ePk 0 19) (.letE (ePk 1 20) (.letE (ePk 2 21) (.letE (ePk 3 22) eV15b)))))))
theorem eV15_val (M:Mem) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word}
    (hC:env 5=(Scan.ph 4 (uK (2 ^ 4)))⁻¹) :
    eok eV15 15 env venv xw (rd M)∧eden eV15 15 env venv xw (rd M)=(decBo (eM M)).V.getD 15 0:=by
  have g : ∀ j < 4,∀ (e:ℕ→E2) (d:ℕ),e 5=env 5 →
      eok (eGp j d) d e venv xw (rd M)∧eden (eGp j d) d e venv xw (rd M)=algebraMap K E2 (gam' j) :=
    fun j hj e d h5 => eGp_val hj (h5.trans hC)
  refine letE_val (g 0 (by norm_num) _ _ rfl) (letE_val (g 1 (by norm_num) _ _ (upd_ne _ (by norm_num)))
    (letE_val (g 2 (by norm_num) _ _ (by rw [upd_ne _ (by norm_num),upd_ne _ (by norm_num)]))
    (letE_val (g 3 (by norm_num) _ _ (by rw [upd_ne _ (by norm_num),upd_ne _ (by norm_num),upd_ne _ (by norm_num)]))
    (letE_val (ePk_val M (by norm_num) ?_) (letE_val (ePk_val M (by norm_num) ?_)
    (letE_val (ePk_val M (by norm_num) ?_) (letE_val (ePk_val M (by norm_num) ?_) (eV15b_val M ?_))))))))
  all_goals intro i hi; interval_cases i <;> simp [Function.update_apply]
end Lvm6.Whir.PQ.BLD.Scan.Dsl
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan.Dsl
open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Whir.PQ.BLD
                               def bitsOf (m:ℕ):Fin 4→Bool:=fun i => m.testBit i
theorem bitsOf_nat : ∀ m:Fin 16,LeanVM.Protocol.Whir.bitsToNat (bitsOf m)=m:=by decide
theorem bitsOf_lane : ∀ m:Fin 16,laneN (bitsOf m)=m:=by decide
theorem nat_bitsOf : ∀ u:Fin 4→Bool,bitsOf (LeanVM.Protocol.Whir.bitsToNat u)=u:=by decide
def laneEquiv:(Fin 4→Bool) ≃ Fin 16 where
  toFun u:=⟨LeanVM.Protocol.Whir.bitsToNat u,LeanVM.Protocol.Whir.bitsToNat_lt u⟩
  invFun m:=bitsOf m
  left_inv u:=nat_bitsOf u
  right_inv m:=Fin.ext (bitsOf_nat m)
theorem sum_lanes (f:(Fin (0 + 4)→Bool)→E2) : ∑ u,f u = ∑ m∈range 16,f (bitsOf m):=by
  rw [← Fin.sum_univ_eq_sum_range (fun m => f (bitsOf m))]
  exact Fintype.sum_equiv laneEquiv _ _ fun u => by
    show f u=f (bitsOf (LeanVM.Protocol.Whir.bitsToNat u)); rw [nat_bitsOf]
theorem pow_bits (α:E2) : ∀ m < 16,α ^ m = ∏ i∈range 4,if m.testBit i then α ^ (2 ^ i) else 1:=by
  intro m hm
  interval_cases m <;> simp +decide [prod_range_succ] <;> ring
theorem upd_eq {env:ℕ→E2} {a b:ℕ} (v:E2) (h:b=a):Function.update env a v b=v:=by
  subst h; exact Function.update_self ..
def Below (P:EE) (n:ℕ) (env:ℕ→E2) (venv:ℕ→Word) (xw:Word) (hp:ℕ→Word) (p:E2):Prop :=
  ∀ env' venv',(∀ k < n,env' k=env k)→(∀ k < n,venv' k=venv k)→EV P env' venv' xw hp p
theorem below_lv {j n:ℕ} (hj:j < n) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} :
    Below (.lv j) n env venv xw hp (env j):=fun env' _ he _ => by rw [← he j hj]; exact lv_ev j
                                             def eUN (j:ℕ):EE:=ukE (.var j) 4
                                                 def eZN (j:ℕ):EE := .add (.cst 0 1) (ukE (.var j) 4)
theorem omega_eq:(Lvm6.PQFields.omega:E2)=⟨wK 0,wK 1⟩:=rfl
theorem eUN_ev {j s:ℕ} (hs:s < 16) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
    (hj:venv j=toWord s):EV (eUN j) env venv xw hp (uK s):=by
  have:=ukE_ev (.var j) (env:=env) (venv:=venv) (xw:=xw) (hp:=hp) trivial (k:=4) (by norm_num)
  show EV (ukE (.var j) 4) _ _ _ _ _
  simpa only [wden,hj,toNat_tw (show s < 2 ^ 64 by omega),Nat.mod_eq_of_lt (show s < 2 ^ 4 by omega)] using this
theorem eZN_ev {j s:ℕ} (hs:s < 16) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
    (hj:venv j=toWord s):EV (eZN j) env venv xw hp (Scan.zN ⟨s,hs⟩):=by
  have:=add_ev (cst_ev 0 1) (eUN_ev hs hj) (env:=env) (xw:=xw) (hp:=hp)
  rwa [← omega_eq] at this
theorem below_UN {j n s:ℕ} (hj:j < n) (hs:s < 16) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word}
    {hp:ℕ→Word} (h:venv j=toWord s):Below (eUN j) n env venv xw hp (uK s) :=
  fun _ _ _ hv => eUN_ev hs ((hv j hj).trans h)
def ePW (i:ℕ) (P:EE) (d:ℕ):EE := .mul (PH i P d) (.lv (1 + i))
theorem ePW_val {i d:ℕ} (hi:i≤7) {P:EE} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
    {p:E2} (hC:env (1 + i)=(Scan.ph i (uK (2 ^ i)))⁻¹)
    (hP : ∀ v < 2 ^ i,EV P env (Function.update venv d (toWord v)) xw hp p) :
    eok (ePW i P d) d env venv xw hp∧eden (ePW i P d) d env venv xw hp=whE i p:=by
  have h:=PH_val hi hP
  exact ⟨⟨h.1,trivial⟩,by rw [ePW,eden_mul,h.2]; show _ * env (1 + i)=_; rw [hC,whE,div_eq_mul_inv]⟩
def eS1 (e b:ℕ):EE := .sum 16 (.mul (.cell (adr (Rep.bL2 + 324) 2 b)) (novB (.var b) e 4))
def eVu (b:ℕ):EE := .ite (.op .eq (.var b) (.lit (toWord 15))) (.lv 15) (.cell (adr (Rep.bL2 + 132) 2 b))
def eS2 (e b:ℕ):EE := .sum 16 (.mul (eVu b) (novB (.var b) e 4))
def ePE (P:EE) (e:ℕ):EE := .letE (ePW 0 P e) (.letE (ePW 1 P (e + 1)) (.letE (ePW 2 P (e + 2))
  (.letE (ePW 3 P (e + 3)) (.mul (eS1 e (e + 4)) (eS2 e (e + 5))))))
theorem gam_eq (e:ℕ→E2) {k:ℕ} (hk:k < 96):gv (decGam e) (⟨k,hk⟩:Fin (95 + 1))=e (82 + k):=by
  simp only [gv,decGam]; rw [getD_ofFn _ hk]
theorem eq_word {a b:ℕ} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) :
    XOp.eq.eval (toWord a) (toWord b)=0↔a≠b:=by
  simp only [XOp.eval]
  constructor
  · intro h e; subst e; simp at h
  · intro h; rw [if_neg]; intro e; exact h (by rw [← toNat_tw ha,← toNat_tw hb,e])
theorem novB4_ev {e b u:ℕ} (hu:u < 16) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} {p:E2}
    (hb:venv b=toWord u) (hW : ∀ i < 4,env (e + i)=whE i p) :
    EV (novB (.var b) e 4) env venv xw hp (Scan.novE 4 u p):=by
  have:=novB_ev (.var b) e (n:=4) (by norm_num) (env:=env) (venv:=venv) (xw:=xw) (hp:=hp) trivial
  simp only [wden,hb,toNat_tw (show u < 2 ^ 64 by lia)] at this
  convert this using 1
  exact prod_congr rfl fun i hi => by rw [hW i (mem_range.1 hi)]
theorem sumFin16 (f:ℕ→E2) : ∑ u:Fin 16,f u = ∑ u∈range 16,f u:=Fin.sum_univ_eq_sum_range f 16
theorem eVu_ev (M:Mem) {b u:ℕ} (hu:u < 16) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word}
    (hb:venv b=toWord u) (hV:env 15=(decBo (eM M)).V.getD 15 0) :
    EV (eVu b) env venv xw (rd M) ((decBo (eM M)).V.getD u 0):=by
  have h1:=cellE_ev M (b:=Rep.bL2 + 132) (j:=b) (k:=66) (v:=u) (env:=env) (xw:=xw) hb (by lia) (by lia)
  have:=ite_ev (c := .op .eq (.var b) (.lit (toWord 15))) (env:=env) (venv:=venv) (xw:=xw) (hp:=rd M)
    ⟨trivial,trivial⟩ (lv_ev 15) h1
  simp only [wden,hb] at this
  by_cases h:u=15
  · subst h; rw [if_neg (by simp [XOp.eval])] at this; rwa [← hV]
  · rw [if_pos ((eq_word (by lia) (by norm_num)).2 h)] at this; rwa [V_getD _ (by lia)]
theorem eS12_val (M:Mem) {e:ℕ} (he:16≤e) (he':e≤30) {env:ℕ→E2} {venv:ℕ→Word}
    {xw:Word} {p:E2} (hW : ∀ i < 4,env (e + i)=whE i p) (hV:env 15=(decBo (eM M)).V.getD 15 0) :
    eok (.mul (eS1 e (e + 4)) (eS2 e (e + 5))) (e + 4) env venv xw (rd M) ∧
      eden (.mul (eS1 e (e + 4)) (eS2 e (e + 5))) (e + 4) env venv xw (rd M) =
        pE (gv (decGam (eM M))) (decBo (eM M)) p:=by
  have h1 : ∀ u < 16,EV (.mul (.cell (adr (Rep.bL2 + 324) 2 (e + 4))) (novB (.var (e + 4)) e 4)) env
      (Function.update venv (e + 4) (toWord u)) xw (rd M) (eM M (162 + u) * Scan.novE 4 u p):=fun u hu =>
    mul_ev (cellE_ev M (b:=Rep.bL2 + 324) (k:=162) (upd_self venv _ _) (by lia) (by lia))
      (novB4_ev hu (upd_self venv _ _) hW)
  have h2 : ∀ u < 16,EV (.mul (eVu (e + 5)) (novB (.var (e + 5)) e 4)) env
      (Function.update venv (e + 5) (toWord u)) xw (rd M) ((decBo (eM M)).V.getD u 0 * Scan.novE 4 u p) :=
    fun u hu => mul_ev (eVu_ev M hu (upd_self venv _ _) hV) (novB4_ev hu (upd_self venv _ _) hW)
  refine ⟨⟨⟨by norm_num,fun u hu => (h1 u hu _).1⟩,by norm_num,fun u hu => (h2 u hu _).1⟩,?_⟩
  rw [eden_mul,eS1,eden_sum,eS2,eden_sum,sum_congr rfl fun u hu => (h1 u (mem_range.1 hu) _).2,
    sum_congr rfl fun u hu => (h2 u (mem_range.1 hu) _).2,pE]
  have a1 : ∑ u:Fin 16,gv (decGam (eM M)) (⟨80 + ↑u,by lia⟩:Fin (95 + 1)) * Scan.novE 4 (↑u) p =
      ∑ u∈range 16,eM M (162 + u) * Scan.novE 4 u p:=by
    rw [← sumFin16 (fun u => eM M (162 + u) * Scan.novE 4 u p)]
    exact sum_congr rfl fun u _ => by rw [gam_eq (eM M) (k:=80 + (u:ℕ)) (by lia),show 82 + (80 + (u:ℕ))=162 + u by lia]
  rw [a1,sumFin16 (fun u => (decBo (eM M)).V.getD u 0 * Scan.novE 4 u p)]
theorem ePE_val (M:Mem) {P:EE} {e:ℕ} (he:16≤e) (he':e≤30) {env:ℕ→E2} {venv:ℕ→Word}
    {xw:Word} {p:E2} (hC : ∀ i < 4,env (1 + i)=(Scan.ph i (uK (2 ^ i)))⁻¹)
    (hV:env 15=(decBo (eM M)).V.getD 15 0) (hP:Below P e env venv xw (rd M) p) :
    eok (ePE P e) e env venv xw (rd M) ∧
      eden (ePE P e) e env venv xw (rd M)=pE (gv (decGam (eM M))) (decBo (eM M)) p:=by
  have hp' : ∀ (env':ℕ→E2) (d:ℕ),e≤d→(∀ k < e,env' k=env k) → ∀ v,
      EV P env' (Function.update venv d (toWord v)) xw (rd M) p :=
    fun env' d hd h v => hP env' _ h (fun k hk => Function.update_of_ne (by lia) ..)
  refine letE_val (ePW_val (by norm_num) (hC 0 (by norm_num)) fun v _ => hp' _ _ le_rfl (fun _ _ => rfl) v) ?_
  refine letE_val (ePW_val (by norm_num) (by rw [upd_ne _ (by lia)]; exact hC 1 (by norm_num))
    fun v _ => hp' _ _ (by lia) (fun k hk => upd_ne _ (by lia)) v) ?_
  refine letE_val (ePW_val (by norm_num) (by rw [upd_ne _ (by lia),upd_ne _ (by lia)]; exact hC 2 (by norm_num))
    fun v _ => hp' _ _ (by lia) (fun k hk => by rw [upd_ne _ (by lia),upd_ne _ (by lia)]) v) ?_
  refine letE_val (ePW_val (by norm_num)
    (by rw [upd_ne _ (by lia),upd_ne _ (by lia),upd_ne _ (by lia)]; exact hC 3 (by norm_num))
    fun v _ => hp' _ _ (by lia) (fun k hk => by rw [upd_ne _ (by lia),upd_ne _ (by lia),upd_ne _ (by lia)]) v) ?_
  refine eS12_val M he he' (fun i hi => ?_) ?_
  · obtain rfl | rfl | rfl | rfl:i=0∨i=1∨i=2∨i=3:=by lia
    · rw [upd_ne _ (by lia),upd_ne _ (by lia),upd_ne _ (by lia),upd_eq _ (by lia)]
    · rw [upd_ne _ (by lia),upd_ne _ (by lia),upd_eq _ (by lia)]
    · rw [upd_ne _ (by lia),upd_eq _ (by lia)]
    · rw [upd_eq _ (by lia)]
  · rw [upd_ne _ (by lia),upd_ne _ (by lia),upd_ne _ (by lia),upd_ne _ (by lia)]; exact hV
theorem prod_erase_ite (g:ℕ→E2) {r:ℕ} (hr:r < 16) :
    ∏ s∈univ.erase (⟨r,hr⟩:Fin 16),g s = ∏ s∈range 16,if s=r then 1 else g s:=by
  rw [← Fin.prod_univ_eq_prod_range (fun s => if s=r then 1 else g s) 16,
    ← Finset.mul_prod_erase univ (fun s:Fin 16 => if (s:ℕ)=r then 1 else g s) (mem_univ ⟨r,hr⟩),
    if_pos rfl,one_mul]
  exact prod_congr rfl fun s hs => (if_neg fun h => (mem_erase.1 hs).1 (Fin.ext h)).symm
theorem lag_range (f:ℕ→E2) {r:ℕ} (hr:r < 16) (x:E2) :
    Scan.lag (fun s:Fin 16 => f s) ⟨r,hr⟩ x =
      (∏ s∈range 16,if s=r then 1 else (x + f s)) * (∏ s∈range 16,if s=r then 1 else (f r + f s))⁻¹:=by
  rw [Scan.lag]
  simp only [CharTwo.sub_eq_add,div_eq_mul_inv]
  rw [prod_mul_distrib,prod_inv_distrib,prod_erase_ite (fun s => x + f s) hr,
    prod_erase_ite (fun s => f r + f s) hr]
def eLAG (X:EE) (N:ℕ→EE) (jr d:ℕ):EE :=
  .mul (.prod 16 (.ite (.op .eq (.var d) (.var jr)) (.cst 1 0) (.add X (N d))))
    (.inv (.prod 16 (.ite (.op .eq (.var (d + 1)) (.var jr)) (.cst 1 0) (.add (N jr) (N (d + 1))))))
theorem eq_ite_ev {a b:ℕ} (ha:a < 16) (hb:b < 16) {A B:WE} {e1 e2:EE} {env:ℕ→E2} {venv:ℕ→Word}
    {xw:Word} {hp:ℕ→Word} {v1 v2:E2} (hA:wden venv xw hp A=toWord a) (hB:wden venv xw hp B=toWord b)
    (oA:wok venv xw hp A) (oB:wok venv xw hp B) (h1:EV e1 env venv xw hp v1) (h2:EV e2 env venv xw hp v2) :
    EV (.ite (.op .eq A B) e1 e2) env venv xw hp (if a=b then v1 else v2):=by
  have:=ite_ev (c := .op .eq A B) ⟨oA,oB⟩ h1 h2
  simp only [wden,hA,hB] at this
  by_cases h:a=b
  · rw [if_pos h]; rwa [if_neg (by rw [eq_word (by lia) (by lia)]; exact not_not.2 h)] at this
  · rw [if_neg h]; rwa [if_pos ((eq_word (by lia) (by lia)).2 h)] at this
theorem eLAG_val {X:EE} {N:ℕ→EE} {jr d r:ℕ} (hr:r < 16) (hjr:jr < d) {env:ℕ→E2}
    {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word} {x:E2} {f:ℕ→E2}
    (hX : ∀ venv',EV X env venv' xw hp x)
    (hN : ∀ j s venv',s < 16→venv' j=toWord s→EV (N j) env venv' xw hp (f s))
    (hv:venv jr=toWord r) :
    eok (eLAG X N jr d) d env venv xw hp ∧
      eden (eLAG X N jr d) d env venv xw hp=Scan.lag (fun s:Fin 16 => f s) ⟨r,hr⟩ x:=by
  have k1 : ∀ s < 16,EV (.ite (.op .eq (.var d) (.var jr)) (.cst 1 0) (.add X (N d))) env
      (Function.update venv d (toWord s)) xw hp (if s=r then 1 else x + f s):=fun s hs =>
    eq_ite_ev hs hr (upd_self venv _ _) (by simp only [wden]; rw [Function.update_of_ne (by lia),hv]) trivial
      trivial one_ev (add_ev (hX _) (hN d s _ hs (upd_self venv _ _)))
  have k2 : ∀ s < 16,EV (.ite (.op .eq (.var (d + 1)) (.var jr)) (.cst 1 0) (.add (N jr) (N (d + 1)))) env
      (Function.update venv (d + 1) (toWord s)) xw hp (if s=r then 1 else f r + f s):=fun s hs =>
    eq_ite_ev hs hr (upd_self venv _ _) (by simp only [wden]; rw [Function.update_of_ne (by lia),hv]) trivial
      trivial one_ev (add_ev (hN jr r _ hr (by rw [Function.update_of_ne (by lia),hv]))
        (hN (d + 1) s _ hs (upd_self venv _ _)))
  refine ⟨⟨⟨by norm_num,fun s hs => (k1 s hs _).1⟩,by norm_num,fun s hs => (k2 s hs _).1⟩,?_⟩
  rw [eLAG,eden_mul,eden_prod,eden_inv,eden_prod,prod_congr rfl fun s hs => (k1 s (mem_range.1 hs) _).2,
    prod_congr rfl fun s hs => (k2 s (mem_range.1 hs) _).2,lag_range f hr x]
end Lvm6.Whir.PQ.BLD.Scan.Dsl
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan.Dsl
open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Whir.PQ.BLD
section vals
variable {d:ℕ} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
theorem ev_val {e:EE} {v:E2} (h:EV e env venv xw hp v):eok e d env venv xw hp∧eden e d env venv xw hp=v:=h d
theorem mul_val {a b:EE} {va vb:E2} (ha:eok a d env venv xw hp∧eden a d env venv xw hp=va)
    (hb:eok b (d + 1) env venv xw hp∧eden b (d + 1) env venv xw hp=vb) :
    eok (.mul a b) d env venv xw hp∧eden (.mul a b) d env venv xw hp=va * vb :=
  ⟨⟨ha.1,hb.1⟩,by rw [eden_mul,ha.2,hb.2]⟩
theorem add_val {a b:EE} {va vb:E2} (ha:eok a d env venv xw hp∧eden a d env venv xw hp=va)
    (hb:eok b (d + 1) env venv xw hp∧eden b (d + 1) env venv xw hp=vb) :
    eok (.add a b) d env venv xw hp∧eden (.add a b) d env venv xw hp=va + vb :=
  ⟨⟨ha.1,hb.1⟩,by rw [eden_add,ha.2,hb.2]⟩
theorem inv_val {a:EE} {va:E2} (ha:eok a d env venv xw hp∧eden a d env venv xw hp=va) :
    eok (.inv a) d env venv xw hp∧eden (.inv a) d env venv xw hp=va⁻¹:=⟨ha.1,by rw [eden_inv,ha.2]⟩
theorem sumF_val {n:ℕ} (hn:n < 2 ^ 64) {e:EE} {g:Fin n→E2}
    (h : ∀ v:Fin n,eok e (d + 1) env (Function.update venv d (toWord v)) xw hp ∧
      eden e (d + 1) env (Function.update venv d (toWord v)) xw hp=g v) :
    eok (.sum n e) d env venv xw hp∧eden (.sum n e) d env venv xw hp = ∑ v,g v :=
  ⟨⟨hn,fun v hv => (h ⟨v,hv⟩).1⟩,by rw [eden_sum,Finset.sum_range]; exact sum_congr rfl fun v _ => (h v).2⟩
end vals
structure TopEnv (M:Mem) (x:ℕ) (env:ℕ→E2):Prop where
  C : ∀ i < 5,env (1 + i)=(Scan.ph i (uK (2 ^ i)))⁻¹
  Y:env 6=uK x
  W : ∀ i < 8,env (7 + i)=whE i (uK x)
  V:env 15=(decBo (eM M)).V.getD 15 0
theorem TopEnv.upd {M:Mem} {x:ℕ} {env:ℕ→E2} (h:TopEnv M x env) {d:ℕ} (hd:16≤d) (v:E2) :
    TopEnv M x (Function.update env d v) :=
  ⟨fun i hi => by rw [upd_ne _ (by lia)]; exact h.C i hi,by rw [upd_ne _ (by lia)]; exact h.Y,
    fun i hi => by rw [upd_ne _ (by lia)]; exact h.W i hi,by rw [upd_ne _ (by lia)]; exact h.V⟩
                   def eZP (d:ℕ):EE := .mul (PH 4 (KK 4) d) (eMc 65)
theorem cE_eq:cE=Scan.ph 4 (uK (2 ^ 4)):=by rw [cE]; exact Scan.cB_ph (by norm_num)
theorem eZP_val (M:Mem) {d:ℕ} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} :
    eok (eZP d) d env venv xw (rd M)∧eden (eZP d) d env venv xw (rd M)=zeta' (decBo (eM M)):=by
  have h:=mul_val (PH_val (i:=4) (d:=d) (env:=env) (venv:=venv) (xw:=xw) (hp:=rd M) (by norm_num)
    fun v _ => KK_ev (i:=4) (by norm_num)) (ev_val (eMc_ev M (k:=65) (by norm_num)))
  exact ⟨h.1,h.2.trans (by rw [zeta',cE_eq]; rfl)⟩
def eAr:EE := .sum 16 (.mul (ePE (eUN 20) 21) (eLAG (.lv 19) eUN 20 22))
def eWNE:EE := .letE (eZN 18) (.letE eAr (.add (.lv 20)
  (.mul (.mul (eZP 22) (.add (ePE (.lv 19) 23) (.lv 20))) (.inv (PH 4 (.lv 19) 23)))))
theorem eWNE_val (M:Mem) {x:ℕ} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} (hT:TopEnv M x env)
    (r:Fin 16) (hr:venv 18=toWord r) :
    eok eWNE 19 env venv xw (rd M)∧eden eWNE 19 env venv xw (rd M) =
      wNE (gv (decGam (eM M))) (decBo (eM M)) r:=by
  set γ:=gv (decGam (eM M))
  set bo:=decBo (eM M)
  set z:=Scan.zN r
  set a := ∑ s,pE γ bo (Scan.uN s) * Scan.lag Scan.uN s z
  have hz:EV (eZN 18) env venv xw (rd M) z:=eZN_ev r.isLt hr
  have T1:=hT.upd (d:=19) (by norm_num) z
  have hA:eok eAr 20 (Function.update env 19 z) venv xw (rd M) ∧
      eden eAr 20 (Function.update env 19 z) venv xw (rd M)=a:=by
    refine sumF_val (by norm_num) fun s => mul_val ?_ ?_
    · exact ePE_val M (by norm_num) (by norm_num) (fun i hi => T1.C i (by lia)) T1.V
        (below_UN (s:=s) (by norm_num) s.isLt (upd_self venv _ _))
    · have hX : ∀ venv',EV (.lv 19) (Function.update env 19 z) venv' xw (rd M) z:=fun venv' => by
        have:=lv_ev 19 (env:=Function.update env 19 z) (venv:=venv') (xw:=xw) (hp:=rd M)
        rwa [Function.update_self] at this
      have:=eLAG_val (X := .lv 19) (N:=eUN) (jr:=20) (d:=22) (r:=s) s.isLt (by norm_num)
        (env:=Function.update env 19 z) (venv:=Function.update venv 20 (toWord s)) (xw:=xw) (hp:=rd M)
        (x:=z) (f:=uK) hX (fun j s' venv' hs' hj => eUN_ev hs' hj) (upd_self venv _ _)
      exact this
  have T2:=T1.upd (d:=20) (by norm_num) a
  set env2:=Function.update (Function.update env 19 z) 20 a
  have e19:env2 19=z:=by
    show Function.update (Function.update env 19 z) 20 a 19=z
    rw [upd_ne _ (by norm_num),Function.update_self]
  have e20:env2 20=a:=Function.update_self ..
  refine letE_val (ev_val hz) (letE_val hA ?_)
  have hB:Below (.lv 19) 23 env2 venv xw (rd M) z:=by
    have:=below_lv (j:=19) (n:=23) (by norm_num) (env:=env2) (venv:=venv) (xw:=xw) (hp:=rd M)
    rwa [e19] at this
  have hPE:=ePE_val M (P := .lv 19) (e:=23) (by norm_num) (by norm_num) (env:=env2) (venv:=venv) (xw:=xw)
    (fun i hi => T2.C i (by lia)) T2.V hB
  have hPH:=PH_val (i:=4) (by norm_num) (Z := .lv 19) (d:=23) (env:=env2) (venv:=venv) (xw:=xw)
    (hp:=rd M) (z:=z) fun v _ => by rw [← e19]; exact lv_ev 19
  have:=add_val (ev_val (d:=21) (lv_ev 20 (env:=env2) (venv:=venv) (xw:=xw) (hp:=rd M)))
    (mul_val (mul_val (eZP_val M) (add_val hPE (ev_val (lv_ev 20)))) (inv_val hPH))
  refine ⟨this.1,this.2.trans ?_⟩
  rw [e20,wNE,CharTwo.sub_eq_add,div_eq_mul_inv,mul_assoc]
def eG (j:ℕ):EE := .cell (.op .add (.op .add (.lit (toWord (XGB.wB6 2))) (.op .mul (.lit (toWord 32)) .col))
  (.op .mul (.lit (toWord 2)) (.var j)))
theorem wB_eq:XGB.wB6 2=2617245696:=by decide
theorem eG_ev (M:Mem) {j m x:ℕ} (hm:m < 16) (hx:x < 2 ^ 22) {env:ℕ→E2} {venv:ℕ→Word}
    (hj:venv j=toWord m):EV (eG j) env venv (toWord x) (rd M) (gM M x (bitsOf m)):=by
  have:=cell_ev (A := .op .add (.op .add (.lit (toWord (XGB.wB6 2))) (.op .mul (.lit (toWord 32)) .col))
    (.op .mul (.lit (toWord 2)) (.var j))) (env:=env) (venv:=venv) (xw:=toWord x) (hp:=rd M)
    (n:=XGB.wB6 2 + 32 * x + 2 * m) ⟨⟨trivial,trivial,trivial⟩,trivial,trivial⟩
    (by simp only [wden,hj,tw_mul,tw_add]) (by rw [wB_eq]; unfold regs; lia) (by rw [wB_eq]; lia)
  have e:gM M x (bitsOf m)=hpE (rd M) (XGB.wB6 2 + 32 * x + 2 * m):=by
    show rdE2 M _=rdE2 M _
    rw [bitsOf_nat ⟨m,hm⟩]; congr 1; ring
  rw [e]; exact this
def eQS:EE := .sum 16 (.mul (.cell (adr (Rep.bL2 + 324) 2 17)) (novB (.var 17) 7 4))
theorem eQS_val (M:Mem) {x:ℕ} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} (hT:TopEnv M x env) :
    eok eQS 17 env venv xw (rd M)∧eden eQS 17 env venv xw (rd M) =
      ∑ u:Fin 16,gv (decGam (eM M)) (⟨80 + ↑u,by lia⟩:Fin (95 + 1)) * Scan.novE 4 u (uK x):=by
  refine sumF_val (by norm_num) fun u => ?_
  have:=mul_val (d:=18) (ev_val (cellE_ev M (b:=Rep.bL2 + 324) (j:=17) (k:=162) (v:=u) (env:=env)
    (xw:=xw) (upd_self venv _ _) (by lia) (by lia)))
    (ev_val (novB4_ev (e:=7) (b:=17) u.isLt (upd_self venv _ _) (env:=env) (xw:=xw) (hp:=rd M)
      fun i hi => hT.W i (by lia)))
  refine ⟨this.1,this.2.trans ?_⟩
  rw [gam_eq (eM M) (k:=80 + (u:ℕ)) (by lia),show 82 + (80 + (u:ℕ))=162 + u by lia]
def eLR:EE := .sum 16 (.mul (eEQ 3 18) (eG 18))
theorem eLR_val (M:Mem) {x:ℕ} (hx:x < 2 ^ 22) {env:ℕ→E2} {venv:ℕ→Word} :
    eok eLR 18 env venv (toWord x) (rd M)∧eden eLR 18 env venv (toWord x) (rd M) =
      LrE (decBo (eM M)) (gM M x):=by
  have h:=sumF_val (d:=18) (env:=env) (venv:=venv) (xw:=toWord x) (hp:=rd M) (n:=16) (by norm_num)
    (e := .mul (eEQ 3 18) (eG 18)) (g:=fun m => eqAt ((decBo (eM M)).rs.take 4) m * gM M x (bitsOf m))
    fun m => by
      have:=mul_val (d:=19) (ev_val (eEQ_ev M (b:=3) (j:=18) (v:=m) (by norm_num) (by lia)
        (env:=env) (xw:=toWord x) (upd_self venv _ _))) (ev_val (eG_ev M m.isLt hx (upd_self venv _ _)))
      refine ⟨this.1,this.2.trans ?_⟩
      rw [eqAt_lo]
  refine ⟨h.1,h.2.trans ?_⟩
  rw [LrE,sum_lanes,Finset.sum_range]
  exact sum_congr rfl fun m _ => by rw [bitsOf_lane m]
def eWS:EE := .sum 16 (.mul eWNE (eLAG (.lv 6) eZN 18 20))
theorem eWS_val (M:Mem) {x:ℕ} {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} (hT:TopEnv M x env) :
    eok eWS 18 env venv xw (rd M)∧eden eWS 18 env venv xw (rd M) =
      ∑ r,wNE (gv (decGam (eM M))) (decBo (eM M)) r * Scan.lag Scan.zN r (uK x):=by
  refine sumF_val (by norm_num) fun r => mul_val (eWNE_val M hT r (upd_self venv _ _)) ?_
  have hX : ∀ venv',EV (.lv 6) env venv' xw (rd M) (uK x):=fun venv' => by rw [← hT.Y]; exact lv_ev 6
  exact eLAG_val (X := .lv 6) (N:=eZN) (jr:=18) (d:=20) (r:=r) r.isLt (by norm_num)
    (f:=fun s => Lvm6.PQFields.omega + uK s) hX (fun j s venv' hs hj => eZN_ev hs hj) (upd_self venv _ _)
def eSEt:EE := .letE (.cell (adr (Rep.bS + 2) 4 16)) (.letE (.mul (.lv 17) (.lv 17)) (.letE (.mul (.lv 18) (.lv 18))
  (.letE (.mul (.lv 19) (.lv 19)) (.sum 16 (.mul (novB (.var 21) 17 4) (eG 21))))))
theorem eSEt_val (M:Mem) {x:ℕ} (hx:x < 2 ^ 22) {env:ℕ→E2} {venv:ℕ→Word} (t:Fin 80)
    (ht:venv 16=toWord t) :
    eok eSEt 17 env venv (toWord x) (rd M)∧eden eSEt 17 env venv (toWord x) (rd M) =
      SE (gM M x) (alC (sM M) t):=by
  set α:=alC (sM M) t
  have hα:EV (.cell (adr (Rep.bS + 2) 4 16)) env venv (toWord x) (rd M) α:=by
    have:=cellA_ev (b:=Rep.bS + 2) (k:=4) (j:=16) (v:=t) (env:=env) (xw:=toWord x) (hp:=rd M) ht
      (by unfold Rep.bS regs; lia) (by unfold Rep.bS; lia)
    convert this using 1
    show rdE2 M _=rdE2 M _
    congr 1; simp only [ixa]; ring
  have hP : ∀ i < 4,Function.update (Function.update (Function.update (Function.update env 17 α) 18 (α * α)) 19
      (α * α * (α * α))) 20 (α * α * (α * α) * (α * α * (α * α))) (17 + i)=α ^ (2 ^ i):=fun i hi => by
    obtain rfl | rfl | rfl | rfl:i=0∨i=1∨i=2∨i=3:=by lia
    · rw [upd_ne _ (by norm_num),upd_ne _ (by norm_num),upd_ne _ (by norm_num),upd_eq _ (by norm_num)]; ring
    · rw [upd_ne _ (by norm_num),upd_ne _ (by norm_num),upd_eq _ (by norm_num)]; ring
    · rw [upd_ne _ (by norm_num),upd_eq _ (by norm_num)]; ring
    · rw [upd_eq _ (by norm_num)]; ring
  have hS:=sumF_val (d:=21) (env:=Function.update (Function.update (Function.update (Function.update env 17 α)
      18 (α * α)) 19 (α * α * (α * α))) 20 (α * α * (α * α) * (α * α * (α * α)))) (venv:=venv)
      (xw:=toWord x) (hp:=rd M) (n:=16) (by norm_num)
      (e := .mul (novB (.var 21) 17 4) (eG 21)) (g:=fun m => α ^ (m:ℕ) * gM M x (bitsOf m)) fun m => by
    have h1:=novB_ev (.var 21) 17 (n:=4) (by norm_num) (env:=Function.update (Function.update
      (Function.update (Function.update env 17 α) 18 (α * α)) 19 (α * α * (α * α))) 20
      (α * α * (α * α) * (α * α * (α * α))))
      (venv:=Function.update venv 21 (toWord m)) (xw:=toWord x) (hp:=rd M) trivial
    simp only [wden,upd_self,toNat_tw (show (m:ℕ) < 2 ^ 64 by lia)] at h1
    have:=mul_val (d:=22) (ev_val h1) (ev_val (eG_ev M m.isLt hx (upd_self venv _ _)))
    refine ⟨this.1,this.2.trans ?_⟩
    rw [pow_bits α m m.isLt]
    exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hP i (mem_range.1 hi)])
  have hS' : ∑ m:Fin 16,α ^ (m:ℕ) * gM M x (bitsOf m)=SE (gM M x) α:=by
    rw [SE,sum_lanes,Finset.sum_range]
    exact sum_congr rfl fun m _ => by rw [bitsOf_lane m]
  have s1:eok (.mul (.lv 17) (.lv 17)) 18 (Function.update env 17 α) venv (toWord x) (rd M) ∧
      eden (.mul (.lv 17) (.lv 17)) 18 (Function.update env 17 α) venv (toWord x) (rd M)=α * α:=by
    refine ⟨⟨trivial,trivial⟩,?_⟩
    rw [eden_mul]; show Function.update env 17 α 17 * Function.update env 17 α 17=_
    rw [Function.update_self]
  have s2:eok (.mul (.lv 18) (.lv 18)) 19 (Function.update (Function.update env 17 α) 18 (α * α)) venv (toWord x)
      (rd M)∧eden (.mul (.lv 18) (.lv 18)) 19 (Function.update (Function.update env 17 α) 18 (α * α)) venv
      (toWord x) (rd M)=α * α * (α * α):=by
    refine ⟨⟨trivial,trivial⟩,?_⟩
    rw [eden_mul]; show Function.update (Function.update env 17 α) 18 (α * α) 18 *
      Function.update (Function.update env 17 α) 18 (α * α) 18=_
    rw [Function.update_self]
  have s3:eok (.mul (.lv 19) (.lv 19)) 20 (Function.update (Function.update (Function.update env 17 α) 18 (α * α))
      19 (α * α * (α * α))) venv (toWord x) (rd M)∧eden (.mul (.lv 19) (.lv 19)) 20 (Function.update
      (Function.update (Function.update env 17 α) 18 (α * α)) 19 (α * α * (α * α))) venv (toWord x) (rd M) =
      α * α * (α * α) * (α * α * (α * α)):=by
    refine ⟨⟨trivial,trivial⟩,?_⟩
    rw [eden_mul]; show Function.update (Function.update (Function.update env 17 α) 18 (α * α)) 19 (α * α * (α * α)) 19 *
      Function.update (Function.update (Function.update env 17 α) 18 (α * α)) 19 (α * α * (α * α)) 19=_
    rw [Function.update_self]
  exact letE_val (ev_val hα) (letE_val s1 (letE_val s2 (letE_val s3 ⟨hS.1,hS.2.trans hS'⟩)))
theorem wK_ne_zero {w:Word}:wK w≠0↔w≠0 :=
  ⟨fun h e => h (by rw [e]; rfl),fun h e => h (Scan.wK_inj (e.trans rfl))⟩
def eXI:EE := .ite (.ld (adr (Rep.bS + 1) 4 16)) (.cell (adr Rep.bS 4 16)) (.cst 0 1)
theorem eXI_ev (M:Mem) {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} (t:Fin 80)
    (ht:venv 16=toWord t):EV eXI env venv xw (rd M) (xiC (sM M) t):=by
  have hc:=cellA_ev (b:=Rep.bS) (k:=4) (j:=16) (v:=t) (env:=env) (xw:=xw) (hp:=rd M) ht
    (by unfold Rep.bS regs; lia) (by unfold Rep.bS; lia)
  have hA:(wden venv xw (rd M) (adr (Rep.bS + 1) 4 16)).toNat=Rep.bS + 1 + 4 * t:=by
    rw [adr_val xw _ ht,toNat_tw (by unfold Rep.bS; lia)]
  have:=ite_ev (c := .ld (adr (Rep.bS + 1) 4 16)) (env:=env) (venv:=venv) (xw:=xw) (hp:=rd M)
    ⟨⟨trivial,trivial,trivial⟩,by rw [hA]; unfold Rep.bS regs; lia⟩ hc (cst_ev 0 1)
  simp only [wden,hA] at this
  have e:sM M (ixi t)=hpE (rd M) (Rep.bS + 4 * t):=by
    show rdE2 M _=rdE2 M _; congr 1; simp only [ixi]; ring
  have e2:(sM M (ixi t)).im=wK (rd M (Rep.bS + 1 + 4 * t)):=by rw [e]; show wK _=_; congr 2; lia
  rw [xiC,e2,e]
  by_cases h:rd M (Rep.bS + 1 + 4 * t)=0
  · rw [if_pos h] at this; rw [if_neg (by rw [h]; exact not_not.2 rfl)]; exact this
  · rw [if_neg h] at this; rw [if_pos (wK_ne_zero.2 h)]; exact this
def eA:EE := .sum 80 (.mul (.mul (.add eSEt (.cell (adr Rep.bV 2 16))) (.inv (.add (.lv 6) eXI)))
  (.cell (adr (Rep.bL2 + 164) 2 16)))
theorem eA_val (M:Mem) {x:ℕ} (hx:x < 2 ^ 22) {env:ℕ→E2} {venv:ℕ→Word} (hT:TopEnv M x env) :
    eok eA 16 env venv (toWord x) (rd M)∧eden eA 16 env venv (toWord x) (rd M) =
      ∑ t:Fin 80,gv (decGam (eM M)) (⟨t,by lia⟩:Fin (95 + 1)) *
        (SE (gM M x) (alC (sM M) t) + (vM M).getD t 0) / (uK x + xiC (sM M) t):=by
  refine sumF_val (by norm_num) fun t => ?_
  have hv:EV (.cell (adr Rep.bV 2 16)) env (Function.update venv 16 (toWord t)) (toWord x) (rd M)
      ((vM M).getD t 0):=by
    have:=cellA_ev (b:=Rep.bV) (k:=2) (j:=16) (v:=t) (env:=env) (xw:=toWord x) (hp:=rd M)
      (upd_self venv _ _) (by unfold Rep.bV regs; lia) (by unfold Rep.bV; lia)
    rwa [show (vM M).getD t 0=hpE (rd M) (Rep.bV + 2 * t) from by rw [vM,getD_ofFn _ t.isLt]; rfl]
  have hy:EV (.lv 6) env (Function.update venv 16 (toWord t)) (toWord x) (rd M) (uK x):=by
    rw [← hT.Y]; exact lv_ev 6
  have:=mul_val (d:=17) (mul_val (add_val (eSEt_val M hx t (upd_self venv _ _)) (ev_val hv))
    (inv_val (ev_val (add_ev hy (eXI_ev M t (upd_self venv _ _))))))
    (ev_val (cellE_ev M (b:=Rep.bL2 + 164) (j:=16) (k:=82) (v:=t) (env:=env) (xw:=toWord x)
      (upd_self venv _ _) (by lia) (by lia)))
  refine ⟨this.1,this.2.trans ?_⟩
  rw [gam_eq (eM M) (k:=t) (by lia),div_eq_mul_inv]; ring
end Lvm6.Whir.PQ.BLD.Scan.Dsl
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan.Dsl
open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Whir.PQ.BLD
def eB:EE := .add (.mul eQS eLR) eWS
def eGV:EE := .add eA (.mul eB (.inv (.add (.lv 11) (eMc 65))))
def eQ:EE := .tau eGV
theorem eQ_val (M:Mem) {x:ℕ} (hx:x < 2 ^ 22) {env:ℕ→E2} {venv:ℕ→Word} (hT:TopEnv M x env) :
    eok eQ 16 env venv (toWord x) (rd M)∧eden eQ 16 env venv (toWord x) (rd M)=qV M x:=by
  have h11:EV (.lv 11) env venv (toWord x) (rd M) (whE 4 (uK x)):=by rw [← hT.W 4 (by norm_num)]; exact lv_ev 11
  have h:=add_val (eA_val M hx hT) (mul_val (add_val (mul_val (eQS_val M hT) (eLR_val M hx)) (eWS_val M hT))
    (inv_val (ev_val (add_ev h11 (eMc_ev M (k:=65) (by norm_num))))))
  refine ⟨h.1,?_⟩
  rw [eQ,eden_tau]; show _=qV M x
  have hg:eden eGV 16 env venv (toWord x) (rd M)=gV M x:=by
    rw [eGV,eB,h.2]; simp only [gV]; rw [div_eq_mul_inv,zeta_eq]
  rw [hg,qV,uK_eq]
                                                  def eCi (i:ℕ):EE := .inv (PH i (KK i) (1 + i))
                      def eY:EE:=ukE .col 22
                                              def eWi (i:ℕ):EE := .mul (PH i (.lv 6) (7 + i)) (.lv (1 + i))
def eWj (i:ℕ):EE := .mul (PH i (.lv 6) (7 + i)) (.inv (PH i (KK i) (7 + i + 1)))
def eCol:EE := .letE (eCi 0) (.letE (eCi 1) (.letE (eCi 2) (.letE (eCi 3) (.letE (eCi 4) (.letE eY
  (.letE (eWi 0) (.letE (eWi 1) (.letE (eWi 2) (.letE (eWi 3) (.letE (eWi 4) (.letE (eWj 5) (.letE (eWj 6)
  (.letE (eWj 7) (.letE eV15 (.add eQ eR)))))))))))))))
section top
variable {env:ℕ→E2} {venv:ℕ→Word} {xw:Word} {hp:ℕ→Word}
theorem eCi_val {i:ℕ} (hi:i≤7) :
    eok (eCi i) (1 + i) env venv xw hp∧eden (eCi i) (1 + i) env venv xw hp=(Scan.ph i (uK (2 ^ i)))⁻¹ :=
  inv_val (PH_val hi fun _ _ => KK_ev (i:=i) (by lia))
theorem eY_val {x:ℕ} (hx:x < 2 ^ 22) {d:ℕ} :
    eok eY d env venv (toWord x) hp∧eden eY d env venv (toWord x) hp=uK x:=by
  have:=ukE_val .col env venv (toWord x) hp trivial 22 (by norm_num) d
  simp only [wden,toNat_tw (show x < 2 ^ 64 by lia),Nat.mod_eq_of_lt hx] at this
  exact this
theorem eWi_val {i x:ℕ} (hi:i≤7) (h6:env 6=uK x) (hC:env (1 + i)=(Scan.ph i (uK (2 ^ i)))⁻¹) :
    eok (eWi i) (7 + i) env venv xw hp∧eden (eWi i) (7 + i) env venv xw hp=whE i (uK x):=by
  have h:=mul_val (PH_val (i:=i) (Z := .lv 6) (d:=7 + i) (env:=env) (venv:=venv) (xw:=xw) (hp:=hp)
    (z:=uK x) hi fun _ _ => by rw [← h6]; exact lv_ev 6) (ev_val (lv_ev (1 + i)))
  exact ⟨h.1,h.2.trans (by rw [hC,whE,div_eq_mul_inv])⟩
theorem eWj_val {i x:ℕ} (hi:i≤7) (h6:env 6=uK x) :
    eok (eWj i) (7 + i) env venv xw hp∧eden (eWj i) (7 + i) env venv xw hp=whE i (uK x):=by
  have h:=mul_val (PH_val (i:=i) (Z := .lv 6) (d:=7 + i) (env:=env) (venv:=venv) (xw:=xw) (hp:=hp)
    (z:=uK x) hi fun _ _ => by rw [← h6]; exact lv_ev 6)
    (inv_val (PH_val (i:=i) (d:=7 + i + 1) hi fun _ _ => KK_ev (i:=i) (by lia)))
  exact ⟨h.1,h.2.trans (by rw [whE,div_eq_mul_inv])⟩
end top
set_option maxRecDepth 4000 in
theorem eCol_val (M:Mem) {x:ℕ} (hx:x < 2 ^ 22) (env:ℕ→E2) (venv:ℕ→Word) :
    eok eCol 1 env venv (toWord x) (rd M)∧eden eCol 1 env venv (toWord x) (rd M)=qV M x + respV M x:=by
  refine letE_val (eCi_val (i:=0) (by norm_num)) (letE_val (eCi_val (i:=1) (by norm_num))
    (letE_val (eCi_val (i:=2) (by norm_num)) (letE_val (eCi_val (i:=3) (by norm_num))
    (letE_val (eCi_val (i:=4) (by norm_num)) (letE_val (eY_val hx)
    (letE_val (eWi_val (i:=0) (x:=x) (by norm_num) ?_ ?_) (letE_val (eWi_val (i:=1) (x:=x) (by norm_num) ?_ ?_)
    (letE_val (eWi_val (i:=2) (x:=x) (by norm_num) ?_ ?_) (letE_val (eWi_val (i:=3) (x:=x) (by norm_num) ?_ ?_)
    (letE_val (eWi_val (i:=4) (x:=x) (by norm_num) ?_ ?_) (letE_val (eWj_val (i:=5) (x:=x) (by norm_num) ?_)
    (letE_val (eWj_val (i:=6) (x:=x) (by norm_num) ?_) (letE_val (eWj_val (i:=7) (x:=x) (by norm_num) ?_)
    (letE_val (eV15_val M ?_) (add_val (eQ_val M hx ⟨?_,?_,?_,?_⟩) (eR_val M x _ venv ?_))))))))))))))))
  all_goals first
    | (intro i hi; interval_cases i <;> simp only [Function.update_apply] <;> norm_num)
    | (simp only [Function.update_apply]; norm_num)
end Lvm6.Whir.PQ.BLD.Scan.Dsl
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan.Dsl
open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
def wcost:WE→ℕ
  | .ld a => wcost a + 2
  | .op _ a b => wcost a + wcost b + 3
  | _ => 1
def ecost:EE→ℕ
  | .cst _ _ => 3
  | .cell A => wcost A + 6
  | .pt A => wcost A + 1878
  | .lv _ => 3
  | .add a b => ecost a + ecost b + 5
  | .mul a b => ecost a + ecost b + 71
  | .inv a => ecost a + 1110
  | .sum n e => 14 + n * (ecost e + 9)
  | .prod n e => 14 + n * (ecost e + 75)
  | .ite c a b => wcost c + max (ecost a) (ecost b) + 2
  | .letE a b => ecost a + ecost b + 5
  | .tau a => ecost a + 3758
def esize:EE→ℕ
  | .cst _ _ => 3
  | .cell A => wcost A + 6
  | .pt A => wcost A + 1878
  | .lv _ => 3
  | .add a b => esize a + esize b + 5
  | .mul a b => esize a + esize b + 71
  | .inv a => esize a + 1110
  | .sum _ e => esize e + 23
  | .prod _ e => esize e + 89
  | .ite c a b => wcost c + esize a + esize b + 2
  | .letE a b => esize a + esize b + 5
  | .tau a => esize a + 3758
theorem blkS (n:ℕ):blkSteps (n + 1)=2 * n + 1:=by rw [blkSteps,if_neg (Nat.succ_ne_zero n)]; lia
theorem blk1:blkSteps 1=1:=rfl
theorem blk2:blkSteps 2=3:=rfl
theorem blk3:blkSteps 3=5:=rfl
theorem blk6:blkSteps 6=11:=rfl
theorem blk35:blkSteps 35=69:=rfl
theorem blk555:blkSteps 555=1109:=rfl
theorem wc_cost (t:ℕ) : ∀ (a:WE) (k:ℕ),cost (wc a k) t=wcost a∧sizeIR (wc a k)=wcost a
  | .lit _,_ => ⟨rfl,rfl⟩
  | .col,_ => ⟨rfl,rfl⟩
  | .var _,_ => ⟨rfl,rfl⟩
  | .ld a,k => by
    obtain ⟨h1,h2⟩:=wc_cost t a k
    simp only [wc,cost,sizeIR,wcost]; lia
  | .op _ a b,k => by
    obtain ⟨h1,h2⟩:=wc_cost t a k; obtain ⟨h3,h4⟩:=wc_cost t b (k + 1)
    simp only [wc,cost,sizeIR,wcost,List.length,blkS]; lia
theorem basis_cost (r t:ℕ) : ∀ gs:List Shear,
    cost (basisCode r gs) t=12 * gs.length + 1∧sizeIR (basisCode r gs)=12 * gs.length + 1
  | [] => ⟨rfl,rfl⟩
  | g :: gs => by
    obtain ⟨h1,h2⟩:=basis_cost r t gs
    simp only [basisCode,cost,sizeIR,shearCode,List.length,blkS]; lia
set_option maxRecDepth 10000 in
theorem gates_len:gates.length=156:=rfl
theorem copy_cost (d b t:ℕ):cost (copyPoint d b) t=1875∧sizeIR (copyPoint d b)=1875:=by
  obtain ⟨h1,h2⟩:=basis_cost d t gates
  rw [gates_len] at h1 h2
  simp only [copyPoint,cost,sizeIR,List.length,blkS]; lia
theorem comp_cost (t:ℕ) : ∀ (e:EE) (d:ℕ),cost (comp e d) t≤ecost e∧sizeIR (comp e d)=esize e
  | .cst _ _,_ => ⟨le_rfl,rfl⟩
  | .cell A,_ => by
    obtain ⟨h1,h2⟩:=wc_cost t A 0
    simp only [comp,cost,sizeIR,ecost,esize,List.length,blkS]; lia
  | .pt A,d => by
    obtain ⟨h1,h2⟩:=wc_cost t A 0; obtain ⟨h3,h4⟩:=copy_cost (D d) (T 0) t
    simp only [comp,cost,sizeIR,ecost,esize,List.length,blkS]; lia
  | .lv _,_ => ⟨le_rfl,rfl⟩
  | .add a b,d => by
    obtain ⟨h1,h2⟩:=comp_cost t a d; obtain ⟨h3,h4⟩:=comp_cost t b (d + 1)
    simp only [comp,cost,sizeIR,ecost,esize,len_addE2C,blk2]; lia
  | .mul a b,d => by
    obtain ⟨h1,h2⟩:=comp_cost t a d; obtain ⟨h3,h4⟩:=comp_cost t b (d + 1)
    simp only [comp,cost,sizeIR,ecost,esize,len_mulE2C,blk35]; lia
  | .inv a,d => by
    obtain ⟨h1,h2⟩:=comp_cost t a d
    simp only [comp,cost,sizeIR,ecost,esize,len_invE2C,blk555]; lia
  | .sum n e,d => by
    obtain ⟨h1,h2⟩:=comp_cost t e (d + 1)
    simp only [comp,cost,sizeIR,ecost,esize,len_addE2C,List.length,blkS,blk2]
    refine ⟨?_,by lia⟩
    have h5:(toWord n).toNat≤n:=by simp only [toWord,BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    have h6:=Nat.mul_le_mul h5 (show 2 * 0 + 1 + (cost (comp e (d + 1)) t + (2 * 1 + 1) + 1) + 1 + 3≤ecost e + 9 by lia)
    lia
  | .prod n e,d => by
    obtain ⟨h1,h2⟩:=comp_cost t e (d + 1)
    simp only [comp,cost,sizeIR,ecost,esize,len_mulE2C,List.length,blkS,blk35]
    refine ⟨?_,by lia⟩
    have h5:(toWord n).toNat≤n:=by simp only [toWord,BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    have h6:=Nat.mul_le_mul h5 (show 2 * 0 + 1 + (cost (comp e (d + 1)) t + (2 * 34 + 1) + 1) + 1 + 3≤ecost e + 75 by lia)
    lia
  | .ite c a b,d => by
    obtain ⟨h1,h2⟩:=wc_cost t c 0; obtain ⟨h3,h4⟩:=comp_cost t a d; obtain ⟨h5,h6⟩:=comp_cost t b d
    simp only [comp,cost,sizeIR,ecost,esize]; lia
  | .letE a b,d => by
    obtain ⟨h1,h2⟩:=comp_cost t a d; obtain ⟨h3,h4⟩:=comp_cost t b (d + 1)
    simp only [comp,cost,sizeIR,ecost,esize,movD,List.length,blkS]; lia
  | .tau a,d => by
    obtain ⟨h1,h2⟩:=comp_cost t a d; obtain ⟨h3,h4⟩:=copy_cost (D d) (T 0) t
    obtain ⟨h5,h6⟩:=basis_cost (T 0) t gates.reverse
    rw [List.length_reverse,gates_len] at h5 h6
    simp only [comp,cost,sizeIR,ecost,esize,List.length,blkS,blk2]; lia
theorem wc_static : ∀ (a:WE) (k:ℕ),Lvm6.FD.hasOutF (wc a k)=false∧NoLoopT (wc a k)
  | .lit _,_ => ⟨rfl,trivial⟩
  | .col,_ => ⟨rfl,trivial⟩
  | .var _,_ => ⟨rfl,trivial⟩
  | .ld a,k => by
    obtain ⟨h1,h2⟩:=wc_static a k
    exact ⟨by simp only [wc,Lvm6.FD.hasOutF,h1,Bool.false_or],h2,trivial⟩
  | .op _ a b,k => by
    obtain ⟨h1,h2⟩:=wc_static a k; obtain ⟨h3,h4⟩:=wc_static b (k + 1)
    exact ⟨by simp only [wc,Lvm6.FD.hasOutF,h1,h3,Bool.false_or],h2,h4,trivial⟩
theorem basis_static (r:ℕ) : ∀ gs:List Shear,
    Lvm6.FD.hasOutF (basisCode r gs)=false∧NoLoopT (basisCode r gs)
  | [] => ⟨rfl,trivial⟩
  | g :: gs => by
    obtain ⟨h1,h2⟩:=basis_static r gs
    exact ⟨by simp only [basisCode,Lvm6.FD.hasOutF,h1,Bool.false_or],trivial,h2⟩
theorem copy_static (d b:ℕ):Lvm6.FD.hasOutF (copyPoint d b)=false∧NoLoopT (copyPoint d b):=by
  obtain ⟨h1,h2⟩:=basis_static d gates
  exact ⟨by simp only [copyPoint,Lvm6.FD.hasOutF,h1,Bool.false_or],trivial,h2⟩
theorem comp_static : ∀ (e:EE) (d:ℕ),Lvm6.FD.hasOutF (comp e d)=false∧NoLoopT (comp e d)
  | .cst _ _,_ => ⟨rfl,trivial⟩
  | .cell A,_ => by
    obtain ⟨h1,h2⟩:=wc_static A 0
    exact ⟨by simp only [comp,Lvm6.FD.hasOutF,h1,Bool.false_or],h2,trivial,trivial,trivial⟩
  | .pt A,d => by
    obtain ⟨h1,h2⟩:=wc_static A 0; obtain ⟨h3,h4⟩:=copy_static (D d) (T 0)
    exact ⟨by simp only [comp,Lvm6.FD.hasOutF,h1,h3,Bool.false_or],h2,h4,trivial⟩
  | .lv _,_ => ⟨rfl,trivial⟩
  | .add a b,d => by
    obtain ⟨h1,h2⟩:=comp_static a d; obtain ⟨h3,h4⟩:=comp_static b (d + 1)
    exact ⟨by simp only [comp,Lvm6.FD.hasOutF,h1,h3,Bool.false_or],h2,h4,trivial⟩
  | .mul a b,d => by
    obtain ⟨h1,h2⟩:=comp_static a d; obtain ⟨h3,h4⟩:=comp_static b (d + 1)
    exact ⟨by simp only [comp,Lvm6.FD.hasOutF,h1,h3,Bool.false_or],h2,h4,trivial⟩
  | .inv a,d => by
    obtain ⟨h1,h2⟩:=comp_static a d
    exact ⟨by simp only [comp,Lvm6.FD.hasOutF,h1,Bool.false_or],h2,trivial⟩
  | .sum n e,d => by
    obtain ⟨h1,h2⟩:=comp_static e (d + 1)
    exact ⟨by simp only [comp,Lvm6.FD.hasOutF,h1,Bool.false_or],trivial,trivial,h2,trivial⟩
  | .prod n e,d => by
    obtain ⟨h1,h2⟩:=comp_static e (d + 1)
    exact ⟨by simp only [comp,Lvm6.FD.hasOutF,h1,Bool.false_or],trivial,trivial,h2,trivial⟩
  | .ite c a b,d => by
    obtain ⟨h1,h2⟩:=wc_static c 0; obtain ⟨h3,h4⟩:=comp_static a d; obtain ⟨h5,h6⟩:=comp_static b d
    exact ⟨by simp only [comp,Lvm6.FD.hasOutF,h1,h3,h5,Bool.false_or],h2,h4,h6⟩
  | .letE a b,d => by
    obtain ⟨h1,h2⟩:=comp_static a d; obtain ⟨h3,h4⟩:=comp_static b (d + 1)
    exact ⟨by simp only [comp,Lvm6.FD.hasOutF,h1,h3,Bool.false_or],h2,h4,trivial⟩
  | .tau a,d => by
    obtain ⟨h1,h2⟩:=comp_static a d; obtain ⟨h3,h4⟩:=copy_static (D d) (T 0)
    obtain ⟨h5,h6⟩:=basis_static (T 0) gates.reverse
    exact ⟨by simp only [comp,Lvm6.FD.hasOutF,h1,h3,h5,Bool.false_or],h2,trivial,h6,trivial,h4,trivial⟩
def WRfB (Vs:ℕ→Bool):WE→Bool
  | .var j => Vs j
  | .ld a => WRfB Vs a
  | .op _ a b => WRfB Vs a && WRfB Vs b
  | _ => true
def RfB:EE→ℕ→(ℕ→Bool)→(ℕ→Bool)→Bool
  | .cst _ _,_,_,_ => true
  | .cell A,_,_,Vs => WRfB Vs A
  | .pt A,_,_,Vs => WRfB Vs A
  | .lv j,_,L,_ => L j
  | .add a b,d,L,Vs => RfB a d L Vs && RfB b (d + 1) L Vs
  | .mul a b,d,L,Vs => RfB a d L Vs && RfB b (d + 1) L Vs
  | .inv a,d,L,Vs => RfB a d L Vs
  | .tau a,d,L,Vs => RfB a d L Vs
  | .sum _ e,d,L,Vs => RfB e (d + 1) L (fun j => Vs j || j == d)
  | .prod _ e,d,L,Vs => RfB e (d + 1) L (fun j => Vs j || j == d)
  | .ite c a b,d,L,Vs => WRfB Vs c && RfB a d L Vs && RfB b d L Vs
  | .letE a b,d,L,Vs => RfB a d L Vs && RfB b (d + 1) (fun j => L j || j == d) Vs
theorem wrfB_sound {Vs:ℕ→Bool} {Vs':ℕ→Prop} (hV : ∀ j,Vs j=true→Vs' j) :
    ∀ a:WE,WRfB Vs a=true→WRf Vs' a
  | .lit _,_ => trivial
  | .col,_ => trivial
  | .var j,h => hV j h
  | .ld a,h => wrfB_sound hV a h
  | .op _ a b,h => by
    simp only [WRfB,Bool.and_eq_true] at h
    exact ⟨wrfB_sound hV a h.1,wrfB_sound hV b h.2⟩
theorem rfB_sound : ∀ (e:EE) (d:ℕ) (L Vs:ℕ→Bool) (L' Vs':ℕ→Prop),RfB e d L Vs=true →
    (∀ j,L j=true→L' j)→(∀ j,Vs j=true→Vs' j)→Rf e d L' Vs'
  | .cst _ _,_,_,_,_,_,_,_,_ => trivial
  | .cell A,_,_,_,_,_,h,_,hV => wrfB_sound hV A h
  | .pt A,_,_,_,_,_,h,_,hV => wrfB_sound hV A h
  | .lv j,_,_,_,_,_,h,hL,_ => hL j h
  | .add a b,d,L,Vs,L',Vs',h,hL,hV => by
    simp only [RfB,Bool.and_eq_true] at h
    exact ⟨rfB_sound a d L Vs L' Vs' h.1 hL hV,rfB_sound b (d + 1) L Vs L' Vs' h.2 hL hV⟩
  | .mul a b,d,L,Vs,L',Vs',h,hL,hV => by
    simp only [RfB,Bool.and_eq_true] at h
    exact ⟨rfB_sound a d L Vs L' Vs' h.1 hL hV,rfB_sound b (d + 1) L Vs L' Vs' h.2 hL hV⟩
  | .inv a,d,L,Vs,L',Vs',h,hL,hV => rfB_sound a d L Vs L' Vs' h hL hV
  | .tau a,d,L,Vs,L',Vs',h,hL,hV => rfB_sound a d L Vs L' Vs' h hL hV
  | .sum _ e,d,L,Vs,L',Vs',h,hL,hV => rfB_sound e (d + 1) L _ L' _ h hL fun j hj => by
    simp only [Bool.or_eq_true,beq_iff_eq] at hj
    exact hj.imp (hV j) id
  | .prod _ e,d,L,Vs,L',Vs',h,hL,hV => rfB_sound e (d + 1) L _ L' _ h hL fun j hj => by
    simp only [Bool.or_eq_true,beq_iff_eq] at hj
    exact hj.imp (hV j) id
  | .ite c a b,d,L,Vs,L',Vs',h,hL,hV => by
    simp only [RfB,Bool.and_eq_true] at h
    exact ⟨wrfB_sound hV c h.1.1,rfB_sound a d L Vs L' Vs' h.1.2 hL hV,rfB_sound b d L Vs L' Vs' h.2 hL hV⟩
  | .letE a b,d,L,Vs,L',Vs',h,hL,hV => by
    simp only [RfB,Bool.and_eq_true] at h
    exact ⟨rfB_sound a d L Vs L' Vs' h.1 hL hV,rfB_sound b (d + 1) _ Vs _ Vs' h.2 (fun j hj => by
      simp only [Bool.or_eq_true,beq_iff_eq] at hj
      exact hj.imp (hL j) id) hV⟩
private noncomputable def larger (a b:ℕ) : ℕ := Nat.add a (Nat.sub b a)
private theorem larger_eq (a b:ℕ) : larger a b = max a b := add_tsub_eq_max
private noncomputable def depthFold : EE → ℕ :=
  EE.rec (motive := fun _ => ℕ)
    (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ a b => larger a (Nat.add b 1))
    (fun _ _ a b => larger a (Nat.add b 1))
    (fun _ a => a)
    (fun _ _ a => Nat.add a 1)
    (fun _ _ a => Nat.add a 1)
    (fun _ _ _ a b => larger a b)
    (fun _ _ a b => larger a (Nat.add b 1))
    (fun _ a => a)
private noncomputable def widthFold : EE → ℕ :=
  EE.rec (motive := fun _ => ℕ)
    (fun _ _ => 0) WE.dep WE.dep (fun _ => 0)
    (fun _ _ a b => larger a b)
    (fun _ _ a b => larger a b)
    (fun _ a => a)
    (fun _ _ a => a)
    (fun _ _ a => a)
    (fun c _ _ a b => larger c.dep (larger a b))
    (fun _ _ a b => larger a b)
    (fun _ a => a)
private theorem depth_eq (e:EE) : e.dep = depthFold e := by
  have mx (a b:ℕ) := (larger_eq a b).symm
  induction e <;> simp only [EE.dep, *] <;> rfl
private theorem width_eq (e:EE) : e.wd = widthFold e := by
  have mx (a b:ℕ) := (larger_eq a b).symm
  induction e <;> simp only [EE.wd, *] <;> rfl
private noncomputable def priceFold (sz:Bool) : EE → ℕ :=
  EE.rec (motive := fun _ => ℕ)
    (fun _ _ => 3)
    (fun a => Nat.add (wcost a) 6)
    (fun a => Nat.add (wcost a) 1878)
    (fun _ => 3)
    (fun _ _ a b => Nat.add (Nat.add a b) 5)
    (fun _ _ a b => Nat.add (Nat.add a b) 71)
    (fun _ a => Nat.add a 1110)
    (fun n _ a => if sz then Nat.add a 23 else Nat.add 14 (Nat.mul n (Nat.add a 9)))
    (fun n _ a => if sz then Nat.add a 89 else Nat.add 14 (Nat.mul n (Nat.add a 75)))
    (fun c _ _ a b => if sz then Nat.add (Nat.add (Nat.add (wcost c) a) b) 2 else
      Nat.add (Nat.add (wcost c) (larger a b)) 2)
    (fun _ _ a b => Nat.add (Nat.add a b) 5)
    (fun _ a => Nat.add a 3758)
private theorem expense_eq (e:EE) : ecost e = priceFold false e := by
  have mx (a b:ℕ) := (larger_eq a b).symm
  induction e <;> simp only [ecost, *] <;> rfl
private theorem size_eq (e:EE) : esize e = priceFold true e := by
  induction e <;> simp only [esize, *] <;> rfl
private noncomputable def readsFold : EE → ℕ → (ℕ → Bool) → (ℕ → Bool) → Bool :=
  EE.rec (motive := fun _ => ℕ → (ℕ → Bool) → (ℕ → Bool) → Bool)
    (fun _ _ _ _ _ => true)
    (fun a _ _ v => WRfB v a)
    (fun a _ _ v => WRfB v a)
    (fun j _ l _ => l j)
    (fun _ _ a b d l v => a d l v && b (Nat.add d 1) l v)
    (fun _ _ a b d l v => a d l v && b (Nat.add d 1) l v)
    (fun _ a => a)
    (fun _ _ a d l v => a (Nat.add d 1) l (fun j => v j || Nat.beq j d))
    (fun _ _ a d l v => a (Nat.add d 1) l (fun j => v j || Nat.beq j d))
    (fun c _ _ a b d l v => WRfB v c && a d l v && b d l v)
    (fun _ _ a b d l v => a d l v && b (Nat.add d 1) (fun j => l j || Nat.beq j d) v)
    (fun _ a => a)
private theorem reads_eq (e:EE) (d:ℕ) (l v:ℕ → Bool) : RfB e d l v = readsFold e d l v := by
  induction e generalizing d l v <;> simp only [RfB, *] <;> rfl
theorem eCol_facts:EE.dep eCol≤30∧EE.wd eCol≤3∧RfB eCol 1 (fun _ => false) (fun _ => false)=true ∧
    ecost eCol≤9241492∧esize eCol≤44872:=by
  rw [depth_eq,width_eq,expense_eq,size_eq,reads_eq]
  decide +kernel
end Lvm6.Whir.PQ.BLD.Scan.Dsl
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Lvm6.Whir.PQ.BLD.Scan.Dsl
open RecursionFast Lvm.X Lvm6.X Lvm6.Subfield32 Lvm6.Subfield32.Machine Finset
open LeanVM.Parameters (E2 K)
def colC:XIR := .seq (comp eCol 1) (.blk [.const (D 2) 0,.const (D 2 + 1) 0])
theorem colC_wf:WF colC :=
  ⟨comp_wf eCol 1 (by have:=eCol_facts.1; omega) (by have:=eCol_facts.2.1; omega),
    by simp [WF,Prim.dst,D]⟩
theorem colC_lok:LoK colC :=
  ⟨comp_lok eCol 1 (by have:=eCol_facts.1; omega) (by have:=eCol_facts.2.1; omega),
    by simp [LoK,Prim.dst,D,regs]⟩
theorem colC_out:Lvm6.FD.hasOutF colC=false:=by
  simp only [colC,Lvm6.FD.hasOutF,(comp_static eCol 1).1,Bool.false_or]
theorem colC_partOK:PartOK colC ColW:=by
  refine ⟨colC_wf,fun i hi h => ?_,fun I s hM _ => ⟨Lvm6.FD.sem_oF I colC s colC_out,
    fun i hi _ => hframeK I colC s colC_lok i hi⟩⟩
  rcases h with h | h
  · have:=comp_writes eCol 1 (by have:=eCol_facts.1; omega) (by have:=eCol_facts.2.1; omega) i h
    simp only [InW,D,V,C,NR] at this; simp only [ColW]; omega
  · obtain ⟨p,hp,rfl⟩:=h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> simp only [Prim.dst,D,ColW] <;> omega
theorem kfix_rdE2_two_ne (M:Mem) (a b r:ℕ) (h1:a≠r) (h2:a≠r + 1) (h3:b≠r) (h4:b≠r + 1) :
    rdE2 (runPrims [.const a 0,.const b 0] M) r=rdE2 M r:=by
  rw [rdE2_mk,rdE2_mk]
  simp only [runPrims,List.foldl,Prim.run]
  rw [rd_set_ne h3,rd_set_ne h1,rd_set_ne h4,rd_set_ne h2]
theorem kfix_rdE2_two_self (M:Mem) (r:ℕ) (h:r + 1 < M.size) :
    rdE2 (runPrims [.const r 0,.const (r + 1) 0] M) r=0:=by
  rw [rdE2_mk]
  simp only [runPrims,List.foldl,Prim.run]
  rw [rd_set_ne (by omega),rd_set_self (by omega),rd_set_self (by simp only [size_set]; omega)]
  rfl
set_option maxRecDepth 100000 in
theorem colC_val:ColVal colC (D 1) (D 2):=by
  intro I s cs o l2 x hI _ _ hX hx
  have hs:=hI.1
  have hctx:Ctx 1 (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => 0) (toWord x) (rd s.M) s.M :=
    ⟨hI,fun _ h => h.elim,fun _ h => h.elim,hX,fun _ _ => rfl⟩
  obtain ⟨hok,hval⟩:=eCol_val s.M hx (fun _ => 0) (fun _ => 0)
  have h1:=comp_spec I eCol 1 _ _ _ _ _ _ s hctx
    (rfB_sound eCol 1 _ _ _ _ eCol_facts.2.2.1 (fun _ h => Bool.false_ne_true h) (fun _ h => Bool.false_ne_true h))
    hok (by have:=eCol_facts.1; omega) (by have:=eCol_facts.2.1; omega)
  have hI2:=inv_sem I (comp_wf eCol 1 (by have:=eCol_facts.1; omega) (by have:=eCol_facts.2.1; omega)) hI
  have hs2:=hI2.1
  have e0:colC = .seq (comp eCol 1) (.blk [.const (D 2) 0,.const (D 2 + 1) 0]):=rfl
  rw [e0,sem_seq,sem_blk]
  have h1':=h1.trans hval
  generalize semXIR I (comp eCol 1) s=t at hs2 h1' ⊢
  have a1:rdE2 (runPrims [.const (D 2) 0,.const (D 2 + 1) 0] t.M) (D 1)=rdE2 t.M (D 1) :=
    kfix_rdE2_two_ne _ _ _ _ (by simp only [D]; omega) (by simp only [D]; omega) (by simp only [D]; omega)
      (by simp only [D]; omega)
  have a2:rdE2 (runPrims [.const (D 2) 0,.const (D 2 + 1) 0] t.M) (D 2)=0 :=
    kfix_rdE2_two_self _ _ (by simp only [D,regs] at *; omega)
  simp only at a1 a2 ⊢
  rw [a1,a2,h1',add_eq_zero_iff_eq_neg,CharTwo.neg_eq,eq_comm]
theorem kfix_cost_seq_blk2 (p:XIR) (a b:Prim) (t c:ℕ) (h:cost p t≤c) :
    cost (.seq p (.blk [a,b])) t≤c + 4:=by
  simp only [cost,List.length,blkS]; lia
theorem kfix_sizeIR_seq_blk2 (p:XIR) (a b:Prim) (c:ℕ) (h:sizeIR p=c) :
    sizeIR (.seq p (.blk [a,b]))≤c + 4:=by
  simp only [sizeIR,List.length,blkS]; lia
theorem colC_checked:Checked colC (ecost eCol + 4) (esize eCol + 4):=by
  obtain ⟨c1,c2⟩:=comp_cost 0 eCol 1
  refine ⟨(Lvm6.Subfield32.Static.wellFormed_iff _).2 colC_wf,(Lvm6.Subfield32.Static.fixed_iff _).2
    ⟨(comp_static eCol 1).2,trivial⟩,colC_out,?_,?_⟩
  · exact kfix_cost_seq_blk2 _ _ _ _ _ c1
  · exact kfix_sizeIR_seq_blk2 _ _ _ _ c2
def scan:XIR:=mkScan (.blk []) (colOf colC (D 1) (D 2))
theorem scan_ok:ScanOK scan∧Checked scan cScan zScan :=
  scan_col colC_partOK colC_val colC_checked (by have:=eCol_facts.2.2.2.1; omega)
    (by have:=eCol_facts.2.2.2.2; simp only [zScan]; omega) (by simp only [D,regs]; omega)
    (by simp only [D,regs]; omega) (by right; simp only [D,rQ]; omega) (by right; simp only [D,rQ]; omega)
end Lvm6.Whir.PQ.BLD.Scan.Dsl
end
