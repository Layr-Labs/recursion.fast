import HPQ2BLD
attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD
def Zw (a:ℕ):Prop:=(8400002048≤a∧a < 8400086720)∨(8400100000≤a∧a < 10300000000)
instance (a:ℕ):Decidable (Zw a):=by unfold Zw; infer_instance
theorem zw_eq:Zw=fun a ↦ (mStage≤a∧a < mStage + 2 * (96 * 441))∨(mSF≤a∧a < scEnd):=rfl
def ER (a:ℕ):Prop:=24≤a∧a < 64∧a % 2=0
def IR (r:ℕ):Prop:=160≤r∧r < 176
def Kp (a:ℕ):Prop:=(24≤a∧a < 64)∨(160≤a∧a < 176)∨256≤a
def Gd (a:ℕ):Prop:=256≤a∧a < 2 ^ 34
instance (a:ℕ):Decidable (Gd a):=by unfold Gd; infer_instance
inductive Q where
  | mulE (d a b:ℕ)
  | addE (d a b:ℕ)
  | invE (d a:ℕ)
  | movE (d a:ℕ)
  | cstE (d:ℕ) (w0 w1:Word)
  | ptE (d r:ℕ)
  | ldE (d r:ℕ)
  | ldK (d r:ℕ)
  | ldI (d r:ℕ)
  | stE (r d:ℕ)
  | setI (d:ℕ) (w:Word)
  | opI (o:XOp) (d a b:ℕ)
  | imI (r d:ℕ)
  | seq (p q:Q)
  | ite (r:ℕ) (p q:Q)
  | loop (n:ℕ) (b:Q)
structure QS where
  e:ℕ→E2
  i:ℕ→Word
def wv (inp:ℕ→Word) (st:QS) (a:ℕ):Word :=
  if Zw a then (if a % 2=0 then (st.e a).re.toBitVec else (st.e (a - 1)).im.toBitVec) else inp a
def iv (st:QS) (a:ℕ):Word:=if a < 4 then kval a else st.i a
def ldv (inp:ℕ→Word) (st:QS) (a:ℕ):E2 :=
  if Gd a then ⟨wK (wv inp st a),wK (wv inp st (a + 1))⟩ else 0
def ldk (inp:ℕ→Word) (st:QS) (a:ℕ):E2:=if Gd a then ⟨wK (wv inp st a),0⟩ else 0
def ldw (inp:ℕ→Word) (st:QS) (a:ℕ):Word:=if Gd a then wv inp st a else 0
def evalQ (inp:ℕ→Word):Q→QS→QS
  | .mulE d a b,st => { st with e:=Function.update st.e d (st.e a * st.e b) }
  | .addE d a b,st => { st with e:=Function.update st.e d (st.e a + st.e b) }
  | .invE d a,st => { st with e:=Function.update st.e d (st.e a)⁻¹ }
  | .movE d a,st => { st with e:=Function.update st.e d (st.e a) }
  | .cstE d w0 w1,st => { st with e:=Function.update st.e d ⟨wK w0,wK w1⟩ }
  | .ptE d r,st => { st with e:=Function.update st.e d ⟨Lvm6.Subfield32.point (st.i r).toNat,0⟩ }
  | .ldE d r,st => { st with e:=Function.update st.e d (ldv inp st (st.i r).toNat) }
  | .ldK d r,st => { st with e:=Function.update st.e d (ldk inp st (st.i r).toNat) }
  | .ldI d r,st => { st with i:=Function.update st.i d (ldw inp st (st.i r).toNat) }
  | .stE r d,st => if Zw (st.i r).toNat∧(st.i r).toNat % 2=0 then
      { st with e:=Function.update st.e (st.i r).toNat (st.e d) } else st
  | .setI d w,st => { st with i:=Function.update st.i d w }
  | .opI o d a b,st => { st with i:=Function.update st.i d (o.eval (iv st a) (iv st b)) }
  | .imI r d,st => { st with i:=Function.update st.i r (st.e d).im.toBitVec }
  | .seq p q,st => evalQ inp q (evalQ inp p st)
  | .ite r p q,st => if st.i r=0 then evalQ inp q st else evalQ inp p st
  | .loop n b,st => (evalQ inp b)^[n] st
def gPs (r:ℕ):List Prim :=
  [.const 177 (toWord (2 ^ 34)),.op .ltu 180 r 177,.op .ltu 178 r cBase,.op .xor 178 178 cOne,
    .op .and 180 180 178]
def zPs (r:ℕ):List Prim :=
  [.const 177 (toWord 8400002048),.op .ltu 180 r 177,.const 177 (toWord 8400086720),.op .ltu 178 r 177,
    .op .xor 180 180 cOne,.op .and 180 180 178,
    .const 177 (toWord 8400100000),.op .ltu 178 r 177,.const 177 (toWord 10300000000),.op .ltu 179 r 177,
    .op .xor 178 178 cOne,.op .and 178 178 179,.op .or 180 180 178,
    .op .and 178 r cOne,.op .xor 178 178 cOne,.op .and 180 180 178]
def comp:ℕ→Q→XIR
  | _,.mulE d a b => .blk (mulE2C d a b)
  | _,.addE d a b => .blk (addE2C d a b)
  | _,.invE d a => .blk (invE2C d a)
  | _,.movE d a => .blk [.op .or d a a,.op .or (d + 1) (a + 1) (a + 1)]
  | _,.cstE d w0 w1 => .blk [.const d w0,.const (d + 1) w1]
  | _,.ptE d r => .seq (Lvm6.Subfield32.Machine.copyPoint d r) (.blk [.const (d + 1) 0])
  | _,.ldE d r => .seq (.blk (gPs r)) (.ite 180
      (.seq (.load d r) (.seq (.blk [.op .add 176 r cOne]) (.load (d + 1) 176)))
      (.blk [.const d 0,.const (d + 1) 0]))
  | _,.ldK d r => .seq (.blk (gPs r)) (.ite 180 (.seq (.load d r) (.blk [.const (d + 1) 0]))
      (.blk [.const d 0,.const (d + 1) 0]))
  | _,.ldI d r => .seq (.blk (gPs r)) (.ite 180 (.load d r) (.blk [.const d 0]))
  | _,.stE r d => .seq (.blk (zPs r)) (.ite 180
      (.seq (.store r d) (.seq (.blk [.op .add 176 r cOne]) (.store 176 (d + 1)))) (.blk []))
  | _,.setI d w => .blk [.const d w]
  | _,.opI o d a b => .blk [.op o d a b]
  | _,.imI r d => .blk [.op .or r (d + 1) (d + 1)]
  | k,.seq p q => .seq (comp k p) (comp k q)
  | k,.ite r p q => .ite r (comp k p) (comp k q)
  | k,.loop n b => .seq (.blk [.const (183 + 2 * k) (toWord n)])
      (.loopK (182 + 2 * k) (183 + 2 * k) (toWord n) (comp (k + 1) b))
def WFQ:ℕ→Q→Prop
  | _,.mulE d a b => ER d∧ER a∧ER b
  | _,.addE d a b => ER d∧ER a∧ER b
  | _,.invE d a => ER d∧ER a
  | _,.movE d a => ER d∧ER a
  | _,.cstE d _ _ => ER d
  | _,.ptE d r => ER d∧IR r
  | _,.ldE d r => ER d∧IR r
  | _,.ldK d r => ER d∧IR r
  | _,.ldI d r => IR d∧IR r
  | _,.stE r d => IR r∧ER d
  | _,.setI d _ => IR d
  | _,.opI _ d a b => IR d∧(IR a∨a < 4)∧(IR b∨b < 4)
  | _,.imI r d => IR r∧ER d
  | k,.seq p q => WFQ k p∧WFQ k q
  | k,.ite r p q => IR r∧WFQ k p∧WFQ k q
  | k,.loop n b => k < 5∧n < 2 ^ 64∧WFQ (k + 1) b
structure Rel (inp:ℕ→Word) (M:Mem) (st:QS):Prop where
  inv:Inv M
  sz:2 ^ 34≤M.size
  er : ∀ a,ER a→ rdE2 M a=st.e a
  ez : ∀ a,Zw a→a % 2=0→ rdE2 M a=st.e a
  ir : ∀ r,IR r→ rd M r=st.i r
  hp : ∀ a,256≤a → ¬ Zw a→ rd M a=inp a
theorem wK_toBitVec (w:Word):(wK w).toBitVec=w:=BF64.toBitVec_ofBitVec w
theorem rd_of_rdK {M:Mem} {a:ℕ} {x:K} (h:rdK M a=x):rd M a=x.toBitVec:=by
  rw [← h,rdK,wK_toBitVec]
theorem zw_odd {a:ℕ} (h:Zw a) (ho : ¬ a % 2=0):Zw (a - 1)∧(a - 1) % 2=0:=by
  unfold Zw at *; omega
theorem zw_lt {a:ℕ} (h:Zw a):256≤a∧a + 1 < 2 ^ 34:=by unfold Zw at h; omega
theorem Rel.rd_wv {inp:ℕ→Word} {M:Mem} {st:QS} (h:Rel inp M st) {a:ℕ} (ha:256≤a) :
    rd M a=wv inp st a:=by
  unfold wv
  split_ifs with hz he
  · exact rd_of_rdK (congrArg QuadraticAlgebra.re (h.ez a hz he))
  · obtain ⟨h1,h2⟩:=zw_odd hz he
    have:=congrArg QuadraticAlgebra.im (h.ez _ h1 h2)
    unfold rdE2 at this
    rw [show a - 1 + 1=a by omega] at this
    exact rd_of_rdK this
  · exact h.hp a ha hz
theorem rdE2_eq {M M':Mem} {a:ℕ} (h0:rd M' a=rd M a) (h1:rd M' (a + 1)=rd M (a + 1)) :
    rdE2 M' a=rdE2 M a:=by
  unfold rdE2 rdK; rw [h0,h1]
theorem Rel.frame {inp:ℕ→Word} {M M':Mem} {st:QS} (h:Rel inp M st) (hI:Inv M')
    (hs:M'.size=M.size) (hf : ∀ a,Kp a→ rd M' a=rd M a):Rel inp M' st where
  inv:=hI
  sz:=hs ▸ h.sz
  er a ha:=by
    try dsimp only
    rw [rdE2_eq (hf a (by unfold ER at ha; unfold Kp; lia)) (hf _ (by unfold ER at ha; unfold Kp; lia))]
    exact h.er a ha
  ez a ha he:=by
    try dsimp only
    have:=zw_lt ha
    rw [rdE2_eq (hf a (by unfold Kp; lia)) (hf _ (by unfold Kp; lia))]
    exact h.ez a ha he
  ir r hr:=by rw [hf r (by unfold IR at hr; unfold Kp; lia)]; exact h.ir r hr
  hp a ha hz:=by rw [hf a (by unfold Kp; lia)]; exact h.hp a ha hz
theorem Rel.setE {inp:ℕ→Word} {M M':Mem} {st:QS} (h:Rel inp M st) {d:ℕ} (hd:ER d) {x:E2}
    (hI:Inv M') (hs:M'.size=M.size) (hx:rdE2 M' d=x)
    (hf : ∀ a,Kp a→a≠d→a≠d + 1→ rd M' a=rd M a) :
    Rel inp M' { st with e:=Function.update st.e d x } where
  inv:=hI
  sz:=hs ▸ h.sz
  er a ha:=by
    try dsimp only
    by_cases e:a=d
    · subst e; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne e]
      unfold ER at ha hd
      rw [rdE2_eq (hf a (by unfold Kp; lia) e (by lia)) (hf _ (by unfold Kp; lia) (by lia) (by lia))]
      exact h.er a (by unfold ER; lia)
  ez a ha he:=by
    try dsimp only
    have:=zw_lt ha
    unfold ER at hd
    rw [Function.update_of_ne (by lia)]
    rw [rdE2_eq (hf a (by unfold Kp; lia) (by lia) (by lia)) (hf _ (by unfold Kp; lia) (by lia) (by lia))]
    exact h.ez a ha he
  ir r hr:=by
    try dsimp only
    unfold IR at hr; unfold ER at hd
    rw [hf r (by unfold Kp; lia) (by lia) (by lia)]; exact h.ir r (by unfold IR; lia)
  hp a ha hz:=by
    try dsimp only
    unfold ER at hd
    rw [hf a (by unfold Kp; lia) (by lia) (by lia)]; exact h.hp a ha hz
theorem Rel.setI {inp:ℕ→Word} {M M':Mem} {st:QS} (h:Rel inp M st) {d:ℕ} (hd:IR d) {w:Word}
    (hI:Inv M') (hs:M'.size=M.size) (hx:rd M' d=w)
    (hf : ∀ a,Kp a→a≠d→ rd M' a=rd M a) :
    Rel inp M' { st with i:=Function.update st.i d w } where
  inv:=hI
  sz:=hs ▸ h.sz
  er a ha:=by
    try dsimp only
    unfold ER at ha; unfold IR at hd
    rw [rdE2_eq (hf a (by unfold Kp; lia) (by lia)) (hf _ (by unfold Kp; lia) (by lia))]
    exact h.er a (by unfold ER; lia)
  ez a ha he:=by
    try dsimp only
    have:=zw_lt ha
    unfold IR at hd
    rw [rdE2_eq (hf a (by unfold Kp; lia) (by lia)) (hf _ (by unfold Kp; lia) (by lia))]
    exact h.ez a ha he
  ir r hr:=by
    try dsimp only
    by_cases e:r=d
    · subst e; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne e,hf r (by unfold IR at hr; unfold Kp; lia) e]; exact h.ir r hr
  hp a ha hz:=by
    try dsimp only
    unfold IR at hd
    rw [hf a (by unfold Kp; lia) (by lia)]; exact h.hp a ha hz
theorem Rel.setZ {inp:ℕ→Word} {M M':Mem} {st:QS} (h:Rel inp M st) {d:ℕ} (hd:Zw d)
    (he:d % 2=0) {x:E2} (hI:Inv M') (hs:M'.size=M.size) (hx:rdE2 M' d=x)
    (hf : ∀ a,Kp a→a≠d→a≠d + 1→ rd M' a=rd M a) :
    Rel inp M' { st with e:=Function.update st.e d x } where
  inv:=hI
  sz:=hs ▸ h.sz
  er a ha:=by
    try dsimp only
    have:=zw_lt hd
    unfold ER at ha
    rw [Function.update_of_ne (by lia)]
    rw [rdE2_eq (hf a (by unfold Kp; lia) (by lia) (by lia)) (hf _ (by unfold Kp; lia) (by lia) (by lia))]
    exact h.er a (by unfold ER; lia)
  ez a ha he':=by
    try dsimp only
    have:=zw_lt ha
    by_cases e:a=d
    · subst e; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne e]
      rw [rdE2_eq (hf a (by unfold Kp; lia) e (by lia)) (hf _ (by unfold Kp; lia) (by lia) (by lia))]
      exact h.ez a ha he'
  ir r hr:=by
    try dsimp only
    have:=zw_lt hd
    unfold IR at hr
    rw [hf r (by unfold Kp; lia) (by lia) (by lia)]; exact h.ir r (by unfold IR; lia)
  hp a ha hz:=by
    try dsimp only
    have h1:a≠d:=fun e ↦ hz (e ▸ hd)
    have h2:a≠d + 1:=fun e ↦ hz (by subst e; unfold Zw at hd ⊢; lia)
    rw [hf a (by unfold Kp; lia) h1 h2]; exact h.hp a ha hz
theorem ltu_eval (w v:Word):XOp.ltu.eval w v=if w.toNat < v.toNat then 1 else 0:=by
  simp only [XOp.eval,BitVec.lt_def]
theorem toWord_toNat (w:Word):toWord w.toNat=w:=by
  simp [toWord]
theorem and_one_eval (w:Word):XOp.and.eval w 1=if w.toNat % 2=0 then 0 else 1:=by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval,BitVec.toNat_and]
  have h1:(1:Word).toNat=1:=rfl
  rw [h1,Nat.and_one_is_mod]
  split_ifs with h <;> simp [h]
  omega
theorem w01_xor (p:Prop) [Decidable p]:((if p then (1:Word) else 0) ^^^ 1)=if ¬ p then 1 else 0:=by
  by_cases h:p <;> simp only [h,if_true,if_false,not_true,not_false_eq_true] <;> decide
theorem w01_and (p q:Prop) [Decidable p] [Decidable q] :
    ((if p then (1:Word) else 0) &&& (if q then 1 else 0))=if p∧q then 1 else 0:=by
  by_cases h:p <;> by_cases h':q <;> simp only [h,h',if_true,if_false,and_true,and_false,
    true_and,false_and] <;> decide
theorem w01_or (p q:Prop) [Decidable p] [Decidable q] :
    ((if p then (1:Word) else 0) ||| (if q then 1 else 0))=if p∨q then 1 else 0:=by
  by_cases h:p <;> by_cases h':q <;> simp only [h,h',if_true,if_false,or_true,or_false,
    true_or,false_or] <;> decide
theorem and_one_eval' (w:Word):XOp.and.eval w 1=if ¬ w.toNat % 2=0 then 1 else 0:=by
  rw [and_one_eval]; by_cases h:w.toNat % 2=0 <;> simp [h]
theorem w_and_one (w:Word):(w &&& 1)=if ¬ w.toNat % 2=0 then 1 else 0:=and_one_eval' w
theorem eval_and' (a b:Word):XOp.and.eval a b=a &&& b:=rfl
theorem kval_lt {M:Mem} (hM:Inv M) {a:ℕ} (ha:a < 4):rd M a=kval a:=hM.2 a ha
theorem Rel.iv {inp:ℕ→Word} {M:Mem} {st:QS} (h:Rel inp M st) {a:ℕ} (ha:IR a∨a < 4) :
    rd M a=iv st a:=by
  unfold MQ.iv
  split_ifs with h4
  · exact h.inv.2 a h4
  · exact h.ir a (ha.resolve_right h4)
theorem gPs_run {M:Mem} (hM:Inv M) {r:ℕ} (hr:160≤r∧r < 176) :
    rd (runPrims (gPs r) M) 180=(if Gd (rd M r).toNat then 1 else 0) ∧
      (∀ a,a≠177→a≠178→a≠180→ rd (runPrims (gPs r) M) a=rd M a) ∧
      Inv (runPrims (gPs r) M)∧(runPrims (gPs r) M).size=M.size:=by
  have hs:256≤M.size:=hM.1
  have h0:rd M cOne=1:=hM.2 0 (by decide)
  have h1:rd M cBase=256:=hM.2 1 (by decide)
  refine ⟨?_,fun a h1 h2 h3 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [gPs,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;> omega) M,
    inv_runPrims (fun p hp ↦ by
      simp only [gPs,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;> omega) hM,size_runPrims _ _⟩
  simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [gPs,runPrims_cons,
    runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h0,h1,ltu_eval,eval_xor,eval_and',w01_xor,w01_and]
  have e1:(toWord (2 ^ 34)).toNat=2 ^ 34:=rfl
  have e2:(256:Word).toNat=256:=rfl
  rw [e1,e2]
  unfold Gd
  split_ifs <;> first | rfl | (exfalso; omega)
theorem zPs_run {M:Mem} (hM:Inv M) {r:ℕ} (hr:160≤r∧r < 176) :
    rd (runPrims (zPs r) M) 180=(if Zw (rd M r).toNat∧(rd M r).toNat % 2=0 then 1 else 0) ∧
      (∀ a,a≠177→a≠178→a≠179→a≠180→ rd (runPrims (zPs r) M) a=rd M a) ∧
      Inv (runPrims (zPs r) M)∧(runPrims (zPs r) M).size=M.size:=by
  have hs:256≤M.size:=hM.1
  have h0:rd M cOne=1:=hM.2 0 (by decide)
  refine ⟨?_,fun a h1 h2 h3 h4 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [zPs,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp only [Prim.dst] <;> omega) M,
    inv_runPrims (fun p hp ↦ by
      simp only [zPs,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp only [Prim.dst] <;> omega) hM,size_runPrims _ _⟩
  simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [zPs,runPrims_cons,
    runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h0,ltu_eval,and_one_eval',eval_xor,eval_and',
    eval_or,w_and_one,w01_xor,w01_and,w01_or]
  have e1:(toWord 8400002048).toNat=8400002048:=rfl
  have e2:(toWord 8400086720).toNat=8400086720:=rfl
  have e3:(toWord 8400100000).toNat=8400100000:=rfl
  have e4:(toWord 10300000000).toNat=10300000000:=rfl
  rw [e1,e2,e3,e4]
  unfold Zw
  split_ifs <;> first | rfl | (exfalso; lia)
section Cases
variable {inp:ℕ→Word} {M:Mem} {st:QS}
theorem opnd_of {x:ℕ} (hx:ER x):E2K.Opnd x:=by unfold ER at hx; unfold E2K.Opnd regs; omega
theorem kp_of {x:ℕ} (hx:Kp x):x < 5∨24≤x:=by unfold Kp at hx; omega
theorem sim_mulE (h:Rel inp M st) {d a b:ℕ} (hw:ER d∧ER a∧ER b) :
    Rel inp (runPrims (mulE2C d a b) M) (evalQ inp (.mulE d a b) st):=by
  obtain ⟨hd,ha,hb⟩:=hw
  refine h.setE hd (mulE2C_inv d a b (by unfold ER at hd; lia) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ mulE2C_frame d a b M (kp_of hx) h1 h2
  rw [mulE2C_spec h.inv (opnd_of hd) (opnd_of ha) (opnd_of hb),h.er a ha,h.er b hb]
theorem sim_addE (h:Rel inp M st) {d a b:ℕ} (hw:ER d∧ER a∧ER b) :
    Rel inp (runPrims (addE2C d a b) M) (evalQ inp (.addE d a b) st):=by
  obtain ⟨hd,ha,hb⟩:=hw
  refine h.setE hd (addE2C_inv d a b (by unfold ER at hd; lia) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ addE2C_frame d a b M (kp_of hx) h1 h2
  rw [addE2C_spec h.inv (opnd_of hd) (opnd_of ha) (opnd_of hb) (by unfold ER at hd ha; lia)
    (by unfold ER at hd hb; lia),h.er a ha,h.er b hb]
theorem sim_invE (h:Rel inp M st) {d a:ℕ} (hw:ER d∧ER a) :
    Rel inp (runPrims (invE2C d a) M) (evalQ inp (.invE d a) st):=by
  obtain ⟨hd,ha⟩:=hw
  refine h.setE hd (invE2C_inv d a (by unfold ER at hd; lia) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ invE2C_frame d a M (kp_of hx) h1 h2
  rw [invE2C_spec h.inv (opnd_of hd) (opnd_of ha),h.er a ha]
theorem sim_movE (h:Rel inp M st) {d a:ℕ} (hw:ER d∧ER a) :
    Rel inp (runPrims [.op .or d a a,.op .or (d + 1) (a + 1) (a + 1)] M) (evalQ inp (.movE d a) st):=by
  obtain ⟨hd,ha⟩:=hw
  have hs:256≤M.size:=h.inv.1
  unfold ER at hd ha
  refine h.setE (by unfold ER; omega) (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) M
  rw [← h.er a (by unfold ER; omega)]
  unfold rdE2 rdK
  simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil,Prim.run,rd_set_self,rd_set_ne,eval_or,BitVec.or_self]
theorem sim_cstE (h:Rel inp M st) {d:ℕ} {w0 w1:Word} (hd:ER d) :
    Rel inp (runPrims [.const d w0,.const (d + 1) w1] M) (evalQ inp (.cstE d w0 w1) st):=by
  have hs:256≤M.size:=h.inv.1
  unfold ER at hd
  refine h.setE (by unfold ER; omega) (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 h2 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> simp only [Prim.dst] <;> omega) M
  unfold rdE2 rdK
  simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
theorem sim_setI (h:Rel inp M st) {d:ℕ} {w:Word} (hd:IR d) :
    Rel inp (runPrims [.const d w] M) (evalQ inp (.setI d w) st):=by
  have hs:256≤M.size:=h.inv.1
  unfold IR at hd
  refine h.setI (by unfold IR; omega) (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) M
  simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil,Prim.run,rd_set_self]
theorem sim_opI (h:Rel inp M st) {o:XOp} {d a b:ℕ} (hw:IR d∧(IR a∨a < 4)∧(IR b∨b < 4)) :
    Rel inp (runPrims [.op o d a b] M) (evalQ inp (.opI o d a b) st):=by
  obtain ⟨hd,ha,hb⟩:=hw
  have hs:256≤M.size:=h.inv.1
  have hd':=hd
  unfold IR at hd'
  refine h.setI hd (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) M
  simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil,Prim.run,rd_set_self]
  rw [h.iv ha,h.iv hb]
theorem sim_imI (h:Rel inp M st) {r d:ℕ} (hw:IR r∧ER d) :
    Rel inp (runPrims [.op .or r (d + 1) (d + 1)] M) (evalQ inp (.imI r d) st):=by
  obtain ⟨hr,hd⟩:=hw
  have hs:256≤M.size:=h.inv.1
  have hr':=hr
  unfold IR at hr'
  refine h.setI hr (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _) ?_
    fun x hx h1 ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) M
  simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil,Prim.run,rd_set_self,eval_or,BitVec.or_self]
  exact rd_of_rdK (congrArg QuadraticAlgebra.im (h.er d hd))
theorem eval_add' (a b:Word):XOp.add.eval a b=a + b:=rfl
theorem hc1:cOne=0:=rfl
theorem w10:((1:Word)=0)↔False:=by decide
theorem wK_zero':(⟨wK 0,wK 0⟩:E2)=0:=rfl
theorem toNat_succ {w:Word} {a:ℕ} (hw:w.toNat=a) (ha:a + 1 < 2 ^ 64):(w + 1).toNat=a + 1:=by
  rw [BitVec.toNat_add,hw]; exact Nat.mod_eq_of_lt ha
theorem sem_seq (I:Array Word) (p q:XIR) (s:St) :
    semXIR I (.seq p q) s=semXIR I q (semXIR I p s):=rfl
theorem sem_blk_eq (I:Array Word) (ps:List Prim) (s:St) :
    semXIR I (.blk ps) s=⟨runPrims ps s.M,s.o⟩:=rfl
theorem sim_ptE (I:Array Word) {s:St} (h:Rel inp s.M st) {d r:ℕ} (hw:ER d∧IR r) (k:ℕ) :
    Rel inp (semXIR I (comp k (.ptE d r)) s).M (evalQ inp (.ptE d r) st):=by
  obtain ⟨hd,hr⟩:=hw
  have hd':=hd
  unfold ER at hd'
  have h8:8 < d:=by lia
  have hdr:d < regs:=by unfold regs; lia
  have c1:=Lvm6.Subfield32.Machine.copyPoint_eq d r h8 hdr I s h.inv
  have c2:=fun q hq hqd ↦ Lvm6.Subfield32.Machine.copyPoint_frame d r q h8 hdr hq hqd I s h.inv
  have c3:=inv_sem I (Lvm6.Subfield32.Machine.copyPoint_wf d r h8) h.inv
  have c4:=size_sem I (Lvm6.Subfield32.Machine.copyPoint d r) s
  rw [comp,sem_seq,sem_blk_eq]
  generalize (semXIR I (Lvm6.Subfield32.Machine.copyPoint d r) s)=s1 at c1 c2 c3 c4
  have hs:256≤s1.M.size:=c3.1
  dsimp only
  refine h.setE hd (inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) c3) (by rw [size_runPrims,c4]) ?_
    fun x hx h1 h2 ↦ by
      rw [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h2)]
      exact c2 x (by unfold Kp at hx; lia) h1
  unfold rdE2 rdK
  simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
    runPrims_nil,Prim.run,rd_set_self,rd_set_ne,c1]
  rw [h.ir r hr]; rfl
theorem sem_ite (I:Array Word) (c:ℕ) (p q:XIR) (s:St) :
    semXIR I (.ite c p q) s=if rd s.M c=0 then semXIR I q s else semXIR I p s:=rfl
theorem sim_ldE (I:Array Word) {s:St} (h:Rel inp s.M st) {d r:ℕ} (hw:ER d∧IR r) (k:ℕ) :
    Rel inp (semXIR I (comp k (.ldE d r)) s).M (evalQ inp (.ldE d r) st):=by
  obtain ⟨hd,hr⟩:=hw
  have hd':=hd
  unfold ER at hd'
  have hr':160≤r∧r < 176:=hr
  obtain ⟨g1,g2,g3,g4⟩:=gPs_run h.inv hr'
  have h1:Rel inp (runPrims (gPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; lia) (by unfold Kp at ha; lia)
      (by unfold Kp at ha; lia)
  rw [h.ir r hr] at g1
  rw [comp,sem_seq,sem_blk_eq]
  generalize runPrims (gPs r) s.M=M1 at g1 g2 g3 g4 h1
  have hR:=h1.ir r hr
  rw [sem_ite]
  simp only [g1,hR]
  have hs:256≤M1.size:=h1.inv.1
  have hz:rd M1 0=1:=h1.inv.2 0 (by decide)
  simp only [evalQ,ldv]
  by_cases hg:Gd (st.i r).toNat
  · simp only [hg,if_true,w10,if_false]
    have hg':=hg
    unfold Gd at hg'
    have hsucc:(st.i r + 1).toNat=(st.i r).toNat + 1:=toNat_succ rfl (by lia)
    simp only [semXIR,runPrims_cons,runPrims_nil,Prim.run]
    refine h1.setE hd ?_ (by simp only [size_set]) ?_ fun x hx h1' h2' ↦ ?_
    · refine inv_of_frame h1.inv (by simp only [size_set]) fun i hi ↦ ?_
      rw [rd_set_ne (by lia),rd_set_ne (by lia),rd_set_ne (by lia)]
    · unfold rdE2 rdK
      simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne,hR,hc1,eval_add']
      rw [hz,hsucc]
      simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne,h1.rd_wv hg'.1,h1.rd_wv (show 256≤(st.i r).toNat + 1 by lia)]
    · have:x≠176:=by unfold Kp at hx; lia
      simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [rd_set_ne]
  · simp only [hg,if_true,if_false]
    show Rel inp (runPrims [.const d 0,.const (d + 1) 0] M1) _
    rw [← wK_zero']
    exact sim_cstE h1 hd
theorem sim_ldK (I:Array Word) {s:St} (h:Rel inp s.M st) {d r:ℕ} (hw:ER d∧IR r) (k:ℕ) :
    Rel inp (semXIR I (comp k (.ldK d r)) s).M (evalQ inp (.ldK d r) st):=by
  obtain ⟨hd,hr⟩:=hw
  have hd':=hd
  unfold ER at hd'
  have hr':160≤r∧r < 176:=hr
  obtain ⟨g1,g2,g3,g4⟩:=gPs_run h.inv hr'
  have h1:Rel inp (runPrims (gPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; lia) (by unfold Kp at ha; lia)
      (by unfold Kp at ha; lia)
  rw [h.ir r hr] at g1
  rw [comp,sem_seq,sem_blk_eq]
  generalize runPrims (gPs r) s.M=M1 at g1 g2 g3 g4 h1
  have hR:=h1.ir r hr
  rw [sem_ite]
  simp only [g1,hR]
  have hs:256≤M1.size:=h1.inv.1
  simp only [evalQ,ldk]
  by_cases hg:Gd (st.i r).toNat
  · simp only [hg,if_true,w10,if_false]
    have hg':=hg
    unfold Gd at hg'
    simp only [semXIR,runPrims_cons,runPrims_nil,Prim.run]
    refine h1.setE hd ?_ (by simp only [size_set]) ?_ fun x hx h1' h2' ↦ ?_
    · refine inv_of_frame h1.inv (by simp only [size_set]) fun i hi ↦ ?_
      rw [rd_set_ne (by lia),rd_set_ne (by lia)]
    · unfold rdE2 rdK
      simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne,hR,h1.rd_wv hg'.1]
      rfl
    · simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [rd_set_ne]
  · simp only [hg,if_true,if_false]
    show Rel inp (runPrims [.const d 0,.const (d + 1) 0] M1) _
    rw [← wK_zero']
    exact sim_cstE h1 hd
theorem sim_ldI (I:Array Word) {s:St} (h:Rel inp s.M st) {d r:ℕ} (hw:IR d∧IR r) (k:ℕ) :
    Rel inp (semXIR I (comp k (.ldI d r)) s).M (evalQ inp (.ldI d r) st):=by
  obtain ⟨hd,hr⟩:=hw
  have hd':=hd
  unfold IR at hd'
  have hr':160≤r∧r < 176:=hr
  obtain ⟨g1,g2,g3,g4⟩:=gPs_run h.inv hr'
  have h1:Rel inp (runPrims (gPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; lia) (by unfold Kp at ha; lia)
      (by unfold Kp at ha; lia)
  rw [h.ir r hr] at g1
  rw [comp,sem_seq,sem_blk_eq]
  generalize runPrims (gPs r) s.M=M1 at g1 g2 g3 g4 h1
  have hR:=h1.ir r hr
  rw [sem_ite]
  simp only [g1,hR]
  have hs:256≤M1.size:=h1.inv.1
  simp only [evalQ,ldw]
  by_cases hg:Gd (st.i r).toNat
  · simp only [hg,if_true,w10,if_false]
    have hg':=hg
    unfold Gd at hg'
    simp only [semXIR]
    refine h1.setI hd ?_ (by simp only [size_set]) ?_ fun x hx h1' ↦ ?_
    · refine inv_of_frame h1.inv (by simp only [size_set]) fun i hi ↦ ?_
      rw [rd_set_ne (by lia)]
    · simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [rd_set_self,
        rd_set_ne,hR,h1.rd_wv hg'.1]
    · simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [rd_set_ne]
  · simp only [hg,if_true,if_false]
    exact sim_setI h1 hd
theorem sim_stE (I:Array Word) {s:St} (h:Rel inp s.M st) {r d:ℕ} (hw:IR r∧ER d) (k:ℕ) :
    Rel inp (semXIR I (comp k (.stE r d)) s).M (evalQ inp (.stE r d) st):=by
  obtain ⟨hr,hd⟩:=hw
  have hd':=hd
  unfold ER at hd'
  have hr':160≤r∧r < 176:=hr
  obtain ⟨g1,g2,g3,g4⟩:=zPs_run h.inv hr'
  have h1:Rel inp (runPrims (zPs r) s.M) st :=
    h.frame g3 g4 fun a ha ↦ g2 a (by unfold Kp at ha; lia) (by unfold Kp at ha; lia)
      (by unfold Kp at ha; lia) (by unfold Kp at ha; lia)
  rw [h.ir r hr] at g1
  rw [comp,sem_seq,sem_blk_eq]
  generalize runPrims (zPs r) s.M=M1 at g1 g2 g3 g4 h1
  have hR:=h1.ir r hr
  rw [sem_ite]
  simp only [g1,hR]
  have hs:2 ^ 34≤M1.size:=h1.sz
  simp only [evalQ]
  by_cases hg:Zw (st.i r).toNat∧(st.i r).toNat % 2=0
  · simp only [hg,and_self,if_true,w10,if_false]
    have hz:=zw_lt hg.1
    set a:=(st.i r).toNat with ha
    have hra:rd M1 r=toWord a:=by rw [hR,ha,toWord_toNat]
    have hc4:cTmp=4:=rfl
    obtain ⟨q1,q2,q3⟩:=store_sem I ⟨M1,s.o⟩ h1.inv (p:=r) (v:=d) (x:=a)
      (by lia) (by lia) hra (by unfold regs; lia) (by lia) (by show a < M1.size; lia)
    have hs2:(semXIR I (.store r d) ⟨M1,s.o⟩).M.size=M1.size:=size_sem I _ _
    set s2:=semXIR I (.store r d) ⟨M1,s.o⟩
    have hz2:rd s2.M cOne=1:=q3.2 0 (by decide)
    have hr2:rd s2.M r=toWord a:=by rw [q2 r (by lia) (by lia)]; exact hra
    set s3:=semXIR I (.blk [.op .add 176 r cOne]) s2
    have hs3:s3.M.size=M1.size:=by rw [size_sem,hs2]
    have hi3:Inv s3.M:=inv_runPrims (fun p hp ↦ by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl <;> simp only [Prim.dst] <;> omega) q3
    have hsz2:2 ^ 34≤s2.M.size:=by rw [hs2]; exact hs
    have h176:rd s3.M 176=toWord (a + 1):=by
      show rd (runPrims [.op .add 176 r cOne] s2.M) 176=_
      simp (disch:=first | decide | (simp only [size_set]; omega) | omega) only [runPrims_cons,
        runPrims_nil,Prim.run,rd_set_self,hr2,hz2]
      simp [XOp.eval,toWord,BitVec.ofNat_add]
    have f3 : ∀ x,x≠176→ rd s3.M x=rd s2.M x:=fun x hx ↦ by
      show rd (runPrims [.op .add 176 r cOne] s2.M) x=_
      simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    obtain ⟨p1,p2,p3⟩:=store_sem I s3 hi3 (p:=176) (v:=d + 1) (x:=a + 1)
      (by lia) (by lia) h176 (by unfold regs; lia) (by lia) (by rw [hs3]; lia)
    show Rel inp (semXIR I (.store 176 (d + 1)) s3).M _
    refine h1.setZ hg.1 hg.2 p3 (by rw [size_sem,hs3]) ?_ fun x hx hx1 hx2 ↦ ?_
    · rw [← h1.er d hd]
      unfold rdE2 rdK
      rw [p1,p2 a (by lia) (by lia),f3 a (by lia),q1,f3 (d + 1) (by lia),
        q2 (d + 1) (by lia) (by lia)]
    · have:x≠176:=by unfold Kp at hx; lia
      have:x≠cTmp:=by unfold Kp at hx; lia
      rw [p2 x hx2 (by assumption),f3 x (by assumption),q2 x hx1 (by assumption)]
  · simp only [hg,if_false]
    exact h1
theorem sim (I:Array Word) : ∀ (c:Q) (k:ℕ) (s:St) (st:QS),WFQ k c→Rel inp s.M st →
    Rel inp (semXIR I (comp k c) s).M (evalQ inp c st)
  | .mulE ..,k,s,_,hw,h => by simp only [comp,sem_blk_eq]; exact sim_mulE h hw
  | .addE ..,k,s,_,hw,h => by simp only [comp,sem_blk_eq]; exact sim_addE h hw
  | .invE ..,k,s,_,hw,h => by simp only [comp,sem_blk_eq]; exact sim_invE h hw
  | .movE ..,k,s,_,hw,h => by simp only [comp,sem_blk_eq]; exact sim_movE h hw
  | .cstE ..,k,s,_,hw,h => by simp only [comp,sem_blk_eq]; exact sim_cstE h hw
  | .ptE ..,k,_,_,hw,h => sim_ptE I h hw k
  | .ldE ..,k,_,_,hw,h => sim_ldE I h hw k
  | .ldK ..,k,_,_,hw,h => sim_ldK I h hw k
  | .ldI ..,k,_,_,hw,h => sim_ldI I h hw k
  | .stE ..,k,_,_,hw,h => sim_stE I h hw k
  | .setI ..,k,s,_,hw,h => by simp only [comp,sem_blk_eq]; exact sim_setI h hw
  | .opI ..,k,s,_,hw,h => by simp only [comp,sem_blk_eq]; exact sim_opI h hw
  | .imI ..,k,s,_,hw,h => by simp only [comp,sem_blk_eq]; exact sim_imI h hw
  | .seq p q,k,s,st,hw,h => sim I q k _ _ hw.2 (sim I p k s st hw.1 h)
  | .ite r p q,k,s,st,hw,h => by
    rw [comp,sem_ite]
    simp only [evalQ,h.ir r hw.1]
    split_ifs
    · exact sim I q k s st hw.2.2 h
    · exact sim I p k s st hw.2.1 h
  | .loop n b,k,s,st,hw,h => by
    obtain ⟨hk,hn,hb⟩:=hw
    rw [comp,sem_seq,sem_blk_eq]
    have hs:256≤s.M.size:=h.inv.1
    have h1:Rel inp (runPrims [.const (183 + 2 * k) (toWord n)] s.M) st :=
      h.frame (inv_runPrims (fun p hp ↦ by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl <;> simp only [Prim.dst] <;> omega) h.inv) (size_runPrims _ _)
        fun a ha ↦ rd_runPrims_of_not_writes (fun p hp ↦ by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl <;> simp only [Prim.dst]; unfold Kp at ha; lia) _
    have hN:rd (runPrims [.const (183 + 2 * k) (toWord n)] s.M) (183 + 2 * k)=toWord n:=by
      simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
    generalize runPrims [.const (183 + 2 * k) (toWord n)] s.M=M1 at h1 hN
    simp only [evalQ]
    refine loopK_run I (comp (k + 1) b) (fun j s' ↦ Rel inp s'.M ((evalQ inp b)^[j] st)) ⟨M1,s.o⟩
      h1.inv (by lia) (by unfold regs; lia) (by lia) hN hn ?_ ?_
    · exact h1.frame (inv_entryK h1.inv (by lia)) (size_entryK ..) fun a ha ↦
        entryK_frame _ (by unfold Kp at ha; lia) (by unfold Kp cTmp at *; lia)
    · intro j s' _ hP
      rw [Function.iterate_succ_apply']
      have h2:=sim I b (k + 1) s' _ hb hP
      exact h2.frame (inv_decS h2.inv (by lia)) (size_decS ..) fun a ha ↦
        rd_decS (by unfold Kp at ha; lia) _
end Cases
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD
def wrI:Q→ℕ→Bool
  | .ldI d _,r => d == r
  | .setI d _,r => d == r
  | .opI _ d _ _,r => d == r
  | .imI d _,r => d == r
  | .seq p q,r => wrI p r || wrI q r
  | .ite _ p q,r => wrI p r || wrI q r
  | .loop _ b,r => wrI b r
  | _,_ => false
def wrE:Q→ℕ→Bool
  | .mulE d _ _,a => d == a
  | .addE d _ _,a => d == a
  | .invE d _,a => d == a
  | .movE d _,a => d == a
  | .cstE d _ _,a => d == a
  | .ptE d _,a => d == a
  | .ldE d _,a => d == a
  | .ldK d _,a => d == a
  | .seq p q,a => wrE p a || wrE q a
  | .ite _ p q,a => wrE p a || wrE q a
  | .loop _ b,a => wrE b a
  | _,_ => false
def hasSt:Q→Bool
  | .stE .. => true
  | .seq p q => hasSt p || hasSt q
  | .ite _ p q => hasSt p || hasSt q
  | .loop _ b => hasSt b
  | _ => false
variable {inp:ℕ→Word}
def At (P:QS→Prop) (y:QS):Prop:=P y
theorem iterate_inv {α:Type} (f:α→α) (P:α→Prop) (h : ∀ x,P x→P (f x)) :
    ∀ n x,P x→P (f^[n] x)
  | 0,_,hx => hx
  | n + 1,x,hx => by rw [Function.iterate_succ_apply']; exact h _ (iterate_inv f P h n x hx)
theorem i_of_wrI {r:ℕ} : ∀ (c:Q) (st:QS),wrI c r=false→(evalQ inp c st).i r=st.i r
  | .mulE ..,_,_ | .addE ..,_,_ | .invE ..,_,_ | .movE ..,_,_ | .cstE ..,_,_
  | .ptE ..,_,_ | .ldE ..,_,_ | .ldK ..,_,_ => rfl
  | .stE ..,st,_ => by simp only [evalQ]; split <;> rfl
  | .ldI d _,_,h | .setI d _,_,h | .opI _ d _ _,_,h | .imI d _,_,h => by
    simp only [wrI,beq_eq_false_iff_ne] at h
    simp only [evalQ]; exact Function.update_of_ne (Ne.symm h) _ _
  | .seq p q,st,h => by
    simp only [wrI,Bool.or_eq_false_iff] at h
    simp only [evalQ]; rw [i_of_wrI q _ h.2,i_of_wrI p _ h.1]
  | .ite _ p q,st,h => by
    simp only [wrI,Bool.or_eq_false_iff] at h
    simp only [evalQ]; split
    · exact i_of_wrI q _ h.2
    · exact i_of_wrI p _ h.1
  | .loop n b,st,h => by
    simp only [wrI] at h
    simp only [evalQ]
    exact iterate_inv _ (fun x:QS ↦ x.i r=st.i r) (fun x hx ↦ (i_of_wrI b x h).trans hx) n st rfl
theorem e_of_wrE {a:ℕ} : ∀ (c:Q) (st:QS),wrE c a=false→(a < 256∨hasSt c=false) →
    (evalQ inp c st).e a=st.e a
  | .ldI ..,_,_,_ | .setI ..,_,_,_ | .opI ..,_,_,_ | .imI ..,_,_,_ => rfl
  | .stE r d,st,_,h => by
    simp only [evalQ]; split
    · rename_i hz
      have:=zw_lt hz.1
      rcases h with h | h
      · exact Function.update_of_ne (by lia) _ _
      · simp [hasSt] at h
    · rfl
  | .mulE d _ _,_,h,_ | .addE d _ _,_,h,_ | .invE d _,_,h,_ | .movE d _,_,h,_
  | .cstE d _ _,_,h,_ | .ptE d _,_,h,_ | .ldE d _,_,h,_ | .ldK d _,_,h,_ => by
    simp only [wrE,beq_eq_false_iff_ne] at h
    simp only [evalQ]; exact Function.update_of_ne (Ne.symm h) _ _
  | .seq p q,st,h,h' => by
    simp only [wrE,Bool.or_eq_false_iff] at h
    simp only [hasSt,Bool.or_eq_false_iff] at h'
    simp only [evalQ]
    rw [e_of_wrE q _ h.2 (h'.imp id And.right),e_of_wrE p _ h.1 (h'.imp id And.left)]
  | .ite _ p q,st,h,h' => by
    simp only [wrE,Bool.or_eq_false_iff] at h
    simp only [hasSt,Bool.or_eq_false_iff] at h'
    simp only [evalQ]; split
    · exact e_of_wrE q _ h.2 (h'.imp id And.right)
    · exact e_of_wrE p _ h.1 (h'.imp id And.left)
  | .loop n b,st,h,h' => by
    simp only [wrE] at h
    simp only [hasSt] at h'
    simp only [evalQ]
    exact iterate_inv _ (fun x:QS ↦ x.e a=st.e a) (fun x hx ↦ (e_of_wrE b x h h').trans hx) n st rfl
theorem toWord_add (a b:ℕ):toWord a + toWord b=toWord (a + b):=(BitVec.ofNat_add a b).symm
theorem toWord_mul (a b:ℕ):toWord a * toWord b=toWord (a * b):=(BitVec.ofNat_mul a b).symm
theorem tn {a:ℕ} (h:a < 2 ^ 64):(toWord a).toNat=a:=Nat.mod_eq_of_lt h
theorem xor_toWord_eq {a b:ℕ} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) :
    (toWord a ^^^ toWord b)=0↔a=b:=by
  constructor
  · intro h
    have:=congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 h)
    rwa [tn ha,tn hb] at this
  · rintro rfl; exact BitVec.xor_self
theorem wK_inj' (x:K):wK x.toBitVec=x:=BF64.toBitVec_injective (wK_toBitVec _)
theorem wK_eq_zero' {w:Word}:wK w=0↔w=0:=by
  constructor
  · intro h; rw [← wK_toBitVec w,h]; rfl
  · rintro rfl; rfl
def inc (r:ℕ):Q := .seq (.setI 174 1) (.opI .add r r 174)
def forQ (r n:ℕ) (b:Q):Q := .seq (.setI r 0) (.loop n (.seq b (inc r)))
def setIs (st:QS) (r:ℕ) (w:Word):QS:={ st with i:=Function.update st.i r w }
theorem inc_eval (y:QS) {r:ℕ} (h174:r≠174) (h4:4≤r) :
    evalQ inp (inc r) y=setIs (setIs y 174 1) r (y.i r + 1):=by
  simp only [inc,evalQ,iv,setIs,if_neg (show ¬ r < 4 by omega),if_neg (show ¬ (174:ℕ) < 4 by omega),
    Function.update_self,Function.update_of_ne h174]
  rfl
theorem toWord_succ (j:ℕ):toWord j + 1=toWord (j + 1):=toWord_add j 1
theorem forQ_spec {r n:ℕ} {b:Q} (hr:wrI b r=false) (h174:r≠174) (h4:4≤r)
    (hn:n < 2 ^ 64) (P:ℕ→QS→Prop)
    (hst : ∀ j st w1 w2,P j st→P j (setIs (setIs st 174 w1) r w2))
    (st:QS) (h0:P 0 st)
    (hs : ∀ j < n,∀ st',st'.i r=toWord j→P j st'→At (P (j + 1)) (evalQ inp b st')) :
    P n (evalQ inp (forQ r n b) st)∧(evalQ inp (forQ r n b) st).i r=toWord n:=by
  simp only [forQ,evalQ]
  suffices H : ∀ j≤n,P j ((evalQ inp (.seq b (inc r)))^[j] (setIs st r 0)) ∧
      ((evalQ inp (.seq b (inc r)))^[j] (setIs st r 0)).i r=toWord j from H n le_rfl
  intro j hj
  induction j with
  | zero =>
    refine ⟨?_,by simp [setIs]; rfl⟩
    have:=hst 0 st (st.i 174) 0 h0
    simp only [setIs,Function.update_eq_self] at this
    exact this
  | succ j ih =>
    obtain ⟨h1,h2⟩:=ih (by lia)
    rw [Function.iterate_succ_apply']
    generalize (evalQ inp (.seq b (inc r)))^[j] (setIs st r 0)=x at h1 h2
    have hb:=hs j (by lia) x h2 h1
    have hbi:(evalQ inp b x).i r=toWord j:=(i_of_wrI b x hr).trans h2
    simp only [evalQ]
    rw [inc_eval _ h174 h4,hbi,toWord_succ]
    exact ⟨hst (j + 1) _ 1 _ hb,by simp [setIs]⟩
def adr (d base m r:ℕ):Q :=
  .seq (.setI 174 (toWord m)) (.seq (.opI .mul d 174 r) (.seq (.setI 174 (toWord base)) (.opI .add d d 174)))
def adr2 (d base m1 r1 m2 r2:ℕ):Q :=
  .seq (adr d base m1 r1) (.seq (.setI 174 (toWord m2)) (.seq (.opI .mul 173 174 r2) (.opI .add d d 173)))
theorem adr_i {d base m r j:ℕ} (st:QS) (hr:st.i r=toWord j) (hd:4≤d) (hd':d≠174)
    (hr4:4≤r) (hr':r≠174) :
    (evalQ inp (adr d base m r) st).i=Function.update (Function.update st.i 174 (toWord base)) d
      (toWord (m * j + base)):=by
  simp only [adr,evalQ,iv]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp only [Function.update_self,Function.update_of_ne hd',Function.update_of_ne (Ne.symm hd'),
    Function.update_of_ne hr',hr,toWord_mul,toWord_add]
  funext x
  by_cases h1:x=d
  · subst h1; simp only [Function.update_self]; show toWord m * toWord j + toWord base=_
    rw [toWord_mul,toWord_add]
  · by_cases h2:x=174
    · subst h2; simp [Function.update_of_ne (Ne.symm hd')]
    · simp [Function.update_of_ne h1,Function.update_of_ne h2]
theorem adr_e (d base m r:ℕ) (st:QS):(evalQ inp (adr d base m r) st).e=st.e:=rfl
theorem adr_eval {d base m r:ℕ} (st:QS) (hd:4≤d) (hd':d≠174) (hr4:4≤r) (hr':r≠174) :
    evalQ inp (adr d base m r) st =
      setIs (setIs st 174 (toWord base)) d (toWord m * st.i r + toWord base):=by
  simp only [adr,evalQ,iv,setIs]
  rw [if_neg (by lia),if_neg (by lia),if_neg (by lia),if_neg (by lia)]
  congr 1
  funext x
  by_cases h1:x=d
  · subst h1
    simp only [Function.update_self,Function.update_of_ne hd']
    rw [Function.update_of_ne hr']; rfl
  · by_cases h2:x=174
    · subst h2; simp [Function.update_of_ne (Ne.symm hd')]
    · simp [Function.update_of_ne h1,Function.update_of_ne h2]
theorem adr2_eval {d base m1 r1 m2 r2:ℕ} (st:QS) (hd:4≤d) (hd':d≠174) (hd'':d≠173)
    (hr4:4≤r1) (hr1:r1≠174) (hr2:4≤r2) (h1:r2≠174) (h2:r2≠d) (h3:r2≠173) :
    evalQ inp (adr2 d base m1 r1 m2 r2) st =
      setIs (setIs (setIs st 174 (toWord m2)) 173 (toWord m2 * st.i r2)) d
        (toWord m1 * st.i r1 + toWord base + toWord m2 * st.i r2):=by
  simp only [adr2,evalQ]
  rw [adr_eval st hd hd' hr4 hr1]
  simp only [evalQ,iv,setIs]
  rw [if_neg (by lia),if_neg (by lia),if_neg (by lia)]
  simp only [Function.update_self,Function.update_of_ne h1,Function.update_of_ne h2,
    Function.update_of_ne hd',Function.update_of_ne (Ne.symm hd''),Function.update_of_ne hd'',
    Function.update_of_ne h3]
  congr 1
  funext x
  by_cases e1:x=d
  · subst e1; simp [Function.update_of_ne hd',Function.update_of_ne hd'']; rfl
  · by_cases e2:x=173
    · subst e2; simp [Function.update_of_ne (Ne.symm hd''),Function.update_of_ne (show (173:ℕ)≠174 by decide)]; rfl
    · by_cases e3:x=174
      · subst e3; simp [Function.update_of_ne (Ne.symm hd')]
      · simp [Function.update_of_ne e1,Function.update_of_ne e2,Function.update_of_ne e3]
@[simp] theorem setIs_e (st:QS) (r:ℕ) (w:Word):(setIs st r w).e=st.e:=rfl
@[simp] theorem setIs_i (st:QS) (r:ℕ) (w:Word):(setIs st r w).i=Function.update st.i r w:=rfl
def inE (inp:ℕ→Word) (a:ℕ):E2:=⟨wK (inp a),wK (inp (a + 1))⟩
theorem ldv_inp {st:QS} {a:ℕ} (hg:Gd a) (h0 : ¬ Zw a) (h1 : ¬ Zw (a + 1)):ldv inp st a=inE inp a:=by
  simp only [ldv,wv,if_pos hg,if_neg h0,if_neg h1,inE]
theorem ldv_zone {st:QS} {a:ℕ} (hz:Zw a) (he:a % 2=0):ldv inp st a=st.e a:=by
  have:=zw_lt hz
  have h1:Zw (a + 1):=by unfold Zw at *; lia
  simp only [ldv,wv,if_pos (show Gd a by unfold Gd; lia),if_pos hz,if_pos he,if_pos h1,
    if_neg (show ¬ (a + 1) % 2=0 by lia),show a + 1 - 1=a by lia,wK_inj']
theorem ldk_inp {st:QS} {a:ℕ} (hg:Gd a) (h0 : ¬ Zw a):ldk inp st a=⟨wK (inp a),0⟩:=by
  simp only [ldk,wv,if_pos hg,if_neg h0]
theorem ldw_inp {st:QS} {a:ℕ} (hg:Gd a) (h0 : ¬ Zw a):ldw inp st a=inp a:=by
  simp only [ldw,wv,if_pos hg,if_neg h0]
theorem stE_eval {st:QS} {r d a:ℕ} (hr:(st.i r).toNat=a) (hz:Zw a) (he:a % 2=0) :
    evalQ inp (.stE r d) st={ st with e:=Function.update st.e a (st.e d) }:=by
  simp only [evalQ,hr,hz,he,and_self,if_true]
theorem ev_seq (p q:Q) (st:QS):evalQ inp (.seq p q) st=evalQ inp q (evalQ inp p st):=rfl
theorem ev_mulE (d a b:ℕ) (st:QS) :
    evalQ inp (.mulE d a b) st={ st with e:=Function.update st.e d (st.e a * st.e b) }:=rfl
theorem ev_addE (d a b:ℕ) (st:QS) :
    evalQ inp (.addE d a b) st={ st with e:=Function.update st.e d (st.e a + st.e b) }:=rfl
theorem ev_cstE (d:ℕ) (w0 w1:Word) (st:QS) :
    evalQ inp (.cstE d w0 w1) st={ st with e:=Function.update st.e d ⟨wK w0,wK w1⟩ }:=rfl
theorem ev_ldE (d r:ℕ) (st:QS) :
    evalQ inp (.ldE d r) st={ st with e:=Function.update st.e d (ldv inp st (st.i r).toNat) }:=rfl
theorem ev_ldK (d r:ℕ) (st:QS) :
    evalQ inp (.ldK d r) st={ st with e:=Function.update st.e d (ldk inp st (st.i r).toNat) }:=rfl
theorem ev_ldI (d r:ℕ) (st:QS) :
    evalQ inp (.ldI d r) st=setIs st d (ldw inp st (st.i r).toNat):=rfl
theorem ev_ite (r:ℕ) (p q:Q) (st:QS) :
    evalQ inp (.ite r p q) st=if st.i r=0 then evalQ inp q st else evalQ inp p st:=rfl
theorem sq {P R:QS→Prop} {p q:Q} {x:QS} (h:R (evalQ inp p x)) (k : ∀ y,R y→At P (evalQ inp q y)) :
    At P (evalQ inp (.seq p q) x):=k _ h
theorem sq1 {P R:QS→Prop} {p:Q} {x:QS} (h:R (evalQ inp p x)) (k : ∀ y,R y→P y) :
    At P (evalQ inp p x):=k _ h
def FA (x:QS) (d:ℕ) (w:Word) (y:QS):Prop :=
  y.e=x.e∧y.i d=w ∧ ∀ r',r'≠d→ r'≠173→ r'≠174→y.i r'=x.i r'
theorem F_adr (x:QS) {d base m r j:ℕ} (hx:x.i r=toWord j) (hd:4≤d) (hd':d≠174) (hr4:4≤r)
    (hr':r≠174):FA x d (toWord (m * j + base)) (evalQ inp (adr d base m r) x):=by
  rw [adr_eval x hd hd' hr4 hr']
  refine ⟨rfl,?_,fun r' h1 _ h2 ↦ ?_⟩
  · simp only [setIs_i,Function.update_self,hx,toWord_mul,toWord_add]
  · simp only [setIs_i,Function.update_of_ne h1,Function.update_of_ne h2]
theorem F_adr2 (x:QS) {d base m1 r1 m2 r2 j1 j2:ℕ} (hx1:x.i r1=toWord j1) (hx2:x.i r2=toWord j2)
    (hd:4≤d) (hd':d≠174) (hd'':d≠173) (hr4:4≤r1) (hr1:r1≠174) (hr2:4≤r2)
    (h1:r2≠174) (h2:r2≠d) (h3:r2≠173) :
    FA x d (toWord (m1 * j1 + base + m2 * j2)) (evalQ inp (adr2 d base m1 r1 m2 r2) x):=by
  rw [adr2_eval x hd hd' hd'' hr4 hr1 hr2 h1 h2 h3]
  refine ⟨rfl,?_,fun r' e1 e2 e3 ↦ ?_⟩
  · simp only [setIs_i,Function.update_self,hx1,hx2,toWord_mul,toWord_add]
  · simp only [setIs_i,Function.update_of_ne e1,Function.update_of_ne e2,Function.update_of_ne e3]
def FE (x:QS) (d:ℕ) (v:E2) (y:QS):Prop:=y.i=x.i∧y.e d=v ∧ ∀ c,c≠d→y.e c=x.e c
theorem F_E {x:QS} {d:ℕ} {v:E2}:FE x d v { x with e:=Function.update x.e d v } :=
  ⟨rfl,Function.update_self ..,fun _ h ↦ Function.update_of_ne h ..⟩
theorem F_mulE (x:QS) (d a b:ℕ):FE x d (x.e a * x.e b) (evalQ inp (.mulE d a b) x):=F_E
theorem F_addE (x:QS) (d a b:ℕ):FE x d (x.e a + x.e b) (evalQ inp (.addE d a b) x):=F_E
theorem F_invE (x:QS) (d a:ℕ):FE x d (x.e a)⁻¹ (evalQ inp (.invE d a) x):=F_E
theorem F_movE (x:QS) (d a:ℕ):FE x d (x.e a) (evalQ inp (.movE d a) x):=F_E
theorem F_cstE (x:QS) (d:ℕ) (w0 w1:Word):FE x d ⟨wK w0,wK w1⟩ (evalQ inp (.cstE d w0 w1) x):=F_E
theorem F_ptE (x:QS) (d r:ℕ) {a:ℕ} (hx:x.i r=toWord a) (ha:a < 2 ^ 64) :
    FE x d ⟨Lvm6.Subfield32.point a,0⟩ (evalQ inp (.ptE d r) x):=by
  show FE x d _ { x with e:=Function.update x.e d ⟨Lvm6.Subfield32.point (x.i r).toNat,0⟩ }
  rw [hx,tn ha]; exact F_E
theorem F_ldE (x:QS) (d r:ℕ) {a:ℕ} (hx:x.i r=toWord a) (ha:a < 2 ^ 64) :
    FE x d (ldv inp x a) (evalQ inp (.ldE d r) x):=by
  show FE x d _ { x with e:=Function.update x.e d (ldv inp x (x.i r).toNat) }
  rw [hx,tn ha]; exact F_E
theorem F_ldK (x:QS) (d r:ℕ) {a:ℕ} (hx:x.i r=toWord a) (ha:a < 2 ^ 64) :
    FE x d (ldk inp x a) (evalQ inp (.ldK d r) x):=by
  show FE x d _ { x with e:=Function.update x.e d (ldk inp x (x.i r).toNat) }
  rw [hx,tn ha]; exact F_E
def FI (x:QS) (d:ℕ) (w:Word) (y:QS):Prop:=y.e=x.e∧y.i d=w ∧ ∀ r,r≠d→y.i r=x.i r
theorem F_I {x:QS} {d:ℕ} {w:Word}:FI x d w (setIs x d w) :=
  ⟨rfl,Function.update_self ..,fun _ h ↦ Function.update_of_ne h ..⟩
theorem F_setI (x:QS) (d:ℕ) (w:Word):FI x d w (evalQ inp (.setI d w) x):=F_I
theorem F_ldI (x:QS) (d r:ℕ) {a:ℕ} (hx:x.i r=toWord a) (ha:a < 2 ^ 64) :
    FI x d (ldw inp x a) (evalQ inp (.ldI d r) x):=by
  show FI x d _ (setIs x d (ldw inp x (x.i r).toNat))
  rw [hx,tn ha]; exact F_I
theorem F_opI (x:QS) (o:XOp) (d a b:ℕ) (ha:4≤a) (hb:4≤b) :
    FI x d (o.eval (x.i a) (x.i b)) (evalQ inp (.opI o d a b) x):=by
  show FI x d _ (setIs x d (o.eval (iv x a) (iv x b)))
  simp only [iv,if_neg (show ¬ a < 4 by lia),if_neg (show ¬ b < 4 by lia)]
  exact F_I
theorem F_imI (x:QS) (r d:ℕ):FI x r (x.e d).im.toBitVec (evalQ inp (.imI r d) x):=F_I
theorem F_stE (x:QS) (r d:ℕ) {a:ℕ} (hx:x.i r=toWord a) (ha:a < 2 ^ 64) (hz:Zw a)
    (he:a % 2=0):FE x a (x.e d) (evalQ inp (.stE r d) x):=by
  have:(x.i r).toNat=a:=by rw [hx,tn ha]
  rw [stE_eval this hz he]
  exact F_E
theorem F_ite {R:QS→Prop} {r:ℕ} {p q:Q} {x:QS} (h1:x.i r≠0→R (evalQ inp p x))
    (h2:x.i r=0→R (evalQ inp q x)):R (evalQ inp (.ite r p q) x):=by
  rw [ev_ite]; split
  · exact h2 ‹_›
  · exact h1 ‹_›
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset
                            def tA:ℕ:=8400100000
                               def tC:ℕ:=8400100064
                       def wB2:ℕ:=2617245696
                                 def aX:ℕ:=8400000000
                                 def aW:ℕ:=8400001024
                                   def aXs:ℕ:=8300000000
                          def aS:ℕ:=33600000
                           def aV:ℕ:=33601000
                               def aSt:ℕ:=8400002048
def sPow:Q := .seq (.cstE 28 1 0) (forQ 164 16 (.seq (adr 170 tA 2 164) (.seq (.stE 170 28) (.mulE 28 28 26))))
variable {inp:ℕ→Word}
theorem cst_one:(⟨wK 1,wK 0⟩:E2)=1:=rfl
theorem sPow_spec (st:QS) :
    (∀ ℓ < 16,(evalQ inp sPow st).e (tA + 2 * ℓ)=st.e 26 ^ ℓ) ∧
      ∀ a,a≠28 → ¬ (tA≤a∧a < tA + 32)→(evalQ inp sPow st).e a=st.e a:=by
  rw [sPow,ev_seq,ev_cstE]
  have:=forQ_spec (inp:=inp) (r:=164) (n:=16)
    (b := .seq (adr 170 tA 2 164) (.seq (.stE 170 28) (.mulE 28 28 26))) (by decide) (by decide) (by decide)
    (by decide)
    (fun j x ↦ x.e 28=st.e 26 ^ j∧(∀ ℓ < j,x.e (tA + 2 * ℓ)=st.e 26 ^ ℓ) ∧
      ∀ a,a≠28 → ¬ (tA≤a∧a < tA + 2 * j)→x.e a=st.e a)
    (fun _ _ _ _ h ↦ h) { st with e:=Function.update st.e 28 ⟨wK 1,wK 0⟩ } ?_ ?_
  · obtain ⟨⟨-,h1,h2⟩,-⟩:=this
    exact ⟨h1,fun a h h' ↦ h2 a h (by lia)⟩
  · dsimp only
    exact ⟨by rw [Function.update_self,pow_zero]; exact cst_one,fun ℓ h ↦ absurd h (by lia),
      fun a h _ ↦ Function.update_of_ne h _ _⟩
  · rintro j hj x hx ⟨h1,h2,h3⟩
    unfold At
    rw [ev_seq,ev_seq]
    rw [adr_eval x (by decide) (by decide) (by decide) (by decide)]
    rw [stE_eval (a:=2 * j + tA) (by simp [hx,toWord_mul,toWord_add,tn (show 2 * j + tA < 2 ^ 64 by
      unfold tA; lia)]) (by unfold Zw tA; lia) (by unfold tA; lia)]
    have e26:x.e 26=st.e 26:=h3 26 (by decide) (by unfold tA; lia)
    rw [ev_mulE]
    dsimp only
    simp only [setIs_e]
    refine ⟨?_,fun ℓ hℓ ↦ ?_,fun a ha ha' ↦ ?_⟩
    · rw [Function.update_self,Function.update_of_ne (by unfold tA; lia),Function.update_of_ne
        (by unfold tA; lia),h1,e26,pow_succ]
    · rw [Function.update_of_ne (by unfold tA; lia)]
      by_cases e:ℓ=j
      · subst e; rw [show tA + 2 * ℓ=2 * ℓ + tA by lia,Function.update_self,h1]
      · rw [Function.update_of_ne (by lia),h2 ℓ (by lia)]
    · rw [Function.update_of_ne ha,Function.update_of_ne (by lia),h3 a ha (by lia)]
def sDot (tab:ℕ):Q :=
  .seq (.cstE 34 0 0) (forQ 164 16 (.seq (adr2 170 wB2 32 169 2 164) (.seq (.ldE 36 170)
    (.seq (adr 171 tab 2 164) (.seq (.ldE 38 171) (.seq (.mulE 36 36 38) (.addE 34 34 36)))))))
def Gw (inp:ℕ→Word) (q ℓ:ℕ):E2:=inE inp (wB2 + 2 * (q * 16 + ℓ))
theorem cst_zero:(⟨wK 0,wK 0⟩:E2)=0:=rfl
theorem ev_stE (r d:ℕ) (st:QS):evalQ inp (.stE r d) st=if Zw (st.i r).toNat∧(st.i r).toNat % 2=0 then
    { st with e:=Function.update st.e (st.i r).toNat (st.e d) } else st:=rfl
theorem sDot_spec (st:QS) {tab q:ℕ} (htab:Zw tab∧Zw (tab + 31)∧tab % 2=0)
    (hq:st.i 169=toWord q) (hq':q < 2 ^ 22) :
    (evalQ inp (sDot tab) st).e 34 = ∑ ℓ∈range 16,Gw inp q ℓ * st.e (tab + 2 * ℓ):=by
  rw [sDot,ev_seq,ev_cstE]
  have hz:=zw_lt htab.1
  have ht : ∀ ℓ < 16,Zw (tab + 2 * ℓ):=fun ℓ hℓ ↦ by unfold Zw at *; lia
  have:=forQ_spec (inp:=inp) (r:=164) (n:=16)
    (b := .seq (adr2 170 wB2 32 169 2 164) (.seq (.ldE 36 170)
      (.seq (adr 171 tab 2 164) (.seq (.ldE 38 171) (.seq (.mulE 36 36 38) (.addE 34 34 36))))))
    (by simp [wrI,adr,adr2]) (by decide) (by decide) (by decide)
    (fun j x ↦ x.e 34 = ∑ ℓ∈range j,Gw inp q ℓ * st.e (tab + 2 * ℓ)∧x.i 169=toWord q ∧
      ∀ ℓ < 16,x.e (tab + 2 * ℓ)=st.e (tab + 2 * ℓ))
    (fun _ _ _ _ h ↦ ⟨h.1,by simp only [setIs_i]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact h.2.1,h.2.2⟩)
    { st with e:=Function.update st.e 34 ⟨wK 0,wK 0⟩ } ?_ ?_
  · exact this.1.1
  · dsimp only
    refine ⟨by rw [Function.update_self,sum_range_zero]; exact cst_zero,hq,fun ℓ hℓ ↦ ?_⟩
    rw [Function.update_of_ne (by lia)]
  · rintro j hj x hx ⟨h1,h2,h3⟩
    have a1:32 * q + wB2 + 2 * j < 2 ^ 64:=by unfold wB2; lia
    have a2:2 * j + tab < 2 ^ 64:=by lia
    have hz2:Zw (2 * j + tab):=by rw [show 2 * j + tab=tab + 2 * j by lia]; exact ht j hj
    refine sq (F_adr2 x h2 hx (d:=170) (base:=wB2) (m1:=32) (m2:=2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y1 ⟨e1,i1,f1⟩ ↦ ?_
    refine sq (F_ldE y1 36 170 i1 a1) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
    have hx2:y2.i 164=toWord j:=by rw [i2,f1 164 (by decide) (by decide) (by decide)]; exact hx
    refine sq (F_adr y2 hx2 (d:=171) (base:=tab) (m:=2) (by decide) (by decide) (by decide) (by decide))
      fun y3 ⟨e3,i3,f3⟩ ↦ ?_
    refine sq (F_ldE y3 38 171 i3 a2) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
    refine sq (F_mulE y4 36 36 38) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
    refine sq1 (F_addE y5 34 34 36) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
    have fr : ∀ c,c≠34→c≠36→c≠38→y6.e c=x.e c:=fun c h1 h2 h3 ↦ by
      rw [f6 c h1,f5 c h2,f4 c h3,e3,f2 c h2,e1]
    have hg:Gd (32 * q + wB2 + 2 * j):=by unfold Gd wB2; lia
    have v2:y2.e 36=Gw inp q j:=by
      rw [e2,ldv_inp hg (by unfold Zw wB2; lia) (by unfold Zw wB2; lia),Gw,
        show wB2 + 2 * (q * 16 + j)=32 * q + wB2 + 2 * j by ring]
    have v4:y4.e 38=st.e (tab + 2 * j):=by
      rw [e4,ldv_zone hz2 (by lia),e3,f2 _ (by lia),e1,show 2 * j + tab=tab + 2 * j by lia,h3 j hj]
    refine ⟨?_,?_,fun ℓ hℓ ↦ ?_⟩
    · rw [e6,f5 34 (by decide),e5,f4 34 (by decide),f4 36 (by decide),v4,e3,f2 34 (by decide),v2,e1,h1,
        sum_range_succ]
    · rw [i6,i5,i4,f3 169 (by decide) (by decide) (by decide),i2,f1 169 (by decide) (by decide) (by decide)]
      exact h2
    · have:=ht ℓ hℓ
      have:=zw_lt this
      rw [fr _ (by lia) (by lia) (by lia),h3 ℓ hℓ]
def sXi:Q := .seq (adr 166 aS 4 160) (.seq (.ldE 24 166) (.seq (.imI 165 24) (.ite 165 (.setI 173 0) (.cstE 24 0 1))))
def sAl:Q := .seq (adr 166 (aS + 2) 4 160) (.ldE 26 166)
def xiM (inp:ℕ→Word) (l:ℕ):E2:=if (inE inp (aS + 4 * l)).im≠0 then inE inp (aS + 4 * l) else ⟨wK 0,wK 1⟩
theorem im_bits {x:E2}:x.im.toBitVec=0↔x.im=0:=by
  constructor
  · intro h; rw [← wK_inj' x.im,h]; rfl
  · intro h; rw [h]; rfl
theorem sXi_spec (x:QS) {l:ℕ} (hl:l < 80) (hx:x.i 160=toWord l) :
    At (fun y ↦ y.e 24=xiM inp l∧(∀ c,c≠24→y.e c=x.e c) ∧
      ∀ r,r≠165→ r≠166→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp sXi x):=by
  have a1:4 * l + aS < 2 ^ 64:=by unfold aS; lia
  unfold sXi
  refine sq (F_adr x hx (d:=166) (base:=aS) (m:=4) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ldE y1 24 166 i1 a1) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine sq (F_imI y2 165 24) fun y3 ⟨e3,i3,f3⟩ ↦ ?_
  have v:y2.e 24=inE inp (aS + 4 * l):=by
    rw [e2,ldv_inp (by unfold Gd aS; lia) (by unfold Zw aS; lia) (by unfold Zw aS; lia),
      show 4 * l + aS=aS + 4 * l by lia]
  refine F_ite (fun h ↦ sq1 (F_setI y3 173 0) fun y4 ⟨e4,i4,f4⟩ ↦ ?_)
    fun h ↦ sq1 (F_cstE y3 24 0 1) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
  · rw [i3,ne_eq,im_bits,v] at h
    refine ⟨by rw [e4,e3,v,xiM,if_pos h],fun c hc ↦ ?_,fun r h1 h2 h3 h4 ↦ ?_⟩
    · rw [e4,e3,f2 c hc,e1]
    · rw [f4 r h3,f3 r h1,i2,f1 r h2 h3 h4]
  · rw [i3,im_bits,v] at h
    refine ⟨by rw [e4,xiM,if_neg (not_not.2 h)],fun c hc ↦ ?_,fun r h1 h2 h3 h4 ↦ ?_⟩
    · rw [f4 c hc,e3,f2 c hc,e1]
    · rw [i4,f3 r h1,i2,f1 r h2 h3 h4]
theorem sAl_spec (x:QS) {l:ℕ} (hl:l < 80) (hx:x.i 160=toWord l) :
    At (fun y ↦ y.e 26=inE inp (aS + 2 * (2 * l + 1))∧(∀ c,c≠26→y.e c=x.e c) ∧
      ∀ r,r≠166→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp sAl x):=by
  have a1:4 * l + (aS + 2) < 2 ^ 64:=by unfold aS; lia
  unfold sAl
  refine sq (F_adr x hx (d:=166) (base:=aS + 2) (m:=4) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq1 (F_ldE y1 26 166 i1 a1) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine ⟨?_,fun c hc ↦ by rw [f2 c hc,e1],fun r h1 h2 h3 ↦ by rw [i2,f1 r h1 h2 h3]⟩
  rw [e2,ldv_inp (by unfold Gd aS; lia) (by unfold Zw aS; lia) (by unfold Zw aS; lia),
    show 4 * l + (aS + 2)=aS + 2 * (2 * l + 1) by ring]
def XK (inp:ℕ→Word) (k:ℕ):E2:=⟨wK (inp (aX + k)),0⟩
def sPr:Q:=forQ 162 696 (.seq (adr 166 aX 1 162) (.seq (.ldK 32 166) (.seq (.addE 32 32 24)
  (.seq (.opI .xor 165 161 162) (.ite 165 (.mulE 30 30 32) (.setI 173 0))))))
theorem prod_step (f:ℕ→E2) (k j:ℕ) : ∏ k'∈(range (j + 1)).erase k,f k' =
    if j=k then ∏ k'∈(range j).erase k,f k' else f j * ∏ k'∈(range j).erase k,f k':=by
  rw [Finset.range_add_one]
  split
  · subst_vars; rw [erase_insert_eq_erase]
  · rename_i h
    rw [erase_insert_of_ne h,prod_insert (by simp)]
theorem xor_ne {k j:ℕ} (hk:k < 2 ^ 64) (hj:j < 2 ^ 64):(XOp.xor.eval (toWord k) (toWord j)=0)↔k=j :=
  xor_toWord_eq hk hj
theorem sPr_spec (x:QS) {k:ℕ} (hk:k < 696) (hx:x.i 161=toWord k) :
    (evalQ inp sPr x).e 30=x.e 30 * ∏ k'∈(range 696).erase k,(x.e 24 + XK inp k') ∧
      (∀ c,c≠30→c≠32→(evalQ inp sPr x).e c=x.e c) ∧
      ∀ r,r≠162→ r≠165→ r≠166→ r≠173→ r≠174→(evalQ inp sPr x).i r=x.i r:=by
  unfold sPr
  have:=forQ_spec (inp:=inp) (r:=162) (n:=696) (b := .seq (adr 166 aX 1 162) (.seq (.ldK 32 166)
    (.seq (.addE 32 32 24) (.seq (.opI .xor 165 161 162) (.ite 165 (.mulE 30 30 32) (.setI 173 0))))))
    (by decide) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 30=x.e 30 * ∏ k'∈(range j).erase k,(x.e 24 + XK inp k') ∧
      (∀ c,c≠30→c≠32→y.e c=x.e c) ∧
      ∀ r,r≠162→ r≠165→ r≠166→ r≠173→ r≠174→y.i r=x.i r)
    (fun j y w1 w2 ⟨h1,h2,h3⟩ ↦ ⟨h1,h2,fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1,Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    x ⟨by simp,fun _ _ _ ↦ rfl,fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact this.1
  · rintro j hj y hy ⟨h1,h2,h3⟩
    have a1:1 * j + aX < 2 ^ 64:=by unfold aX; lia
    refine sq (F_adr y hy (d:=166) (base:=aX) (m:=1) (by decide) (by decide) (by decide) (by decide))
      fun y1 ⟨e1,i1,f1⟩ ↦ ?_
    refine sq (F_ldK y1 32 166 i1 a1) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
    refine sq (F_addE y2 32 32 24) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
    refine sq (F_opI y3 .xor 165 161 162 (by decide) (by decide)) fun y4 ⟨e4,i4,f4⟩ ↦ ?_
    have v3:y3.e 32=x.e 24 + XK inp j:=by
      rw [e3,f2 24 (by decide),e1,h2 24 (by decide) (by decide),e2,
        ldk_inp (by unfold Gd aX; lia) (by unfold Zw aX; lia),XK,add_comm,show 1 * j + aX=aX + j by lia]
    have hf:y4.i 165=XOp.xor.eval (toWord k) (toWord j):=by
      rw [i4,i3,i2,f1 161 (by decide) (by decide) (by decide),h3 161 (by decide) (by decide) (by decide)
        (by decide) (by decide),hx,f1 162 (by decide) (by decide) (by decide),hy]
    have fe : ∀ c,c≠30→c≠32→y4.e c=x.e c:=fun c c1 c2 ↦ by
      rw [e4,f3 c c2,f2 c c2,e1,h2 c c1 c2]
    have fi : ∀ r,r≠162→ r≠165→ r≠166→ r≠173→ r≠174→y4.i r=x.i r:=fun r r1 r2 r3 r4 r5 ↦ by
      rw [f4 r r2,i3,i2,f1 r r3 r4 r5,h3 r r1 r2 r3 r4 r5]
    have y30:y4.e 30=y.e 30:=by rw [e4,f3 30 (by decide),f2 30 (by decide),e1]
    refine F_ite (fun h ↦ sq1 (F_mulE y4 30 30 32) fun y5 ⟨i5,e5,f5⟩ ↦ ?_)
      fun h ↦ sq1 (F_setI y4 173 0) fun y5 ⟨e5,i5,f5⟩ ↦ ?_
    · rw [hf,ne_eq,xor_ne (by lia) (by lia)] at h
      refine ⟨?_,fun c c1 c2 ↦ by rw [f5 c c1,fe c c1 c2],fun r r1 r2 r3 r4 r5 ↦ by
        rw [i5,fi r r1 r2 r3 r4 r5]⟩
      rw [e5,y30,h1,prod_step,if_neg (Ne.symm h),e4,v3]; ring
    · rw [hf,xor_ne (by lia) (by lia)] at h
      refine ⟨?_,fun c c1 c2 ↦ by rw [e5,fe c c1 c2],fun r r1 r2 r3 r4 r5 ↦ by
        rw [f5 r r4,fi r r1 r2 r3 r4 r5]⟩
      rw [e5,y30,h1,prod_step,if_pos h.symm]
theorem sDotA (st:QS) {tab q:ℕ} (htab:Zw tab∧Zw (tab + 31)∧tab % 2=0)
    (hq:st.i 169=toWord q) (hq':q < 2 ^ 22) :
    At (fun y ↦ y.e 34 = ∑ ℓ∈range 16,Gw inp q ℓ * st.e (tab + 2 * ℓ) ∧
      (∀ c,c≠34→c≠36→c≠38→y.e c=st.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠171→ r≠173→ r≠174→y.i r=st.i r) (evalQ inp (sDot tab) st) :=
  ⟨sDot_spec st htab hq hq',fun c h1 h2 h3 ↦ e_of_wrE _ _
      (by simp [sDot,forQ,adr,adr2,inc,wrE,Ne.symm h1,Ne.symm h2,Ne.symm h3])
      (Or.inr (by simp [sDot,forQ,adr,adr2,inc,hasSt])),
    fun r h1 h2 h3 h4 h5 ↦ i_of_wrI _ _ (by simp [sDot,forQ,adr,adr2,inc,wrI,Ne.symm h1,Ne.symm h2,
      Ne.symm h3,Ne.symm h4,Ne.symm h5])⟩
theorem sPrA (x:QS) {k:ℕ} (hk:k < 696) (hx:x.i 161=toWord k) :
    At (fun y ↦ y.e 30=x.e 30 * ∏ k'∈(range 696).erase k,(x.e 24 + XK inp k') ∧
      (∀ c,c≠30→c≠32→y.e c=x.e c) ∧
      ∀ r,r≠162→ r≠165→ r≠166→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp sPr x) :=
  sPr_spec x hk hx
def WK (inp:ℕ→Word) (k:ℕ):E2:=⟨wK (inp (aW + k)),0⟩
def QK (inp:ℕ→Word) (k:ℕ):ℕ:=(inp (aXs + k)).toNat
def cS (inp:ℕ→Word) (ξ α:E2) (k:ℕ):E2 :=
  WK inp k * (∏ k'∈(range 696).erase k,(ξ + XK inp k')) * ∑ ℓ∈range 16,Gw inp (QK inp k) ℓ * α ^ ℓ
def sCk:Q:=forQ 161 696 (.seq (adr 166 aW 1 161) (.seq (.ldK 30 166) (.seq sPr (.seq (adr 166 aXs 1 161)
  (.seq (.ldI 169 166) (.seq (sDot tA) (.seq (.mulE 30 30 34) (.seq (adr 166 tC 2 161) (.stE 166 30)))))))))
theorem sCk_spec (x:QS) {α:E2} (hq : ∀ k < 696,QK inp k < 2 ^ 22) (htA : ∀ ℓ < 16,x.e (tA + 2 * ℓ)=α ^ ℓ) :
    (∀ k < 696,(evalQ inp sCk x).e (tC + 2 * k)=cS inp (x.e 24) α k) ∧
      ∀ c,c < tC→c≠30→c≠32→c≠34→c≠36→c≠38→(evalQ inp sCk x).e c=x.e c:=by
  unfold sCk
  have:=forQ_spec (inp:=inp) (r:=161) (n:=696) (b := .seq (adr 166 aW 1 161) (.seq (.ldK 30 166)
    (.seq sPr (.seq (adr 166 aXs 1 161) (.seq (.ldI 169 166) (.seq (sDot tA) (.seq (.mulE 30 30 34)
    (.seq (adr 166 tC 2 161) (.stE 166 30)))))))))
    (by simp [wrI,adr,sPr,forQ,inc,sDot,adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < j,y.e (tC + 2 * k)=cS inp (x.e 24) α k) ∧
      ∀ c,c < tC→c≠30→c≠32→c≠34→c≠36→c≠38→y.e c=x.e c)
    (fun j y w1 w2 h ↦ h) x ⟨fun k hk ↦ absurd hk (by lia),fun _ _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact this.1
  · rintro j hj y hy ⟨h1,h2⟩
    have a1:1 * j + aW < 2 ^ 64:=by unfold aW; lia
    refine sq (F_adr y hy (d:=166) (base:=aW) (m:=1) (by decide) (by decide) (by decide) (by decide))
      fun y1 ⟨e1,i1,f1⟩ ↦ ?_
    refine sq (F_ldK y1 30 166 i1 a1) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
    have hy2:y2.i 161=toWord j:=by rw [i2,f1 161 (by decide) (by decide) (by decide),hy]
    refine sq (sPrA y2 hj hy2) fun y3 ⟨e3,f3,g3⟩ ↦ ?_
    have hy3:y3.i 161=toWord j:=by
      rw [g3 161 (by decide) (by decide) (by decide) (by decide) (by decide),hy2]
    have a2:1 * j + aXs < 2 ^ 64:=by unfold aXs; lia
    refine sq (F_adr y3 hy3 (d:=166) (base:=aXs) (m:=1) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4,i4,f4⟩ ↦ ?_
    refine sq (F_ldI y4 169 166 i4 a2) fun y5 ⟨e5,i5,f5⟩ ↦ ?_
    have hq5:y5.i 169=toWord (QK inp j):=by
      rw [i5,ldw_inp (by unfold Gd aXs; lia) (by unfold Zw aXs; lia),QK,show 1 * j + aXs=aXs + j by lia,
        toWord_toNat]
    have hz:Zw tA∧Zw (tA + 31)∧tA % 2=0:=by unfold Zw tA; lia
    refine sq (sDotA y5 hz hq5 (hq j hj)) fun y6 ⟨e6,f6,g6⟩ ↦ ?_
    refine sq (F_mulE y6 30 30 34) fun y7 ⟨i7,e7,f7⟩ ↦ ?_
    have hy7:y7.i 161=toWord j:=by
      rw [i7,g6 161 (by decide) (by decide) (by decide) (by decide) (by decide),f5 161 (by decide),
        f4 161 (by decide) (by decide) (by decide),hy3]
    have a3:2 * j + tC < 2 ^ 64:=by unfold tC; lia
    refine sq (F_adr y7 hy7 (d:=166) (base:=tC) (m:=2) (by decide) (by decide) (by decide) (by decide))
      fun y8 ⟨e8,i8,f8⟩ ↦ ?_
    refine sq1 (F_stE y8 166 30 i8 a3 (by unfold Zw tC; lia) (by unfold tC; lia)) fun y9 ⟨i9,e9,f9⟩ ↦ ?_
    have fr : ∀ c,c≠30→c≠32→c≠34→c≠36→c≠38→y7.e c=y.e c:=fun c c1 c2 c3 c4 c5 ↦ by
      rw [f7 c c1,f6 c c3 c4 c5,e5,e4,f3 c c1 c2,f2 c c1,e1]
    have hA : ∀ ℓ < 16,y5.e (tA + 2 * ℓ)=α ^ ℓ:=fun ℓ hℓ ↦ by
      have:tA + 2 * ℓ < tC:=by unfold tA tC; lia
      rw [e5,e4,f3 _ (by unfold tA; lia) (by unfold tA; lia),f2 _ (by unfold tA; lia),e1,
        h2 _ this (by unfold tA; lia) (by unfold tA; lia) (by unfold tA; lia) (by unfold tA; lia)
        (by unfold tA; lia),htA ℓ hℓ]
    have s6:y6.e 34 = ∑ ℓ∈range 16,Gw inp (QK inp j) ℓ * α ^ ℓ:=by
      rw [e6]; exact sum_congr rfl fun ℓ hℓ ↦ by rw [hA ℓ (mem_range.1 hℓ)]
    have w2:y2.e 30=WK inp j:=by
      rw [e2,ldk_inp (by unfold Gd aW; lia) (by unfold Zw aW; lia),WK,show 1 * j + aW=aW + j by lia]
    have x2:y2.e 24=x.e 24:=by
      rw [f2 24 (by decide),e1,h2 24 (by unfold tC; lia) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    have v7:y7.e 30=cS inp (x.e 24) α j:=by
      rw [e7,f6 30 (by decide) (by decide) (by decide),s6,e5,e4,e3,w2,x2,cS]
    refine ⟨fun k hk ↦ ?_,fun c c0 c1 c2 c3 c4 c5 ↦ ?_⟩
    · rw [show tC + 2 * k=2 * k + tC by lia]
      by_cases e:k=j
      · subst e; rw [e9,e8,v7]
      · rw [f9 _ (by lia),e8,fr _ (by unfold tC; lia) (by unfold tC; lia) (by unfold tC; lia)
          (by unfold tC; lia) (by unfold tC; lia),show 2 * k + tC=tC + 2 * k by lia,h1 k (by lia)]
    · rw [f9 _ (by lia),e8,fr c c1 c2 c3 c4 c5,h2 c c0 c1 c2 c3 c4 c5]
def sAcc:Q:=forQ 161 696 (.seq (adr 166 tC 2 161) (.seq (.ldE 44 166) (.seq (.addE 40 40 44)
  (.seq (adr 167 aX 1 161) (.seq (.ldK 46 167) (.seq (.mulE 44 44 46) (.stE 166 44)))))))
theorem sAcc_spec (x:QS) (f:ℕ→E2) (hf : ∀ k < 696,x.e (tC + 2 * k)=f k) :
    At (fun y ↦ y.e 40=x.e 40 + ∑ k∈range 696,f k∧(∀ k < 696,y.e (tC + 2 * k)=f k * XK inp k) ∧
      (∀ c,c < tC→c≠40→c≠44→c≠46→y.e c=x.e c) ∧
      ∀ r,r≠161→ r≠166→ r≠167→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp sAcc x):=by
  unfold sAcc
  have:=forQ_spec (inp:=inp) (r:=161) (n:=696) (b := .seq (adr 166 tC 2 161) (.seq (.ldE 44 166)
    (.seq (.addE 40 40 44) (.seq (adr 167 aX 1 161) (.seq (.ldK 46 167) (.seq (.mulE 44 44 46) (.stE 166 44)))))))
    (by decide) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 40=x.e 40 + ∑ k∈range j,f k ∧
      (∀ k < 696,y.e (tC + 2 * k)=if k < j then f k * XK inp k else f k) ∧
      (∀ c,c < tC→c≠40→c≠44→c≠46→y.e c=x.e c) ∧
      ∀ r,r≠161→ r≠166→ r≠167→ r≠173→ r≠174→y.i r=x.i r)
    (fun j y w1 w2 ⟨h1,h2,h3,h4⟩ ↦ ⟨h1,h2,h3,fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1,Function.update_of_ne e5]; exact h4 r e1 e2 e3 e4 e5⟩)
    x ⟨by simp,fun k hk ↦ by rw [if_neg (by lia),hf k hk],fun _ _ _ _ _ ↦ rfl,fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · obtain ⟨⟨h1,h2,h3,h4⟩,-⟩:=this
    exact ⟨h1,fun k hk ↦ by rw [h2 k hk,if_pos hk],h3,h4⟩
  · rintro j hj y hy ⟨h1,h2,h3,h4⟩
    have a1:2 * j + tC < 2 ^ 64:=by unfold tC; lia
    have a2:1 * j + aX < 2 ^ 64:=by unfold aX; lia
    have hz:Zw (2 * j + tC):=by unfold Zw tC; lia
    refine sq (F_adr y hy (d:=166) (base:=tC) (m:=2) (by decide) (by decide) (by decide) (by decide))
      fun y1 ⟨e1,i1,f1⟩ ↦ ?_
    refine sq (F_ldE y1 44 166 i1 a1) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
    refine sq (F_addE y2 40 40 44) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
    have hy3:y3.i 161=toWord j:=by rw [i3,i2,f1 161 (by decide) (by decide) (by decide),hy]
    refine sq (F_adr y3 hy3 (d:=167) (base:=aX) (m:=1) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4,i4,f4⟩ ↦ ?_
    refine sq (F_ldK y4 46 167 i4 a2) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
    refine sq (F_mulE y5 44 44 46) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
    have hy6:y6.i 166=toWord (2 * j + tC):=by
      rw [i6,i5,f4 166 (by decide) (by decide) (by decide),i3,i2,i1]
    refine sq1 (F_stE y6 166 44 hy6 a1 hz (by unfold tC; lia)) fun y7 ⟨i7,e7,f7⟩ ↦ ?_
    have v2:y2.e 44=f j:=by
      rw [e2,ldv_zone hz (by unfold tC; lia),e1,show 2 * j + tC=tC + 2 * j by lia,h2 j hj,if_neg (by lia)]
    have v6:y6.e 44=f j * XK inp j:=by
      rw [e6,f5 44 (by decide),e5,ldk_inp (by unfold Gd aX; lia) (by unfold Zw aX; lia),e4,f3 44 (by decide),
        v2,XK,show 1 * j + aX=aX + j by lia]
    have fr : ∀ c,c≠40→c≠44→c≠46→y6.e c=y.e c:=fun c c1 c2 c3 ↦ by
      rw [f6 c c2,f5 c c3,e4,f3 c c1,f2 c c2,e1]
    refine ⟨?_,fun k hk ↦ ?_,fun c c0 c1 c2 c3 ↦ ?_,fun r r1 r2 r3 r4 r5 ↦ ?_⟩
    · rw [f7 40 (by unfold tC; lia),f6 40 (by decide),f5 40 (by decide),e4,e3,f2 40 (by decide),e1,h1,v2,
        sum_range_succ,add_assoc]
    · rw [show tC + 2 * k=2 * k + tC by lia]
      by_cases e:k=j
      · subst e; rw [e7,v6,if_pos (by lia)]
      · rw [f7 _ (by lia),fr _ (by unfold tC; lia) (by unfold tC; lia) (by unfold tC; lia),
          show 2 * k + tC=tC + 2 * k by lia,h2 k hk]
        by_cases e':k < j
        · rw [if_pos e',if_pos (by lia)]
        · rw [if_neg e',if_neg (by lia)]
    · rw [f7 _ (by lia),fr c c1 c2 c3,h3 c c0 c1 c2 c3]
    · rw [i7,i6,i5,f4 r r3 r4 r5,i3,i2,f1 r r2 r4 r5,h4 r r1 r2 r3 r4 r5]
def RS (inp:ℕ→Word) (ξ α v:E2) (j:ℕ):E2 := ∑ k∈range 696,XK inp k ^ j * cS inp ξ α k + ξ ^ j * v
def sRow:Q:=forQ 163 441 (.seq (.cstE 40 0 0) (.seq sAcc (.seq (.addE 40 40 42)
  (.seq (adr2 168 aSt 882 160 2 163) (.seq (.stE 168 40) (.mulE 42 42 24))))))
def InRow (l c:ℕ):Prop:=aSt + 882 * l≤c∧c < aSt + 882 * l + 882
theorem sRow_spec (x:QS) {l:ℕ} {α:E2} (hl:l < 80) (hx:x.i 160=toWord l)
    (hc : ∀ k < 696,x.e (tC + 2 * k)=cS inp (x.e 24) α k) :
    At (fun y ↦ (∀ j < 441,y.e (aSt + 2 * (441 * l + j))=RS inp (x.e 24) α (x.e 42) j) ∧
      (∀ c,c < tC→c≠40→c≠42→c≠44→c≠46 → ¬ InRow l c→y.e c=x.e c) ∧
      y.i 160=x.i 160) (evalQ inp sRow x):=by
  unfold sRow
  have:=forQ_spec (inp:=inp) (r:=163) (n:=441) (b := .seq (.cstE 40 0 0) (.seq sAcc (.seq (.addE 40 40 42)
    (.seq (adr2 168 aSt 882 160 2 163) (.seq (.stE 168 40) (.mulE 42 42 24))))))
    (by simp [wrI,sAcc,forQ,adr,adr2,inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < 696,y.e (tC + 2 * k)=XK inp k ^ j * cS inp (x.e 24) α k) ∧
      y.e 42=x.e 24 ^ j * x.e 42 ∧
      (∀ j' < j,y.e (aSt + 2 * (441 * l + j'))=RS inp (x.e 24) α (x.e 42) j') ∧
      (∀ c,c < tC→c≠40→c≠42→c≠44→c≠46 → ¬ InRow l c→y.e c=x.e c) ∧
      y.i 160=x.i 160)
    (fun j y w1 w2 ⟨h1,h2,h3,h4,h5⟩ ↦ ⟨h1,h2,h3,h4,by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide),Function.update_of_ne (by decide)]; exact h5⟩)
    x ⟨fun k hk ↦ by rw [pow_zero,one_mul,hc k hk],by rw [pow_zero,one_mul],fun j h ↦ absurd h (by lia),
      fun _ _ _ _ _ _ _ ↦ rfl,rfl⟩ ?_
  · obtain ⟨⟨-,-,h3,h4,h5⟩,-⟩:=this
    exact ⟨h3,h4,h5⟩
  · rintro j hj y hy ⟨h1,h2,h3,h4,h5⟩
    have x24:y.e 24=x.e 24:=h4 24 (by unfold tC; lia) (by decide) (by decide) (by decide) (by decide)
      (by unfold InRow aSt; lia)
    refine sq (F_cstE y 40 0 0) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
    refine sq (sAcc_spec y1 (fun k ↦ XK inp k ^ j * cS inp (x.e 24) α k) fun k hk ↦ by
      rw [f1 _ (by unfold tC; lia),h1 k hk]) fun y2 ⟨e2,g2,f2,k2⟩ ↦ ?_
    refine sq (F_addE y2 40 40 42) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
    have hl3:y3.i 160=toWord l:=by
      rw [i3,k2 160 (by decide) (by decide) (by decide) (by decide) (by decide),i1,h5,hx]
    have hj3:y3.i 163=toWord j:=by
      rw [i3,k2 163 (by decide) (by decide) (by decide) (by decide) (by decide),i1,hy]
    have a1:882 * l + aSt + 2 * j < 2 ^ 64:=by unfold aSt; lia
    refine sq (F_adr2 y3 hl3 hj3 (d:=168) (base:=aSt) (m1:=882) (m2:=2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y4 ⟨e4,i4,f4⟩ ↦ ?_
    refine sq (F_stE y4 168 40 i4 a1 (by unfold Zw aSt; lia) (by unfold aSt; lia)) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
    refine sq1 (F_mulE y5 42 42 24) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
    have r1 : ¬ InRow l (882 * l + aSt + 2 * j)→False:=fun h ↦ h (by unfold InRow aSt; lia)
    have v40:y4.e 40=RS inp (x.e 24) α (x.e 42) j:=by
      rw [e4,e3,e2,e1,f2 42 (by unfold tC; lia) (by decide) (by decide) (by decide),f1 42 (by decide),h2,
        cst_zero,zero_add,RS]
    have fr : ∀ c,c < tC→c≠40→c≠42→c≠44→c≠46→c≠882 * l + aSt + 2 * j→y6.e c=y.e c :=
      fun c c0 c1 c2 c3 c4 c5 ↦ by
        rw [f6 c c2,f5 c c5,e4,f3 c c1,f2 c c0 c1 c3 c4,f1 c c1]
    refine ⟨fun k hk ↦ ?_,?_,fun j' hj' ↦ ?_,fun c c0 c1 c2 c3 c4 c5 ↦ ?_,?_⟩
    · have:tC + 2 * k≠882 * l + aSt + 2 * j:=by unfold tC aSt; lia
      rw [f6 _ (by unfold tC; lia),f5 _ this,e4,f3 _ (by unfold tC; lia),g2 k hk,pow_succ]; ring
    · rw [e6,f5 42 (by unfold aSt; lia),f5 24 (by unfold aSt; lia),e4,f3 42 (by decide),f3 24 (by decide),
        f2 42 (by unfold tC; lia) (by decide) (by decide) (by decide),
        f2 24 (by unfold tC; lia) (by decide) (by decide) (by decide),f1 42 (by decide),f1 24 (by decide),h2,
        x24,pow_succ]; ring
    · rw [f6 _ (by unfold aSt; lia)]
      by_cases e:j'=j
      · subst e; rw [show aSt + 2 * (441 * l + j')=882 * l + aSt + 2 * j' by ring,e5,v40]
      · rw [f5 _ (by lia),e4,f3 _ (by unfold aSt; lia),
          f2 _ (by unfold aSt tC; lia) (by unfold aSt; lia) (by unfold aSt; lia) (by unfold aSt; lia),
          f1 _ (by unfold aSt; lia),h3 j' (by lia)]
    · rw [fr c c0 c1 c2 c3 c4 (fun e ↦ c5 (e ▸ by unfold InRow aSt; lia)),h4 c c0 c1 c2 c3 c4 c5]
    · rw [i6,i5,f4 160 (by decide) (by decide) (by decide),i3,k2 160 (by decide) (by decide) (by decide)
        (by decide) (by decide),i1,h5]
theorem sPowA (st:QS) :
    At (fun y ↦ (∀ ℓ < 16,y.e (tA + 2 * ℓ)=st.e 26 ^ ℓ) ∧
      (∀ a,a≠28 → ¬ (tA≤a∧a < tA + 32)→y.e a=st.e a) ∧
      ∀ r,r≠164→ r≠170→ r≠174→y.i r=st.i r) (evalQ inp sPow st) :=
  ⟨(sPow_spec st).1,(sPow_spec st).2,fun r h1 h2 h3 ↦ i_of_wrI _ _
    (by simp [sPow,forQ,adr,inc,wrI,Ne.symm h1,Ne.symm h2,Ne.symm h3])⟩
theorem sCkA (x:QS) {α:E2} (hq : ∀ k < 696,QK inp k < 2 ^ 22) (htA : ∀ ℓ < 16,x.e (tA + 2 * ℓ)=α ^ ℓ) :
    At (fun y ↦ (∀ k < 696,y.e (tC + 2 * k)=cS inp (x.e 24) α k) ∧
      (∀ c,c < tC→c≠30→c≠32→c≠34→c≠36→c≠38→y.e c=x.e c)∧y.i 160=x.i 160)
      (evalQ inp sCk x) :=
  ⟨(sCk_spec x hq htA).1,(sCk_spec x hq htA).2,i_of_wrI _ _ (by decide)⟩
def sOne:Q := .seq sXi (.seq sAl (.seq sPow (.seq sCk (.seq (adr 166 aV 2 160) (.seq (.ldE 42 166) sRow)))))
def RSl (inp:ℕ→Word) (l j:ℕ):E2 :=
  RS inp (xiM inp l) (inE inp (aS + 2 * (2 * l + 1))) (inE inp (aV + 2 * l)) j
theorem sOne_spec (x:QS) {l:ℕ} (hl:l < 80) (hx:x.i 160=toWord l) (hq : ∀ k < 696,QK inp k < 2 ^ 22) :
    At (fun y ↦ (∀ j < 441,y.e (aSt + 2 * (441 * l + j))=RSl inp l j) ∧
      (∀ c,64≤c→c < tA → ¬ InRow l c→y.e c=x.e c)∧y.i 160=x.i 160) (evalQ inp sOne x):=by
  unfold sOne
  refine sq (sXi_spec x hl hx) fun y1 ⟨e1,f1,g1⟩ ↦ ?_
  have h1:y1.i 160=toWord l:=by rw [g1 160 (by decide) (by decide) (by decide) (by decide),hx]
  refine sq (sAl_spec y1 hl h1) fun y2 ⟨e2,f2,g2⟩ ↦ ?_
  refine sq (sPowA y2) fun y3 ⟨e3,f3,g3⟩ ↦ ?_
  refine sq (sCkA y3 hq e3) fun y4 ⟨e4,f4,g4⟩ ↦ ?_
  have h4:y4.i 160=toWord l:=by
    rw [g4,g3 160 (by decide) (by decide) (by decide),g2 160 (by decide) (by decide) (by decide),h1]
  have a1:2 * l + aV < 2 ^ 64:=by unfold aV; lia
  refine sq (F_adr y4 h4 (d:=166) (base:=aV) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y5 ⟨e5,i5,f5⟩ ↦ ?_
  refine sq (F_ldE y5 42 166 i5 a1) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
  have h6:y6.i 160=toWord l:=by rw [i6,f5 160 (by decide) (by decide) (by decide),h4]
  have x6:y6.e 24=xiM inp l:=by
    rw [f6 24 (by decide),e5,f4 24 (by unfold tC; lia) (by decide) (by decide) (by decide) (by decide)
      (by decide),f3 24 (by decide) (by unfold tA; lia),f2 24 (by decide),e1]
  have c6 : ∀ k < 696,y6.e (tC + 2 * k)=cS inp (y6.e 24) (y2.e 26) k:=fun k hk ↦ by
    rw [f6 _ (by unfold tC; lia),e5,e4 k hk,x6,f3 24 (by decide) (by unfold tA; lia),
      f2 24 (by decide),e1]
  refine sq1 (sRow_spec y6 hl h6 c6) fun y7 ⟨e7,f7,g7⟩ ↦ ?_
  have v6:y6.e 42=inE inp (aV + 2 * l):=by
    rw [e6,ldv_inp (by unfold Gd aV; lia) (by unfold Zw aV; lia) (by unfold Zw aV; lia),
      show 2 * l + aV=aV + 2 * l by lia]
  refine ⟨fun j hj ↦ by rw [e7 j hj,x6,e2,v6]; rfl,fun c c0 c1 c2 ↦ ?_,?_⟩
  · have t1:c < tC:=by unfold tA tC at *; lia
    rw [f7 c t1 (by lia) (by lia) (by lia) (by lia) c2,f6 c (by lia),e5,
      f4 c t1 (by lia) (by lia) (by lia) (by lia) (by lia),f3 c (by lia) (by lia),f2 c (by lia),
      f1 c (by lia)]
  · rw [g7,h6,hx]
def sPh:Q:=forQ 160 80 sOne
theorem sPh_spec (x:QS) (hq : ∀ k < 696,QK inp k < 2 ^ 22) :
    (∀ l < 80,∀ j < 441,(evalQ inp sPh x).e (aSt + 2 * (441 * l + j))=RSl inp l j) ∧
      ∀ c,64≤c→c < tA → ¬ (aSt≤c∧c < aSt + 882 * 80)→(evalQ inp sPh x).e c=x.e c:=by
  unfold sPh
  have:=forQ_spec (inp:=inp) (r:=160) (n:=80) (b:=sOne) (by decide) (by decide) (by decide) (by decide)
    (fun l y ↦ (∀ r < l,∀ j < 441,y.e (aSt + 2 * (441 * r + j))=RSl inp r j) ∧
      ∀ c,64≤c→c < tA → ¬ (aSt≤c∧c < aSt + 882 * l)→y.e c=x.e c)
    (fun _ _ _ _ h ↦ h) x ⟨fun r h ↦ absurd h (by lia),fun _ _ _ _ ↦ rfl⟩ ?_
  · obtain ⟨⟨h1,h2⟩,-⟩:=this
    exact ⟨h1,h2⟩
  · rintro l hl y hy ⟨h1,h2⟩
    refine sq1 (sOne_spec y hl hy hq) fun z ⟨e1,f1,_⟩ ↦ ⟨fun r hr j hj ↦ ?_,fun c c0 c1 c2 ↦ ?_⟩
    · by_cases e:r=l
      · subst e; exact e1 j hj
      · rw [f1 _ (by unfold aSt; lia) (by unfold aSt tA; lia) (by unfold InRow; lia),h1 r (by lia) j hj]
    · rw [f1 c c0 c1 (by unfold InRow; lia),h2 c c0 c1 (by lia)]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
variable {inp:ℕ→Word}
def Arr (y:QS) (ta:ℕ) (t:ℕ→E2):Prop := ∀ m < 16,y.e (ta + 2 * m)=t m
def AZ (ta:ℕ):Prop:=8400100000≤ta∧ta + 32≤10300000000∧ta % 2=0
def stv (c:E2) (t M:ℕ→E2) (m:ℕ):E2:=(if m=0 then 0 else t (m - 1)) + c * t m + t 15 * M m
def sSt (ta tm:ℕ):Q :=
  .seq (.setI 170 (toWord (ta + 30))) (.seq (.ldE 50 170) (.seq (.cstE 52 0 0)
  (forQ 164 16 (.seq (adr 170 ta 2 164) (.seq (.ldE 54 170) (.seq (.mulE 56 54 48) (.seq (.addE 56 56 52)
    (.seq (adr 171 tm 2 164) (.seq (.ldE 52 171) (.seq (.mulE 52 52 50) (.seq (.addE 56 56 52)
    (.seq (.stE 170 56) (.movE 52 54)))))))))))))
theorem az_zw {ta m:ℕ} (h:AZ ta) (hm:m < 16):Zw (ta + 2 * m)∧(ta + 2 * m) % 2=0∧ta + 2 * m < 2 ^ 64:=by
  unfold AZ at h; unfold Zw; omega
theorem sSt_spec (x:QS) {ta tm:ℕ} {t M:ℕ→E2} (hta:AZ ta) (htm:AZ tm)
    (hd:ta + 32≤tm∨tm + 32≤ta) (ht:Arr x ta t) (hM:Arr x tm M) :
    At (fun y ↦ Arr y ta (stv (x.e 48) t M) ∧
      (∀ c,c≠50→c≠52→c≠54→c≠56 → ¬ (ta≤c∧c < ta + 32)→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠171→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp (sSt ta tm) x):=by
  unfold sSt
  have hA:=hta; have hB:=htm
  unfold AZ at hA hB
  obtain ⟨z15,-,a15⟩:=az_zw hta (show 15 < 16 by lia)
  refine sq (F_setI x 170 (toWord (ta + 30))) fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ldE y1 50 170 i1 (by unfold AZ at hta; lia)) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  have v2:y2.e 50=t 15:=by rw [e2,ldv_zone (by simpa using z15) (by unfold AZ at hta; lia),e1,← ht 15 (by lia)]
  refine sq (F_cstE y2 52 0 0) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
  have H:=(forQ_spec (inp:=inp) (r:=164) (n:=16) (b := .seq (adr 170 ta 2 164) (.seq (.ldE 54 170)
    (.seq (.mulE 56 54 48) (.seq (.addE 56 56 52) (.seq (adr 171 tm 2 164) (.seq (.ldE 52 171) (.seq (.mulE 52 52 50)
    (.seq (.addE 56 56 52) (.seq (.stE 170 56) (.movE 52 54))))))))))
    (by simp [wrI,adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < 16,y.e (ta + 2 * m)=if m < j then stv (x.e 48) t M m else t m) ∧
      y.e 52=(if j=0 then 0 else t (j - 1))∧y.e 50=t 15 ∧
      (∀ c,c≠50→c≠52→c≠54→c≠56 → ¬ (ta≤c∧c < ta + 32)→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠171→ r≠173→ r≠174→y.i r=x.i r)
    (fun j y w1 w2 ⟨h1,h2,h3,h4,h5⟩ ↦ ⟨h1,h2,h3,h4,fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1,Function.update_of_ne e5]; exact h5 r e1 e2 e3 e4 e5⟩)
    y3 ⟨fun m hm ↦ by
        have:=az_zw hta hm
        rw [if_neg (by lia),f3 _ (by lia),f2 _ (by lia),e1,ht m hm],
      by rw [e3,if_pos rfl]; exact cst_zero,by rw [f3 50 (by decide),v2],
      fun c c1 c2 c3 c4 c5 ↦ by rw [f3 c c2,f2 c c1,e1],
      fun r r1 r2 r3 r4 r5 ↦ by rw [i3,i2,f1 r r2]⟩ ?_)
  · exact ⟨fun m hm ↦ by rw [H.1.1 m hm,if_pos hm],H.1.2.2.2⟩
  rintro j hj y hy ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨zj,ej,aj⟩:=az_zw hta hj
  obtain ⟨zj',ej',aj'⟩:=az_zw htm hj
  refine sq (F_adr y hy (d:=170) (base:=ta) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ldE y1 54 170 i1 (by lia)) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine sq (F_mulE y2 56 54 48) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
  refine sq (F_addE y3 56 56 52) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
  have hy4:y4.i 164=toWord j:=by rw [i4,i3,i2,f1 164 (by decide) (by decide) (by decide),hy]
  refine sq (F_adr y4 hy4 (d:=171) (base:=tm) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y5 ⟨e5,i5,f5⟩ ↦ ?_
  refine sq (F_ldE y5 52 171 i5 (by lia)) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
  refine sq (F_mulE y6 52 52 50) fun y7 ⟨i7,e7,f7⟩ ↦ ?_
  refine sq (F_addE y7 56 56 52) fun y8 ⟨i8,e8,f8⟩ ↦ ?_
  have hy8:y8.i 170=toWord (2 * j + ta):=by
    rw [i8,i7,i6,f5 170 (by decide) (by decide) (by decide),i4,i3,i2,i1]
  refine sq (F_stE y8 170 56 hy8 (by lia) (by rw [add_comm]; exact zj) (by lia)) fun y9 ⟨i9,e9,f9⟩ ↦ ?_
  refine sq1 (F_movE y9 52 54) fun y10 ⟨i10,e10,f10⟩ ↦ ?_
  have tj : ∀ m < 16,¬ (2 * j + ta=ta + 2 * m)→m≠j:=fun m _ h e ↦ h (by lia)
  have v2:y2.e 54=t j:=by
    rw [e2,ldv_zone (by rw [add_comm]; exact zj) (by lia),e1,add_comm,h1 j hj,if_neg (by lia)]
  have v6:y6.e 52=M j:=by
    have hne : ¬ (ta≤2 * j + tm∧2 * j + tm < ta + 32):=by lia
    rw [e6,ldv_zone (by rw [add_comm]; exact zj') (by lia),e5,f4 _ (by lia),f3 _ (by lia),f2 _ (by lia),
      e1,h4 _ (by lia) (by lia) (by lia) (by lia) hne,add_comm,hM j hj]
  have v8:y8.e 56=stv (x.e 48) t M j:=by
    have x48:y2.e 48=x.e 48:=by
      rw [f2 48 (by decide),e1,h4 48 (by decide) (by decide) (by decide) (by decide)
        (by unfold AZ at hta; lia)]
    rw [e8,f7 56 (by decide),e7,f6 56 (by decide),f6 50 (by decide),v6,e5,e4,f4 50 (by decide),e3,
      f3 52 (by decide),f3 50 (by decide),v2,x48,f2 52 (by decide),f2 50 (by decide),e1,h2,h3,stv]
    split_ifs <;> ring
  refine ⟨fun m hm ↦ ?_,?_,?_,fun c c1 c2 c3 c4 c5 ↦ ?_,fun r r1 r2 r3 r4 r5 ↦ ?_⟩
  · have:=az_zw hta hm
    rw [f10 _ (by lia)]
    by_cases e:m=j
    · subst e; rw [add_comm,e9,v8,if_pos (by lia)]
    · rw [f9 _ (by lia),f8 _ (by lia),f7 _ (by lia),f6 _ (by lia),e5,f4 _ (by lia),
        f3 _ (by lia),f2 _ (by lia),e1,h1 m hm]
      by_cases e':m < j
      · rw [if_pos e',if_pos (by lia)]
      · rw [if_neg e',if_neg (by lia)]
  · rw [e10,f9 54 (by lia),f8 54 (by decide),f7 54 (by decide),f6 54 (by decide),e5,f4 54 (by decide),
      f3 54 (by decide),v2,if_neg (by lia),Nat.add_sub_cancel]
  · rw [f10 50 (by decide),f9 50 (by lia),f8 50 (by decide),f7 50 (by decide),f6 50 (by decide),e5,
      f4 50 (by decide),f3 50 (by decide),f2 50 (by decide),e1,h3]
  · rw [f10 c c2,f9 c (by lia),f8 c c4,f7 c c2,f6 c c2,e5,f4 c c4,f3 c c4,f2 c c3,e1,h4 c c1 c2 c3 c4 c5]
  · rw [i10,i9,i8,i7,i6,f5 r r3 r4 r5,i4,i3,i2,f1 r r2 r4 r5,h5 r r1 r2 r3 r4 r5]
theorem coeff_Xmul (p:E2[X]) (m:ℕ):(X * p).coeff m=if m=0 then 0 else p.coeff (m - 1):=by
  rcases m with _ | m
  · simp
  · simp [coeff_X_mul]
theorem step_mod (z c:E2) {t:E2[X]} (ht:t.natDegree < 16) (m:ℕ) :
    (((X - C c) * t) %ₘ Nz z).coeff m=stv c t.coeff (Nz z).coeff m:=by
  rw [mulXsub_mod z c ht,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_Xmul,stv,CharTwo.sub_eq_add,
    CharTwo.sub_eq_add]
theorem step_deg (z c:E2) (t:E2[X]):(((X - C c) * t) %ₘ Nz z).natDegree < 16:=by
  have:=natDegree_modByMonic_lt ((X - C c) * t) (Nz_monic z) (fun h ↦ by
    have:=natDegree_Nz z; rw [h,natDegree_one] at this; omega)
  rwa [natDegree_Nz] at this
theorem step_mul (c:E2) (p:E2[X]) (m:ℕ):((X + C c) * p).coeff m=stv c p.coeff (fun _ ↦ 0) m:=by
  rw [add_mul,coeff_add,coeff_C_mul,coeff_Xmul,stv,mul_zero,add_zero]
def sZero (ta:ℕ):Q := .seq (.cstE 58 0 0) (forQ 164 16 (.seq (adr 170 ta 2 164) (.stE 170 58)))
theorem sZero_spec (x:QS) {ta:ℕ} (hta:AZ ta) :
    At (fun y ↦ Arr y ta (fun _ ↦ 0)∧(∀ c,c≠58 → ¬ (ta≤c∧c < ta + 32)→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp (sZero ta) x):=by
  unfold sZero
  have hA:=hta; unfold AZ at hA
  refine sq (F_cstE x 58 0 0) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
  have H:=forQ_spec (inp:=inp) (r:=164) (n:=16) (b := .seq (adr 170 ta 2 164) (.stE 170 58))
    (by simp [wrI,adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < j,y.e (ta + 2 * m)=0)∧y.e 58=0 ∧
      (∀ c,c≠58 → ¬ (ta≤c∧c < ta + 32)→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠173→ r≠174→y.i r=x.i r)
    (fun j y w1 w2 ⟨h1,h2,h3,h4⟩ ↦ ⟨h1,h2,h3,fun r e1 e2 e3 e4 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1,Function.update_of_ne e4]; exact h4 r e1 e2 e3 e4⟩)
    y1 ⟨fun m h ↦ absurd h (by lia),by rw [e1]; exact cst_zero,fun c c1 c2 ↦ f1 c c1,
      fun r _ _ _ _ ↦ by rw [i1]⟩ ?_
  · exact ⟨H.1.1,H.1.2.2⟩
  rintro j hj y hy ⟨h1,h2,h3,h4⟩
  obtain ⟨zj,ej,aj⟩:=az_zw hta hj
  refine sq (F_adr y hy (d:=170) (base:=ta) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq1 (F_stE y1 170 58 i1 (by lia) (by rw [add_comm]; exact zj) (by lia)) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_,by rw [f2 58 (by lia),e1,h2],fun c c1 c2 ↦ by rw [f2 c (by lia),e1,h3 c c1 c2],
    fun r r1 r2 r3 r4 ↦ by rw [i2,f1 r r2 r3 r4,h4 r r1 r2 r3 r4]⟩
  by_cases e:m=j
  · subst e; rw [add_comm,e2,e1,h2]
  · rw [f2 _ (by lia),e1,h1 m (by lia)]
def sOneA (ta:ℕ):Q := .seq (sZero ta) (.seq (.cstE 58 1 0) (.seq (.setI 170 (toWord ta)) (.stE 170 58)))
theorem sOneA_spec (x:QS) {ta:ℕ} (hta:AZ ta) :
    At (fun y ↦ Arr y ta (fun m ↦ if m=0 then 1 else 0)∧(∀ c,c≠58 → ¬ (ta≤c∧c < ta + 32)→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp (sOneA ta) x):=by
  unfold sOneA
  have hA:=hta; unfold AZ at hA
  refine sq (sZero_spec x hta) fun y1 ⟨a1,f1,g1⟩ ↦ ?_
  refine sq (F_cstE y1 58 1 0) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine sq (F_setI y2 170 (toWord ta)) fun y3 ⟨e3,i3,f3⟩ ↦ ?_
  obtain ⟨z0,e0,a0⟩:=az_zw hta (show 0 < 16 by lia)
  simp only [mul_zero,add_zero] at z0 e0 a0
  refine sq1 (F_stE y3 170 58 i3 a0 z0 e0) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_,fun c c1 c2 ↦ by rw [f4 c (by lia),e3,f2 c c1,f1 c c1 c2],
    fun r r1 r2 r3 r4 ↦ by rw [i4,f3 r r2,i2,g1 r r1 r2 r3 r4]⟩
  by_cases e:m=0
  · subst e; dsimp only; rw [if_pos rfl,mul_zero,add_zero,e4,e3,e2]; exact cst_one
  · dsimp only; rw [if_neg e,f4 _ (by lia),e3,f2 _ (by lia),a1 m hm]
def ptM (v:ℕ):E2:=⟨Lvm6.Subfield32.point v,0⟩
def sProd (a n d:ℕ):Q := .seq (.cstE d 1 0) (forQ 163 n (.seq (.ptE 58 163) (.seq (.addE 58 58 a) (.mulE d d 58))))
theorem sProd_spec (x:QS) {a n d:ℕ} (hn:n≤2 ^ 32) (ha:a≠58) (hd:d≠58) (had:a≠d) :
    At (fun y ↦ y.e d = ∏ v∈range n,(x.e a + ptM v)∧(∀ c,c≠58→c≠d→y.e c=x.e c) ∧
      ∀ r,r≠163→ r≠174→y.i r=x.i r) (evalQ inp (sProd a n d) x):=by
  unfold sProd
  refine sq (F_cstE x d 1 0) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
  have H:=forQ_spec (inp:=inp) (r:=163) (n:=n) (b := .seq (.ptE 58 163) (.seq (.addE 58 58 a) (.mulE d d 58)))
    (by simp [wrI]) (by decide) (by decide) (by lia)
    (fun j y ↦ y.e d = ∏ v∈range j,(x.e a + ptM v)∧(∀ c,c≠58→c≠d→y.e c=x.e c) ∧
      ∀ r,r≠163→ r≠174→y.i r=x.i r)
    (fun j y w1 w2 ⟨h1,h2,h3⟩ ↦ ⟨h1,h2,fun r e1 e2 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1,Function.update_of_ne e2]; exact h3 r e1 e2⟩)
    y1 ⟨by rw [e1,prod_range_zero]; exact cst_one,fun c c1 c2 ↦ f1 c c2,fun r _ _ ↦ by rw [i1]⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1,h2,h3⟩
  refine sq (F_ptE y 58 163 hy (by lia)) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
  refine sq (F_addE y1 58 58 a) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine sq1 (F_mulE y2 d d 58) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
  refine ⟨?_,fun c c1 c2 ↦ by rw [f3 c c2,f2 c c1,f1 c c1,h2 c c1 c2],
    fun r r1 r2 ↦ by rw [i3,i2,i1,h3 r r1 r2]⟩
  rw [e3,f2 d hd,e2,f1 d hd,e1,f1 a ha,h1,h2 a ha had,prod_range_succ]
  exact congrArg (HMul.hMul _) (add_comm _ _)
                       def tZ:ℕ:=8400102000
            def tN:ℕ:=8400102100
noncomputable def W4m:E2[X] := ∏ v∈range 16,(X + C (ptM v))
def sW4:Q := .seq (sZero tZ) (.seq (sOneA tN) (forQ 161 16 (.seq (.ptE 48 161) (sSt tN tZ))))
theorem sW4_spec (x:QS) :
    At (fun y ↦ Arr y tN W4m.coeff∧Arr y tZ (fun _ ↦ 0) ∧
      (∀ c,c < 8400100000→c≠48→c≠50→c≠52→c≠54→c≠56→c≠58→y.e c=x.e c))
      (evalQ inp sW4 x):=by
  unfold sW4
  have hZ:AZ tZ:=by unfold AZ tZ; lia
  have hN:AZ tN:=by unfold AZ tN; lia
  refine sq (sZero_spec x hZ) fun y1 ⟨a1,f1,_⟩ ↦ ?_
  refine sq (sOneA_spec y1 hN) fun y2 ⟨a2,f2,_⟩ ↦ ?_
  have H:=forQ_spec (inp:=inp) (r:=161) (n:=16) (b := .seq (.ptE 48 161) (sSt tN tZ))
    (by simp [wrI,sSt,forQ,adr,inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ Arr y tN (∏ v∈range j,(X + C (ptM v)):E2[X]).coeff∧Arr y tZ (fun _ ↦ 0) ∧
      (∀ c,c < 8400100000→c≠48→c≠50→c≠52→c≠54→c≠56→c≠58→y.e c=x.e c))
    (fun j y w1 w2 h ↦ h) y2 ⟨fun m hm ↦ by rw [a2 m hm,prod_range_zero,coeff_one],
      fun m hm ↦ by rw [f2 _ (by unfold tZ; lia) (by unfold tN tZ; lia),a1 m hm],
      fun c c0 _ _ _ _ _ c6 ↦ by rw [f2 c c6 (by unfold tN; lia),f1 c c6 (by unfold tZ; lia)]⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1,h2,h3⟩
  refine sq (F_ptE y 48 161 hy (by lia)) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
  have t1:Arr y1 tN (∏ v∈range j,(X + C (ptM v)):E2[X]).coeff:=fun m hm ↦ by
    rw [f1 _ (by unfold tN; lia),h1 m hm]
  have t2:Arr y1 tZ (fun _ ↦ 0):=fun m hm ↦ by rw [f1 _ (by unfold tZ; lia),h2 m hm]
  refine sq1 (sSt_spec y1 hN hZ (by unfold tN tZ; lia) t1 t2) fun y2 ⟨a3,f3,_⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_,fun m hm ↦ ?_,fun c c0 c1 c2 c3 c4 c5 c6 ↦ ?_⟩
  · rw [a3 m hm,e1,prod_range_succ,mul_comm,← step_mul]; rfl
  · rw [f3 _ (by unfold tZ; lia) (by unfold tZ; lia) (by unfold tZ; lia) (by unfold tZ; lia)
      (by unfold tN tZ; lia),t2 m hm]
  · rw [f3 c c2 c3 c4 c5 (by unfold tN; lia),f1 c c1,h3 c c0 c1 c2 c3 c4 c5 c6]
                                def aL:ℕ:=33602000
def cEm:E2 := ∏ v∈range 16,(ptM 16 + ptM v)
def zM (inp:ℕ→Word):E2:=inE inp (aL + 130)
noncomputable def Nm (inp:ℕ→Word):E2[X]:=W4m + C (cEm * zM inp)
def sNz:Q := .seq sW4 (.seq (.setI 172 16) (.seq (.ptE 44 172) (.seq (sProd 44 16 28)
  (.seq (.setI 166 (toWord (aL + 130))) (.seq (.ldE 24 166) (.seq (.mulE 26 28 24) (.seq (.setI 170 (toWord tN))
  (.seq (.ldE 58 170) (.seq (.addE 58 58 26) (.stE 170 58))))))))))
theorem sNz_spec (x:QS) :
    At (fun y ↦ Arr y tN (Nm inp).coeff∧Arr y tZ (fun _ ↦ 0)∧y.e 24=zM inp∧y.e 28=cEm ∧
      (∀ c,c < 8400100000→64≤c→y.e c=x.e c)) (evalQ inp sNz x):=by
  unfold sNz
  have hN:AZ tN:=by unfold AZ tN; lia
  refine sq (sW4_spec x) fun y1 ⟨a1,z1,f1⟩ ↦ ?_
  refine sq (F_setI y1 172 16) fun y2 ⟨e2,i2,f2⟩ ↦ ?_
  refine sq (F_ptE y2 44 172 (a:=16) i2 (by lia)) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
  refine sq (sProd_spec y3 (by lia) (by decide) (by decide) (by decide)) fun y4 ⟨e4,f4,_⟩ ↦ ?_
  refine sq (F_setI y4 166 (toWord (aL + 130))) fun y5 ⟨e5,i5,f5⟩ ↦ ?_
  refine sq (F_ldE y5 24 166 i5 (by unfold aL; lia)) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
  refine sq (F_mulE y6 26 28 24) fun y7 ⟨i7,e7,f7⟩ ↦ ?_
  refine sq (F_setI y7 170 (toWord tN)) fun y8 ⟨e8,i8,f8⟩ ↦ ?_
  obtain ⟨z0,ez0,a0⟩:=az_zw hN (show 0 < 16 by lia)
  simp only [mul_zero,add_zero] at z0 ez0 a0
  refine sq (F_ldE y8 58 170 i8 a0) fun y9 ⟨i9,e9,f9⟩ ↦ ?_
  refine sq (F_addE y9 58 58 26) fun y10 ⟨i10,e10,f10⟩ ↦ ?_
  refine sq1 (F_stE y10 170 58 (by rw [i10,i9]; exact i8) a0 z0 ez0) fun y11 ⟨i11,e11,f11⟩ ↦ ?_
  have v28:y6.e 28=cEm:=by
    rw [f6 28 (by decide),e5,e4,e3,cEm]; rfl
  have v24:y6.e 24=zM inp:=by
    rw [e6,ldv_inp (by unfold Gd aL; lia) (by unfold Zw aL; lia) (by unfold Zw aL; lia),zM]
  have fr : ∀ c,c≠24→c≠26→c≠44→c≠58→c≠28→y10.e c=y1.e c:=fun c c1 c2 c3 c4 c5 ↦ by
    rw [f10 c c4,f9 c c4,e8,f7 c c2,f6 c c1,e5,f4 c c4 c5,f3 c c3,e2]
  refine ⟨fun m hm ↦ ?_,fun m hm ↦ ?_,?_,?_,fun c c0 c1 ↦ ?_⟩
  · by_cases e:m=0
    · subst e
      rw [mul_zero,add_zero,e11,e10,f9 26 (by decide),e9,ldv_zone z0 ez0,e8,e7,v28,v24,f7 tN (by unfold tN; lia),
        f6 tN (by unfold tN; lia),e5,f4 _ (by unfold tN; lia) (by unfold tN; lia),
        f3 _ (by unfold tN; lia),e2,(by simpa using a1 0 (by lia):y1.e tN=W4m.coeff 0),Nm,coeff_add,
        coeff_C_zero]
    · rw [f11 _ (by unfold tN; lia),fr _ (by unfold tN; lia) (by unfold tN; lia) (by unfold tN; lia)
        (by unfold tN; lia) (by unfold tN; lia),a1 m hm,Nm,coeff_add,coeff_C,if_neg e,add_zero]
  · rw [f11 _ (by unfold tN tZ; lia),fr _ (by unfold tZ; lia) (by unfold tZ; lia) (by unfold tZ; lia)
      (by unfold tZ; lia) (by unfold tZ; lia),z1 m hm]
  · rw [f11 24 (by unfold tN; lia),f10 24 (by decide),f9 24 (by decide),e8,f7 24 (by decide),v24]
  · rw [f11 28 (by unfold tN; lia),f10 28 (by decide),f9 28 (by decide),e8,f7 28 (by decide),v28]
  · rw [f11 c (by unfold tN; lia),fr c (by lia) (by lia) (by lia) (by lia) (by lia),
      f1 c c0 (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
variable {inp:ℕ→Word}
theorem bit_flag {l i:ℕ} (hl:l < 2 ^ 64) (hi:i < 64) :
    XOp.and.eval (XOp.shr.eval (toWord l) (toWord i)) 1=0↔l.testBit i=false:=by
  rw [shr_toWord hl hi,and_one_toWord (by
    have:=Nat.div_le_self l (2 ^ i); lia),bit_eq]
  split <;> simp_all <;> decide
def eqm (r:ℕ→E2) (l:ℕ):E2 := ∏ i∈range 4,if l.testBit i then r i else 1 + r i
def sEqI (base:ℕ):Q:=forQ 164 4 (.seq (adr 170 base 8 164) (.seq (.ldE 60 170)
  (.seq (.opI .shr 172 163 164) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173)
  (.ite 172 (.mulE 58 58 60) (.seq (.cstE 62 1 0) (.seq (.addE 62 62 60) (.mulE 58 58 62)))))))))
def sEq (base tab:ℕ):Q:=forQ 163 16 (.seq (.cstE 58 1 0) (.seq (sEqI base) (.seq (adr 170 tab 2 163) (.stE 170 58))))
def Inp (a:ℕ):Prop:=256≤a∧a + 32 < 8400002048
theorem sEqI_spec (x:QS) {base l:ℕ} (hb:Inp base) (hl:l < 16) (hx:x.i 163=toWord l) :
    At (fun y ↦ y.e 58=x.e 58 * eqm (fun i ↦ inE inp (base + 8 * i)) l ∧
      (∀ c,c≠58→c≠60→c≠62→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠172→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp (sEqI base) x):=by
  unfold sEqI
  have hB:=hb; unfold Inp at hB
  have H:=forQ_spec (inp:=inp) (r:=164) (n:=4) (b := .seq (adr 170 base 8 164) (.seq (.ldE 60 170)
    (.seq (.opI .shr 172 163 164) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173)
    (.ite 172 (.mulE 58 58 60) (.seq (.cstE 62 1 0) (.seq (.addE 62 62 60) (.mulE 58 58 62)))))))))
    (by simp [wrI,adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 58=x.e 58 * ∏ i∈range j,(if l.testBit i then inE inp (base + 8 * i) else
        1 + inE inp (base + 8 * i)) ∧
      (∀ c,c≠58→c≠60→c≠62→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠172→ r≠173→ r≠174→y.i r=x.i r)
    (fun j y w1 w2 ⟨h1,h2,h3⟩ ↦ ⟨h1,h2,fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1,Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    x ⟨by rw [prod_range_zero,mul_one],fun _ _ _ _ ↦ rfl,fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1,h2,h3⟩
  refine sq (F_adr y hy (d:=170) (base:=base) (m:=8) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ldE y1 60 170 i1 (by lia)) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine sq (F_opI y2 .shr 172 163 164 (by decide) (by decide)) fun y3 ⟨e3,i3,f3⟩ ↦ ?_
  refine sq (F_setI y3 173 1) fun y4 ⟨e4,i4,f4⟩ ↦ ?_
  refine sq (F_opI y4 .and 172 172 173 (by decide) (by decide)) fun y5 ⟨e5,i5,f5⟩ ↦ ?_
  have hl5:y2.i 163=toWord l:=by
    rw [i2,f1 163 (by decide) (by decide) (by decide),h3 163 (by decide) (by decide) (by decide) (by decide)
      (by decide),hx]
  have hj5:y2.i 164=toWord j:=by rw [i2,f1 164 (by decide) (by decide) (by decide),hy]
  have fl:y5.i 172=XOp.and.eval (XOp.shr.eval (toWord l) (toWord j)) 1:=by
    rw [i5,f4 172 (by decide),i3,i4,hl5,hj5]
  have v60:y5.e 60=inE inp (base + 8 * j):=by
    rw [e5,e4,e3,e2,ldv_inp (by unfold Gd; lia) (by unfold Zw; lia) (by unfold Zw; lia),
      show 8 * j + base=base + 8 * j by lia]
  have v58:y5.e 58=y.e 58:=by rw [e5,e4,e3,f2 58 (by decide),e1]
  have fe : ∀ c,c≠58→c≠60→c≠62→y5.e c=x.e c:=fun c c1 c2 c3 ↦ by
    rw [e5,e4,e3,f2 c c2,e1,h2 c c1 c2 c3]
  have fi : ∀ r,r≠164→ r≠170→ r≠172→ r≠173→ r≠174→y5.i r=x.i r:=fun r r1 r2 r3 r4 r5 ↦ by
    rw [f5 r r3,f4 r r4,f3 r r3,i2,f1 r r2 r4 r5,h3 r r1 r2 r3 r4 r5]
  refine F_ite (fun h ↦ sq1 (F_mulE y5 58 58 60) fun y6 ⟨i6,e6,f6⟩ ↦ ?_) fun h ↦ ?_
  · rw [fl,ne_eq,bit_flag (by lia) (by lia)] at h
    refine ⟨?_,fun c c1 c2 c3 ↦ by rw [f6 c c1,fe c c1 c2 c3],fun r r1 r2 r3 r4 r5 ↦ by
      rw [i6,fi r r1 r2 r3 r4 r5]⟩
    rw [e6,v58,v60,h1,prod_range_succ,if_pos (by simpa using h),mul_assoc]
  · rw [fl,bit_flag (by lia) (by lia)] at h
    refine sq (F_cstE y5 62 1 0) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
    refine sq (F_addE y6 62 62 60) fun y7 ⟨i7,e7,f7⟩ ↦ ?_
    refine sq1 (F_mulE y7 58 58 62) fun y8 ⟨i8,e8,f8⟩ ↦ ?_
    refine ⟨?_,fun c c1 c2 c3 ↦ by rw [f8 c c1,f7 c c3,f6 c c3,fe c c1 c2 c3],fun r r1 r2 r3 r4 r5 ↦ by
      rw [i8,i7,i6,fi r r1 r2 r3 r4 r5]⟩
    rw [e8,e7,f7 58 (by decide),f6 58 (by decide),f6 60 (by decide),e6,v58,v60,h1,prod_range_succ,
      if_neg (by simp [h]),cst_one,mul_assoc]
theorem sEq_spec (x:QS) {base tab:ℕ} (hb:Inp base) (htab:AZ tab) :
    At (fun y ↦ Arr y tab (eqm (fun i ↦ inE inp (base + 8 * i))) ∧
      (∀ c,c≠58→c≠60→c≠62 → ¬ (tab≤c∧c < tab + 32)→y.e c=x.e c))
      (evalQ inp (sEq base tab) x):=by
  unfold sEq
  have hA:=htab; unfold AZ at hA
  have H:=forQ_spec (inp:=inp) (r:=163) (n:=16)
    (b := .seq (.cstE 58 1 0) (.seq (sEqI base) (.seq (adr 170 tab 2 163) (.stE 170 58))))
    (by simp [wrI,adr,sEqI,forQ,inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < j,y.e (tab + 2 * m)=eqm (fun i ↦ inE inp (base + 8 * i)) m) ∧
      (∀ c,c≠58→c≠60→c≠62 → ¬ (tab≤c∧c < tab + 32)→y.e c=x.e c))
    (fun j y w1 w2 h ↦ h) x ⟨fun m h ↦ absurd h (by lia),fun _ _ _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1,H.1.2⟩
  rintro j hj y hy ⟨h1,h2⟩
  obtain ⟨zj,ej,aj⟩:=az_zw htab hj
  refine sq (F_cstE y 58 1 0) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
  refine sq (sEqI_spec y1 hb hj (by rw [i1]; exact hy)) fun y2 ⟨e2,f2,g2⟩ ↦ ?_
  have hy2:y2.i 163=toWord j:=by
    rw [g2 163 (by decide) (by decide) (by decide) (by decide) (by decide),i1,hy]
  refine sq (F_adr y2 hy2 (d:=170) (base:=tab) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3,i3,f3⟩ ↦ ?_
  refine sq1 (F_stE y3 170 58 i3 (by lia) (by rw [add_comm]; exact zj) (by lia)) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_,fun c c1 c2 c3 c4 ↦ by
    rw [f4 c (by lia),e3,f2 c c1 c2 c3,f1 c c1,h2 c c1 c2 c3 c4]⟩
  by_cases e:m=j
  · subst e; rw [add_comm,e4,e3,e2,e1,cst_one,one_mul]
  · rw [f4 _ (by lia),e3,f2 _ (by lia) (by lia) (by lia),f1 _ (by lia),h1 m (by lia)]
                                   def tE:ℕ:=8400102200
                                   def tE2:ℕ:=8400102300
              def tY:ℕ:=8400103000
def sYk:Q:=forQ 160 696 (.seq (adr 166 aXs 1 160) (.seq (.ldI 169 166) (.seq (sDot tE)
  (.seq (adr 166 tY 2 160) (.stE 166 34)))))
theorem sYk_spec (x:QS) {E:ℕ→E2} (hq : ∀ k < 696,QK inp k < 2 ^ 22) (hE:Arr x tE E) :
    At (fun y ↦ (∀ k < 696,y.e (tY + 2 * k) = ∑ ℓ∈range 16,Gw inp (QK inp k) ℓ * E ℓ) ∧
      (∀ c,c≠34→c≠36→c≠38 → ¬ (tY≤c∧c < tY + 1392)→y.e c=x.e c)) (evalQ inp sYk x):=by
  unfold sYk
  have H:=forQ_spec (inp:=inp) (r:=160) (n:=696)
    (b := .seq (adr 166 aXs 1 160) (.seq (.ldI 169 166) (.seq (sDot tE) (.seq (adr 166 tY 2 160) (.stE 166 34)))))
    (by simp [wrI,adr,sDot,forQ,inc,adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < j,y.e (tY + 2 * k) = ∑ ℓ∈range 16,Gw inp (QK inp k) ℓ * E ℓ) ∧
      (∀ c,c≠34→c≠36→c≠38 → ¬ (tY≤c∧c < tY + 1392)→y.e c=x.e c))
    (fun j y w1 w2 h ↦ h) x ⟨fun m h ↦ absurd h (by lia),fun _ _ _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1,H.1.2⟩
  rintro j hj y hy ⟨h1,h2⟩
  have a2:1 * j + aXs < 2 ^ 64:=by unfold aXs; lia
  refine sq (F_adr y hy (d:=166) (base:=aXs) (m:=1) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4,i4,f4⟩ ↦ ?_
  refine sq (F_ldI y4 169 166 i4 a2) fun y5 ⟨e5,i5,f5⟩ ↦ ?_
  have hq5:y5.i 169=toWord (QK inp j):=by
    rw [i5,ldw_inp (by unfold Gd aXs; lia) (by unfold Zw aXs; lia),QK,show 1 * j + aXs=aXs + j by lia,
      toWord_toNat]
  have hz:Zw tE∧Zw (tE + 31)∧tE % 2=0:=by unfold Zw tE; lia
  refine sq (sDotA y5 hz hq5 (hq j hj)) fun y6 ⟨e6,f6,g6⟩ ↦ ?_
  have hy6:y6.i 160=toWord j:=by
    rw [g6 160 (by decide) (by decide) (by decide) (by decide) (by decide),f5 160 (by decide),
      f4 160 (by decide) (by decide) (by decide),hy]
  have a3:2 * j + tY < 2 ^ 64:=by unfold tY; lia
  refine sq (F_adr y6 hy6 (d:=166) (base:=tY) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y8 ⟨e8,i8,f8⟩ ↦ ?_
  refine sq1 (F_stE y8 166 34 i8 a3 (by unfold Zw tY; lia) (by unfold tY; lia)) fun y9 ⟨i9,e9,f9⟩ ↦ ?_
  have v:y6.e 34 = ∑ ℓ∈range 16,Gw inp (QK inp j) ℓ * E ℓ:=by
    rw [e6]
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    have:=mem_range.1 hℓ
    rw [e5,e4,h2 _ (by unfold tE; lia) (by unfold tE; lia) (by unfold tE; lia) (by unfold tE tY; lia),
      hE ℓ this]
  refine ⟨fun k hk ↦ ?_,fun c c1 c2 c3 c4 ↦ ?_⟩
  · rw [show tY + 2 * k=2 * k + tY by lia]
    by_cases e:k=j
    · subst e; rw [e9,e8,v]
    · rw [f9 _ (by lia),e8,f6 _ (by unfold tY; lia) (by unfold tY; lia) (by unfold tY; lia),e5,e4,
        show 2 * k + tY=tY + 2 * k by lia,h1 k (by lia)]
  · rw [f9 _ (by omega),e8,f6 c c1 c2 c3,e5,e4,h2 c c1 c2 c3 c4]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
variable {inp:ℕ→Word}
def sBit (rv ri:ℕ) (p q:Q):Q :=
  .seq (.opI .shr 172 rv ri) (.seq (.setI 173 1) (.seq (.opI .and 172 172 173) (.ite 172 p q)))
def FB (x y:QS):Prop:=y.e=x.e ∧ ∀ r,r≠172→ r≠173→y.i r=x.i r
theorem F_bit {P:QS→Prop} (x:QS) {rv ri v i:ℕ} {p q:Q} (hv:x.i rv=toWord v) (hi:x.i ri=toWord i)
    (hv':v < 2 ^ 64) (hi':i < 64) (h1:4≤rv) (h2:4≤ri) (h3:rv≠172) (h4:ri≠172)
    (hp : ∀ y,FB x y→v.testBit i=true→At P (evalQ inp p y))
    (hq : ∀ y,FB x y→v.testBit i=false→At P (evalQ inp q y)):At P (evalQ inp (sBit rv ri p q) x):=by
  unfold sBit
  refine sq (F_opI x .shr 172 rv ri h1 h2) fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_setI y1 173 1) fun y2 ⟨e2,i2,f2⟩ ↦ ?_
  refine sq (F_opI y2 .and 172 172 173 (by decide) (by decide)) fun y3 ⟨e3,i3,f3⟩ ↦ ?_
  have fl:y3.i 172=XOp.and.eval (XOp.shr.eval (toWord v) (toWord i)) 1:=by
    rw [i3,f2 172 (by decide),i1,i2,hv,hi]
  have fb:FB x y3:=⟨by rw [e3,e2,e1],fun r r1 r2 ↦ by rw [f3 r r1,f2 r r2,f1 r r1]⟩
  refine F_ite (fun h ↦ hp y3 fb ?_) fun h ↦ hq y3 fb ?_
  · rw [fl,ne_eq,bit_flag hv' hi'] at h; simpa using h
  · rwa [fl,bit_flag hv' hi'] at h
                         def tG:ℕ:=8400102400
                           def tPk:ℕ:=8400102500
def gM (j:ℕ):E2:=(∏ v∈range 16,(ptM (2 ^ (4 + j)) + ptM v)) * cEm⁻¹
def sGj (j:ℕ):Q := .seq (.setI 172 (toWord (2 ^ (4 + j)))) (.seq (.ptE 44 172) (.seq (sProd 44 16 46)
  (.seq (.mulE 46 46 40) (.seq (.setI 170 (toWord (tG + 2 * j))) (.stE 170 46)))))
theorem sGj_spec (x:QS) {j:ℕ} (hj:j < 4) (h40:x.e 40=cEm⁻¹) :
    At (fun y ↦ y.e (tG + 2 * j)=gM j∧(∀ c,c≠44→c≠46→c≠58→c≠tG + 2 * j→y.e c=x.e c))
      (evalQ inp (sGj j) x):=by
  unfold sGj
  have hp:2 ^ (4 + j) < 2 ^ 64:=Nat.pow_lt_pow_right (by lia) (by lia)
  have ha:tG + 2 * j < 2 ^ 64:=by unfold tG; lia
  refine sq (F_setI x 172 _) fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ptE y1 44 172 i1 hp) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine sq (sProd_spec y2 (by lia) (by decide) (by decide) (by decide)) fun y3 ⟨e3,f3,g3⟩ ↦ ?_
  refine sq (F_mulE y3 46 46 40) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
  refine sq (F_setI y4 170 _) fun y5 ⟨e5,i5,f5⟩ ↦ ?_
  refine sq1 (F_stE y5 170 46 i5 ha (by unfold Zw tG; lia) (by unfold tG; lia)) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
  refine ⟨?_,fun c c1 c2 c3 c4 ↦ by rw [f6 c c4,e5,f4 c c2,f3 c c3 c2,f2 c c1,e1]⟩
  rw [e6,e5,e4,e3,e2,f3 40 (by decide) (by decide),f2 40 (by decide),e1,h40,gM]; rfl
def sGam:Q := .seq (.invE 40 28) (.seq (sGj 0) (.seq (sGj 1) (.seq (sGj 2) (sGj 3))))
theorem sGam_spec (x:QS) (h28:x.e 28=cEm) :
    At (fun y ↦ (∀ j < 4,y.e (tG + 2 * j)=gM j) ∧
      (∀ c,c≠40→c≠44→c≠46→c≠58 → ¬ (tG≤c∧c < tG + 8)→y.e c=x.e c))
      (evalQ inp sGam x):=by
  unfold sGam
  refine sq (F_invE x 40 28) fun y0 ⟨i0,e0,f0⟩ ↦ ?_
  rw [h28] at e0
  refine sq (sGj_spec y0 (j:=0) (by lia) e0) fun y1 ⟨a1,f1⟩ ↦ ?_
  have e1:y1.e 40=cEm⁻¹:=by rw [f1 40 (by decide) (by decide) (by decide) (by unfold tG; lia),e0]
  refine sq (sGj_spec y1 (j:=1) (by lia) e1) fun y2 ⟨a2,f2⟩ ↦ ?_
  have e2:y2.e 40=cEm⁻¹:=by rw [f2 40 (by decide) (by decide) (by decide) (by unfold tG; lia),e1]
  refine sq (sGj_spec y2 (j:=2) (by lia) e2) fun y3 ⟨a3,f3⟩ ↦ ?_
  have e3:y3.e 40=cEm⁻¹:=by rw [f3 40 (by decide) (by decide) (by decide) (by unfold tG; lia),e2]
  refine sq1 (sGj_spec y3 (j:=3) (by lia) e3) fun y4 ⟨a4,f4⟩ ↦ ⟨fun j hj ↦ ?_,fun c c1 c2 c3 c4 c5 ↦ ?_⟩
  · have:j=0∨j=1∨j=2∨j=3:=by lia
    rcases this with rfl | rfl | rfl | rfl
    · rw [f4 _ (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia),
        f3 _ (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia),
        f2 _ (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia),a1]
    · rw [f4 _ (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia),
        f3 _ (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia),a2]
    · rw [f4 _ (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia),a3]
    · exact a4
  · rw [f4 c c2 c3 c4 (by lia),f3 c c2 c3 c4 (by lia),f2 c c2 c3 c4 (by lia),f1 c c2 c3 c4 (by lia),
      f0 c c1]
def spanM (k v:ℕ):E2 := ∑ j∈range k,if v.testBit j then gM j else 0
def sSpan (k:ℕ):Q := .seq (.cstE 46 0 0) (forQ 164 k (sBit 163 164
  (.seq (adr 170 tG 2 164) (.seq (.ldE 32 170) (.addE 46 46 32))) (.setI 173 0)))
theorem sSpan_spec (x:QS) {k v:ℕ} (hk:k≤4) (hv:v < 2 ^ 64) (hx:x.i 163=toWord v)
    (hG : ∀ j < 4,x.e (tG + 2 * j)=gM j) :
    At (fun y ↦ y.e 46=spanM k v∧(∀ c,c≠32→c≠46→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠172→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp (sSpan k) x):=by
  unfold sSpan
  refine sq (F_cstE x 46 0 0) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
  have H:=forQ_spec (inp:=inp) (r:=164) (n:=k) (b:=sBit 163 164
    (.seq (adr 170 tG 2 164) (.seq (.ldE 32 170) (.addE 46 46 32))) (.setI 173 0))
    (by simp [wrI,adr,sBit]) (by decide) (by decide) (by lia)
    (fun j y ↦ y.e 46=spanM j v∧(∀ c,c≠32→c≠46→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠172→ r≠173→ r≠174→y.i r=x.i r)
    (fun j y w1 w2 ⟨h1,h2,h3⟩ ↦ ⟨h1,h2,fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1,Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    y1 ⟨by rw [e1,spanM,sum_range_zero]; exact cst_zero,fun c c1 c2 ↦ f1 c c2,fun r _ _ _ _ _ ↦ by rw [i1]⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1,h2,h3⟩
  have hv':y.i 163=toWord v:=by rw [h3 163 (by decide) (by decide) (by decide) (by decide) (by decide),hx]
  refine F_bit y hv' hy hv (by lia) (by decide) (by decide) (by decide) (by decide)
    (fun y0 ⟨b1,b2⟩ hb ↦ ?_) fun y0 ⟨b1,b2⟩ hb ↦ ?_
  · have hy0:y0.i 164=toWord j:=by rw [b2 164 (by decide) (by decide),hy]
    refine sq (F_adr y0 hy0 (d:=170) (base:=tG) (m:=2) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4,i4,f4⟩ ↦ ?_
    refine sq (F_ldE y4 32 170 i4 (by unfold tG; lia)) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
    refine sq1 (F_addE y5 46 46 32) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
    refine ⟨?_,fun c c1 c2 ↦ by rw [f6 c c2,f5 c c1,e4,b1,h2 c c1 c2],fun r r1 r2 r3 r4 r5 ↦ by
      rw [i6,i5,f4 r r2 r4 r5,b2 r r3 r4,h3 r r1 r2 r3 r4 r5]⟩
    rw [e6,f5 46 (by decide),e5,e4,b1,h1,ldv_zone (by unfold Zw tG; lia) (by unfold tG; lia),e4,b1,
      h2 _ (by unfold tG; lia) (by unfold tG; lia),show 2 * j + tG=tG + 2 * j by lia,hG j (by lia),
      spanM,spanM,sum_range_succ,if_pos hb]
  · refine sq1 (F_setI y0 173 0) fun y6 ⟨e6,i6,f6⟩ ↦ ?_
    refine ⟨?_,fun c c1 c2 ↦ by rw [e6,b1,h2 c c1 c2],fun r r1 r2 r3 r4 r5 ↦ by
      rw [f6 r r4,b2 r r3 r4,h3 r r1 r2 r3 r4 r5]⟩
    rw [e6,b1,h1,spanM,spanM,sum_range_succ,if_neg (by simp [hb]),add_zero]
def PkM (k:ℕ) (y:E2):E2 :=
  (∏ v∈range (2 ^ k),(y + spanM k v)) * (∏ v∈range (2 ^ k),(gM k + spanM k v))⁻¹
def sPkk (k:ℕ):Q := .seq (.cstE 40 1 0) (.seq (.cstE 42 1 0) (.seq (.setI 170 (toWord (tG + 2 * k)))
  (.seq (.ldE 44 170) (.seq (forQ 163 (2 ^ k) (.seq (sSpan k) (.seq (.addE 32 24 46) (.seq (.mulE 40 40 32)
  (.seq (.addE 32 44 46) (.mulE 42 42 32)))))) (.seq (.invE 42 42) (.seq (.mulE 40 40 42)
  (.seq (.setI 170 (toWord (tPk + 2 * k))) (.stE 170 40))))))))
theorem sPkk_spec (x:QS) {k:ℕ} (hk:k < 4) (hG : ∀ j < 4,x.e (tG + 2 * j)=gM j) :
    At (fun y ↦ y.e (tPk + 2 * k)=PkM k (x.e 24) ∧
      (∀ c,c≠32→c≠40→c≠42→c≠44→c≠46→c≠tPk + 2 * k→y.e c=x.e c))
      (evalQ inp (sPkk k) x):=by
  unfold sPkk
  have hpk:2 ^ k≤8:=by
    have:2 ^ k≤2 ^ 3:=Nat.pow_le_pow_right (by lia) (by lia)
    simpa using this
  refine sq (F_cstE x 40 1 0) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
  refine sq (F_cstE y1 42 1 0) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine sq (F_setI y2 170 _) fun y3 ⟨e3,i3,f3⟩ ↦ ?_
  refine sq (F_ldE y3 44 170 i3 (by unfold tG; lia)) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
  have v44:y4.e 44=gM k:=by
    rw [e4,ldv_zone (by unfold Zw tG; lia) (by unfold tG; lia),e3,f2 _ (by unfold tG; lia),
      f1 _ (by unfold tG; lia),hG k hk]
  have H:=forQ_spec (inp:=inp) (r:=163) (n:=2 ^ k) (b := .seq (sSpan k) (.seq (.addE 32 24 46)
    (.seq (.mulE 40 40 32) (.seq (.addE 32 44 46) (.mulE 42 42 32)))))
    (by simp [wrI,adr,sSpan,sBit,forQ,inc]) (by decide) (by decide) (by lia)
    (fun j y ↦ y.e 40 = ∏ v∈range j,(x.e 24 + spanM k v)∧y.e 42 = ∏ v∈range j,(gM k + spanM k v) ∧
      (∀ c,c≠32→c≠40→c≠42→c≠44→c≠46→y.e c=x.e c)∧y.e 44=gM k)
    (fun j y w1 w2 h ↦ h) y4 ⟨by rw [f4 40 (by decide),e3,f2 40 (by decide),e1,prod_range_zero]; exact cst_one,
      by rw [f4 42 (by decide),e3,e2,prod_range_zero]; exact cst_one,
      fun c c1 c2 c3 c4 c5 ↦ by rw [f4 c c4,e3,f2 c c3,f1 c c2],v44⟩ ?_
  · refine sq (R:=fun y ↦ y.e 40 = ∏ v∈range (2 ^ k),(x.e 24 + spanM k v) ∧
      y.e 42 = ∏ v∈range (2 ^ k),(gM k + spanM k v) ∧
      (∀ c,c≠32→c≠40→c≠42→c≠44→c≠46→y.e c=x.e c)∧y.e 44=gM k) H.1
      fun y5 ⟨a5,b5,f5,g5⟩ ↦ ?_
    refine sq (F_invE y5 42 42) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
    refine sq (F_mulE y6 40 40 42) fun y7 ⟨i7,e7,f7⟩ ↦ ?_
    refine sq (F_setI y7 170 _) fun y8 ⟨e8,i8,f8⟩ ↦ ?_
    refine sq1 (F_stE y8 170 40 i8 (by unfold tPk; lia) (by unfold Zw tPk; lia) (by unfold tPk; lia))
      fun y9 ⟨i9,e9,f9⟩ ↦ ⟨?_,fun c c1 c2 c3 c4 c5 c6 ↦ ?_⟩
    · rw [e9,e8,e7,f6 40 (by decide),e6,a5,b5,PkM]
    · rw [f9 c c6,e8,f7 c c2,f6 c c3,f5 c c1 c2 c3 c4 c5]
  rintro j hj y hy ⟨h1,h2,h3,h4⟩
  have hG' : ∀ j < 4,y.e (tG + 2 * j)=gM j:=fun j hj ↦ by
    rw [h3 _ (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia)
      (by unfold tG; lia),hG j hj]
  refine sq (sSpan_spec y (by lia) (by lia) hy hG') fun y1 ⟨a1,f1,_⟩ ↦ ?_
  refine sq (F_addE y1 32 24 46) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine sq (F_mulE y2 40 40 32) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
  refine sq (F_addE y3 32 44 46) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
  refine sq1 (F_mulE y4 42 42 32) fun y5 ⟨i5,e5,f5⟩ ↦ ⟨?_,?_,fun c c1 c2 c3 c4 c5 ↦ ?_,?_⟩
  · rw [f5 40 (by decide),f4 40 (by decide),e3,f2 40 (by decide),e2,f1 40 (by decide) (by decide),a1,
      f1 24 (by decide) (by decide),h1,h3 24 (by decide) (by decide) (by decide) (by decide) (by decide),
      prod_range_succ]
  · rw [e5,f4 42 (by decide),e4,f3 42 (by decide),f3 44 (by decide),f3 46 (by decide),f2 42 (by decide),f2 44 (by decide),
      f2 46 (by decide),a1,f1 42 (by decide) (by decide),f1 44 (by decide) (by decide),h2,h4,prod_range_succ]
  · rw [f5 c c3,f4 c c1,f3 c c2,f2 c c1,f1 c c1 c5,h3 c c1 c2 c3 c4 c5]
  · rw [f5 44 (by decide),f4 44 (by decide),f3 44 (by decide),f2 44 (by decide),f1 44 (by decide) (by decide),h4]
def sPks:Q := .seq (sPkk 0) (.seq (sPkk 1) (.seq (sPkk 2) (sPkk 3)))
theorem sPks_spec (x:QS) (hG : ∀ j < 4,x.e (tG + 2 * j)=gM j) :
    At (fun y ↦ (∀ k < 4,y.e (tPk + 2 * k)=PkM k (x.e 24)) ∧
      (∀ c,c≠32→c≠40→c≠42→c≠44→c≠46 → ¬ (tPk≤c∧c < tPk + 8)→y.e c=x.e c))
      (evalQ inp sPks x):=by
  unfold sPks
  have fG : ∀ y:QS,(∀ c,c≠32→c≠40→c≠42→c≠44→c≠46 → ¬ (tPk≤c∧c < tPk + 8) →
      y.e c=x.e c) → ∀ j < 4,y.e (tG + 2 * j)=gM j:=fun y h j hj ↦ by
    rw [h _ (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia) (by unfold tG; lia)
      (by unfold tG; lia) (by unfold tG tPk; lia),hG j hj]
  refine sq (sPkk_spec x (k:=0) (by lia) hG) fun y1 ⟨a1,f1⟩ ↦ ?_
  have g1 : ∀ c,c≠32→c≠40→c≠42→c≠44→c≠46 → ¬ (tPk≤c∧c < tPk + 8)→y1.e c=x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ f1 c c1 c2 c3 c4 c5 (by unfold tPk at *; lia)
  have z1:y1.e 24=x.e 24:=g1 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; lia)
  refine sq (sPkk_spec y1 (k:=1) (by lia) (fG y1 g1)) fun y2 ⟨a2,f2⟩ ↦ ?_
  have g2 : ∀ c,c≠32→c≠40→c≠42→c≠44→c≠46 → ¬ (tPk≤c∧c < tPk + 8)→y2.e c=x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ by rw [f2 c c1 c2 c3 c4 c5 (by unfold tPk at *; lia),g1 c c1 c2 c3 c4 c5 c6]
  have z2:y2.e 24=x.e 24:=g2 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; lia)
  refine sq (sPkk_spec y2 (k:=2) (by lia) (fG y2 g2)) fun y3 ⟨a3,f3⟩ ↦ ?_
  have g3 : ∀ c,c≠32→c≠40→c≠42→c≠44→c≠46 → ¬ (tPk≤c∧c < tPk + 8)→y3.e c=x.e c :=
    fun c c1 c2 c3 c4 c5 c6 ↦ by rw [f3 c c1 c2 c3 c4 c5 (by unfold tPk at *; lia),g2 c c1 c2 c3 c4 c5 c6]
  have z3:y3.e 24=x.e 24:=g3 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold tPk; lia)
  refine sq1 (sPkk_spec y3 (k:=3) (by lia) (fG y3 g3)) fun y4 ⟨a4,f4⟩ ↦ ⟨fun k hk ↦ ?_,fun c c1 c2 c3 c4 c5 c6 ↦ ?_⟩
  · have:k=0∨k=1∨k=2∨k=3:=by lia
    have q : ∀ c,tPk≤c→c < tPk + 8→c≠32∧c≠40∧c≠42∧c≠44∧c≠46:=fun c h1 h2 ↦ by
      unfold tPk at *; lia
    rcases this with rfl | rfl | rfl | rfl
    · have:=q (tPk + 2 * 0) (by lia) (by lia)
      rw [f4 _ this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2 (by lia),
        f3 _ this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2 (by lia),
        f2 _ this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2 (by lia),a1]
    · have:=q (tPk + 2 * 1) (by lia) (by lia)
      rw [f4 _ this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2 (by lia),
        f3 _ this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2 (by lia),a2,z1]
    · have:=q (tPk + 2 * 2) (by lia) (by lia)
      rw [f4 _ this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2 (by lia),a3,z2]
    · rw [a4,z3]
  · rw [f4 c c1 c2 c3 c4 c5 (by unfold tPk at *; lia),g3 c c1 c2 c3 c4 c5 c6]
def XpM (P:ℕ→E2) (c:ℕ):E2 := ∏ k∈range 4,if c.testBit k then P k else 1
def sXpI:Q:=forQ 164 4 (sBit 163 164 (.seq (adr 170 tPk 2 164) (.seq (.ldE 42 170) (.mulE 40 40 42)))
  (.setI 173 0))
theorem sXpI_spec (x:QS) {c:ℕ} {P:ℕ→E2} (hc:c < 16) (hx:x.i 163=toWord c)
    (hP : ∀ k < 4,x.e (tPk + 2 * k)=P k) :
    At (fun y ↦ y.e 40=x.e 40 * XpM P c∧(∀ c,c≠40→c≠42→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠172→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp sXpI x):=by
  unfold sXpI
  have H:=forQ_spec (inp:=inp) (r:=164) (n:=4) (b:=sBit 163 164 (.seq (adr 170 tPk 2 164)
    (.seq (.ldE 42 170) (.mulE 40 40 42))) (.setI 173 0))
    (by simp [wrI,adr,sBit]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 40=x.e 40 * ∏ k∈range j,(if c.testBit k then P k else 1) ∧
      (∀ c,c≠40→c≠42→y.e c=x.e c) ∧
      ∀ r,r≠164→ r≠170→ r≠172→ r≠173→ r≠174→y.i r=x.i r)
    (fun j y w1 w2 ⟨h1,h2,h3⟩ ↦ ⟨h1,h2,fun r e1 e2 e3 e4 e5 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1,Function.update_of_ne e5]; exact h3 r e1 e2 e3 e4 e5⟩)
    x ⟨by rw [prod_range_zero,mul_one],fun _ _ _ ↦ rfl,fun _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1,h2,h3⟩
  have hv':y.i 163=toWord c:=by rw [h3 163 (by decide) (by decide) (by decide) (by decide) (by decide),hx]
  refine F_bit y hv' hy (by lia) (by lia) (by decide) (by decide) (by decide) (by decide)
    (fun y0 ⟨b1,b2⟩ hb ↦ ?_) fun y0 ⟨b1,b2⟩ hb ↦ ?_
  · have hy0:y0.i 164=toWord j:=by rw [b2 164 (by decide) (by decide),hy]
    refine sq (F_adr y0 hy0 (d:=170) (base:=tPk) (m:=2) (by decide) (by decide) (by decide) (by decide))
      fun y4 ⟨e4,i4,f4⟩ ↦ ?_
    refine sq (F_ldE y4 42 170 i4 (by unfold tPk; lia)) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
    refine sq1 (F_mulE y5 40 40 42) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
    refine ⟨?_,fun c c1 c2 ↦ by rw [f6 c c1,f5 c c2,e4,b1,h2 c c1 c2],fun r r1 r2 r3 r4 r5 ↦ by
      rw [i6,i5,f4 r r2 r4 r5,b2 r r3 r4,h3 r r1 r2 r3 r4 r5]⟩
    rw [e6,f5 40 (by decide),e5,e4,b1,h1,ldv_zone (by unfold Zw tPk; lia) (by unfold tPk; lia),e4,b1,
      h2 _ (by unfold tPk; lia) (by unfold tPk; lia),show 2 * j + tPk=tPk + 2 * j by lia,hP j (by lia),
      prod_range_succ,if_pos hb,mul_assoc]
  · refine sq1 (F_setI y0 173 0) fun y6 ⟨e6,i6,f6⟩ ↦ ?_
    refine ⟨?_,fun c c1 c2 ↦ by rw [e6,b1,h2 c c1 c2],fun r r1 r2 r3 r4 r5 ↦ by
      rw [f6 r r4,b2 r r3 r4,h3 r r1 r2 r3 r4 r5]⟩
    rw [e6,b1,h1,prod_range_succ,if_neg (by simp [hb]),mul_one]
def hM (inp:ℕ→Word) (c:ℕ):E2:=inE inp (aL + 96 + 2 * c)
def sHat:Q := .seq (.cstE 30 0 0) (forQ 163 16 (.seq (.cstE 40 1 0) (.seq sXpI (.seq (adr 166 (aL + 96) 2 163)
  (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40)))))))
theorem sHat_spec (x:QS) {P:ℕ→E2} (hP : ∀ k < 4,x.e (tPk + 2 * k)=P k) :
    At (fun y ↦ y.e 30 = ∑ c∈range 16,XpM P c * hM inp c∧(∀ c,c≠30→c≠40→c≠42→y.e c=x.e c))
      (evalQ inp sHat x):=by
  unfold sHat
  refine sq (F_cstE x 30 0 0) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
  have H:=forQ_spec (inp:=inp) (r:=163) (n:=16) (b := .seq (.cstE 40 1 0) (.seq sXpI
    (.seq (adr 166 (aL + 96) 2 163) (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40))))))
    (by simp [wrI,adr,sXpI,sBit,forQ,inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 30 = ∑ c∈range j,XpM P c * hM inp c∧(∀ c,c≠30→c≠40→c≠42→y.e c=x.e c))
    (fun j y w1 w2 h ↦ h) y1 ⟨by rw [e1,sum_range_zero]; exact cst_zero,fun c c1 c2 c3 ↦ f1 c c1⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1,h2⟩
  refine sq (F_cstE y 40 1 0) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  have hP2 : ∀ k < 4,y2.e (tPk + 2 * k)=P k:=fun k hk ↦ by
    rw [f2 _ (by unfold tPk; lia),h2 _ (by unfold tPk; lia) (by unfold tPk; lia) (by unfold tPk; lia),
      hP k hk]
  refine sq (sXpI_spec y2 hj (by rw [i2]; exact hy) hP2) fun y3 ⟨e3,f3,g3⟩ ↦ ?_
  have hy3:y3.i 163=toWord j:=by
    rw [g3 163 (by decide) (by decide) (by decide) (by decide) (by decide),i2,hy]
  refine sq (F_adr y3 hy3 (d:=166) (base:=aL + 96) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4,i4,f4⟩ ↦ ?_
  refine sq (F_ldE y4 42 166 i4 (by unfold aL; lia)) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
  refine sq (F_mulE y5 40 40 42) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
  refine sq1 (F_addE y6 30 30 40) fun y7 ⟨i7,e7,f7⟩ ↦ ⟨?_,fun c c1 c2 c3 ↦ ?_⟩
  · rw [e7,f6 30 (by decide),e6,f5 40 (by decide),f5 30 (by decide),e5,e4,e3,f3 30 (by decide) (by decide),
      f2 30 (by decide),e2,h1,ldv_inp (by unfold Gd aL; lia) (by unfold Zw aL; lia) (by unfold Zw aL; lia),
      cst_one,one_mul,sum_range_succ,hM,show 2 * j + (aL + 96)=aL + 96 + 2 * j by lia]
  · rw [f7 c c1,f6 c c2,f5 c c3,e4,f3 c c2 c3,f2 c c2,h2 c c1 c2 c3]
def rM (inp:ℕ→Word) (i:ℕ):E2:=inE inp (aL + 38 + 8 * i)
def VM (inp:ℕ→Word) (u:ℕ):E2:=inE inp (aL + 132 + 2 * u)
def sSV:Q := .seq (sEq (aL + 38) tE2) (forQ 163 15 (.seq (adr 170 tE2 2 163) (.seq (.ldE 40 170)
  (.seq (adr 166 (aL + 132) 2 163) (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40)))))))
theorem sSV_spec (x:QS) :
    At (fun y ↦ y.e 30=x.e 30 + ∑ u∈range 15,eqm (rM inp) u * VM inp u ∧
      (∀ c,c≠30→c≠40→c≠42→c≠58→c≠60→c≠62 → ¬ (tE2≤c∧c < tE2 + 32)→y.e c=x.e c))
      (evalQ inp sSV x):=by
  unfold sSV
  have hE:AZ tE2:=by unfold AZ tE2; lia
  refine sq (sEq_spec x (base:=aL + 38) (by unfold Inp aL; lia) hE) fun y1 ⟨a1,f1⟩ ↦ ?_
  have H:=forQ_spec (inp:=inp) (r:=163) (n:=15) (b := .seq (adr 170 tE2 2 163) (.seq (.ldE 40 170)
    (.seq (adr 166 (aL + 132) 2 163) (.seq (.ldE 42 166) (.seq (.mulE 40 40 42) (.addE 30 30 40))))))
    (by simp [wrI,adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 30=x.e 30 + ∑ u∈range j,eqm (rM inp) u * VM inp u ∧
      (∀ c,c≠30→c≠40→c≠42→c≠58→c≠60→c≠62 → ¬ (tE2≤c∧c < tE2 + 32)→y.e c=x.e c) ∧
      Arr y tE2 (eqm (rM inp)))
    (fun j y w1 w2 h ↦ h) y1 ⟨by rw [sum_range_zero,add_zero,f1 30 (by decide) (by decide) (by decide)
      (by unfold tE2; lia)],
      fun c c1 c2 c3 c4 c5 c6 c7 ↦ f1 c c4 c5 c6 c7,fun m hm ↦ by rw [a1 m hm]; rfl⟩ ?_
  · exact ⟨H.1.1,H.1.2.1⟩
  rintro j hj y hy ⟨h1,h2,h3⟩
  refine sq (F_adr y hy (d:=170) (base:=tE2) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4,i4,f4⟩ ↦ ?_
  refine sq (F_ldE y4 40 170 i4 (by unfold tE2; lia)) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
  have hy5:y5.i 163=toWord j:=by rw [i5,f4 163 (by decide) (by decide) (by decide),hy]
  refine sq (F_adr y5 hy5 (d:=166) (base:=aL + 132) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y6 ⟨e6,i6,f6⟩ ↦ ?_
  refine sq (F_ldE y6 42 166 i6 (by unfold aL; lia)) fun y7 ⟨i7,e7,f7⟩ ↦ ?_
  refine sq (F_mulE y7 40 40 42) fun y8 ⟨i8,e8,f8⟩ ↦ ?_
  refine sq1 (F_addE y8 30 30 40) fun y9 ⟨i9,e9,f9⟩ ↦ ⟨?_,fun c c1 c2 c3 c4 c5 c6 c7 ↦ ?_,fun m hm ↦ ?_⟩
  · rw [e9,f8 30 (by decide),e8,f7 30 (by decide),f7 40 (by decide),e7,e6,f5 30 (by decide),e5,e4,h1,
      ldv_zone (by unfold Zw tE2; lia) (by unfold tE2; lia),e4,show 2 * j + tE2=tE2 + 2 * j by lia,
      h3 j (by lia),ldv_inp (by unfold Gd aL; lia) (by unfold Zw aL; lia) (by unfold Zw aL; lia),
      sum_range_succ,VM,add_assoc,show 2 * j + (aL + 132)=aL + 132 + 2 * j by lia]
  · rw [f9 c c1,f8 c c2,f7 c c3,e6,f5 c c2,e4,h2 c c1 c2 c3 c4 c5 c6 c7]
  · rw [f9 _ (by unfold tE2; lia),f8 _ (by unfold tE2; lia),f7 _ (by unfold tE2; lia),e6,
      f5 _ (by unfold tE2; lia),e4,h3 m hm]
def sR58:Q := .seq (.cstE 40 1 0) (.seq (forQ 164 4 (.seq (adr 170 (aL + 38) 8 164) (.seq (.ldE 42 170)
  (.mulE 40 40 42)))) (.seq (.invE 40 40) (.mulE 30 30 40)))
theorem sR58_spec (x:QS) :
    At (fun y ↦ y.e 30=x.e 30 * (∏ i∈range 4,rM inp i)⁻¹∧(∀ c,c≠30→c≠40→c≠42→y.e c=x.e c))
      (evalQ inp sR58 x):=by
  unfold sR58
  refine sq (F_cstE x 40 1 0) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
  have H:=forQ_spec (inp:=inp) (r:=164) (n:=4) (b := .seq (adr 170 (aL + 38) 8 164) (.seq (.ldE 42 170)
    (.mulE 40 40 42))) (by simp [wrI,adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ y.e 40 = ∏ i∈range j,rM inp i∧(∀ c,c≠40→c≠42→y.e c=x.e c))
    (fun j y w1 w2 h ↦ h) y1 ⟨by rw [e1,prod_range_zero]; exact cst_one,fun c c1 c2 ↦ f1 c c1⟩ ?_
  · refine sq (R:=fun y ↦ y.e 40 = ∏ i∈range 4,rM inp i∧(∀ c,c≠40→c≠42→y.e c=x.e c)) H.1
      fun y2 ⟨a2,f2⟩ ↦ ?_
    refine sq (F_invE y2 40 40) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
    refine sq1 (F_mulE y3 30 30 40) fun y4 ⟨i4,e4,f4⟩ ↦ ⟨?_,fun c c1 c2 c3 ↦ ?_⟩
    · rw [e4,e3,f3 30 (by decide),a2,f2 30 (by decide) (by decide)]
    · rw [f4 c c1,f3 c c2,f2 c c2 c3]
  rintro j hj y hy ⟨h1,h2⟩
  refine sq (F_adr y hy (d:=170) (base:=aL + 38) (m:=8) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4,i4,f4⟩ ↦ ?_
  refine sq (F_ldE y4 42 170 i4 (by unfold aL; lia)) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
  refine sq1 (F_mulE y5 40 40 42) fun y6 ⟨i6,e6,f6⟩ ↦ ⟨?_,fun c c1 c2 ↦ ?_⟩
  · rw [e6,e5,f5 40 (by decide),e4,h1,ldv_inp (by unfold Gd aL; lia) (by unfold Zw aL; lia)
      (by unfold Zw aL; lia),prod_range_succ,rM,show 8 * j + (aL + 38)=aL + 38 + 8 * j by lia]
  · rw [f6 c c1,f5 c c2,e4,h2 c c1 c2]
def V15M (inp:ℕ→Word) (ζ:E2):E2 :=
  (∑ c∈range 16,XpM (fun k ↦ PkM k ζ) c * hM inp c + ∑ u∈range 15,eqm (rM inp) u * VM inp u) *
    (∏ i∈range 4,rM inp i)⁻¹
def sV15:Q := .seq sGam (.seq sPks (.seq sHat (.seq sSV sR58)))
def InV (c:ℕ):Prop:=(tG≤c∧c < tG + 8)∨(tPk≤c∧c < tPk + 8)∨(tE2≤c∧c < tE2 + 32)
theorem sV15_spec (x:QS) (h28:x.e 28=cEm) :
    At (fun y ↦ y.e 30=V15M inp (x.e 24)∧(∀ c,64≤c → ¬ InV c→y.e c=x.e c)) (evalQ inp sV15 x):=by
  unfold sV15
  refine sq (sGam_spec x h28) fun y1 ⟨a1,f1⟩ ↦ ?_
  refine sq (sPks_spec y1 a1) fun y2 ⟨a2,f2⟩ ↦ ?_
  refine sq (sHat_spec y2 a2) fun y3 ⟨a3,f3⟩ ↦ ?_
  refine sq (sSV_spec y3) fun y4 ⟨a4,f4⟩ ↦ ?_
  refine sq1 (sR58_spec y4) fun y5 ⟨a5,f5⟩ ↦ ⟨?_,fun c c0 c1 ↦ ?_⟩
  · rw [a5,a4,a3,V15M,f1 24 (by decide) (by decide) (by decide) (by decide) (by unfold tG; omega)]
  · unfold InV at c1
    rw [f5 c (by omega) (by omega) (by omega),f4 c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega),f3 c (by omega) (by omega) (by omega),f2 c (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega),f1 c (by omega) (by omega) (by omega) (by omega) (by omega)]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
variable {inp:ℕ→Word}
                                     def tP:ℕ:=8400102600
                           def tV:ℕ:=8400102700
noncomputable def WiM (i:ℕ):E2[X] := ∏ v∈range (2 ^ i),(X + C (ptM v))
def cBM (i:ℕ):E2 := ∏ v∈range (2 ^ i),(ptM (2 ^ i) + ptM v)
def sPW (n:ℕ):Q:=forQ 161 n (.seq (.ptE 48 161) (sSt tP tZ))
def Rg (c:ℕ):Prop:=42≤c∧c≤58
def RgS (c:ℕ):Prop:=48≤c∧c≤56
theorem sPW_spec (x:QS) {n:ℕ} {p:E2[X]} (hn:n≤2 ^ 32) (hP:Arr x tP p.coeff) (hZ:Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tP ((∏ v∈range n,(X + C (ptM v))) * p).coeff∧Arr y tZ (fun _ ↦ 0) ∧
      (∀ c,¬ RgS c → ¬ (tP≤c∧c < tP + 32)→y.e c=x.e c) ∧
      ∀ r,r≠161→ r≠164→ r≠170→ r≠171→ r≠173→ r≠174→y.i r=x.i r) (evalQ inp (sPW n) x):=by
  unfold sPW
  have hZ':AZ tZ:=by unfold AZ tZ; lia
  have hP':AZ tP:=by unfold AZ tP; lia
  have H:=forQ_spec (inp:=inp) (r:=161) (n:=n) (b := .seq (.ptE 48 161) (sSt tP tZ))
    (by simp [wrI,sSt,forQ,adr,inc]) (by decide) (by decide) (by lia)
    (fun j y ↦ Arr y tP ((∏ v∈range j,(X + C (ptM v)):E2[X]) * p).coeff∧Arr y tZ (fun _ ↦ 0) ∧
      (∀ c,¬ RgS c → ¬ (tP≤c∧c < tP + 32)→y.e c=x.e c) ∧
      ∀ r,r≠161→ r≠164→ r≠170→ r≠171→ r≠173→ r≠174→y.i r=x.i r)
    (fun j y w1 w2 ⟨h1,h2,h3,h4⟩ ↦ ⟨h1,h2,h3,fun r e1 e2 e3 e4 e5 e6 ↦ by
      simp only [setIs_i]; rw [Function.update_of_ne e1,Function.update_of_ne e6]; exact h4 r e1 e2 e3 e4 e5 e6⟩)
    x ⟨by rw [prod_range_zero,one_mul]; exact hP,hZ,fun _ _ _ ↦ rfl,fun _ _ _ _ _ _ _ ↦ rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1,h2,h3,h4⟩
  refine sq (F_ptE y 48 161 hy (by lia)) fun y1 ⟨i1,e1,f1⟩ ↦ ?_
  have t1:Arr y1 tP ((∏ v∈range j,(X + C (ptM v)):E2[X]) * p).coeff:=fun m hm ↦ by
    rw [f1 _ (by unfold tP; lia),h1 m hm]
  have t2:Arr y1 tZ (fun _ ↦ 0):=fun m hm ↦ by rw [f1 _ (by unfold tZ; lia),h2 m hm]
  refine sq1 (sSt_spec y1 hP' hZ' (by unfold tP tZ; lia) t1 t2) fun y2 ⟨a3,f3,g3⟩ ↦ ?_
  refine ⟨fun m hm ↦ ?_,fun m hm ↦ ?_,fun c c1 c2 ↦ ?_,fun r r1 r2 r3 r4 r5 r6 ↦ ?_⟩
  · rw [a3 m hm,e1,prod_range_succ,mul_comm _ (X + C _),mul_assoc,← step_mul]; rfl
  · rw [f3 _ (by unfold tZ; lia) (by unfold tZ; lia) (by unfold tZ; lia) (by unfold tZ; lia)
      (by unfold tP tZ; lia),t2 m hm]
  · unfold RgS at c1
    rw [f3 c (by lia) (by lia) (by lia) (by lia) c2,f1 c (by lia),h3 c (by unfold RgS; lia) c2]
  · rw [g3 r r2 r3 r4 r5 r6,i1,h4 r r1 r2 r3 r4 r5 r6]
def sNb (i:ℕ):Q := .seq (.setI 175 (toWord i)) (sBit 162 175
  (.seq (sPW (2 ^ i)) (.seq (.setI 172 (toWord (2 ^ i))) (.seq (.ptE 46 172) (.seq (sProd 46 (2 ^ i) 42)
    (.mulE 44 44 42))))) (.setI 173 0))
theorem sNb_spec (x:QS) {i u:ℕ} {p:E2[X]} (hi:i < 4) (hu:u < 16) (hx:x.i 162=toWord u)
    (hP:Arr x tP p.coeff) (hZ:Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tP (if u.testBit i then WiM i * p else p).coeff∧Arr y tZ (fun _ ↦ 0) ∧
      y.e 44=x.e 44 * (if u.testBit i then cBM i else 1) ∧
      (∀ c,¬ Rg c → ¬ (tP≤c∧c < tP + 32)→y.e c=x.e c)∧y.i 162=x.i 162) (evalQ inp (sNb i) x):=by
  unfold sNb
  have hpi:2 ^ i≤8:=by
    have:2 ^ i≤2 ^ 3:=Nat.pow_le_pow_right (by lia) (by lia)
    simpa using this
  refine sq (F_setI x 175 (toWord i)) fun y0 ⟨e0,i0,f0⟩ ↦ ?_
  have hu0:y0.i 162=toWord u:=by rw [f0 162 (by decide),hx]
  refine F_bit y0 hu0 i0 (by lia) (by lia) (by decide) (by decide) (by decide) (by decide)
    (fun y1 ⟨b1,b2⟩ hb ↦ ?_) fun y1 ⟨b1,b2⟩ hb ↦ ?_
  · have hP1:Arr y1 tP p.coeff:=fun m hm ↦ by rw [b1,e0,hP m hm]
    have hZ1:Arr y1 tZ (fun _ ↦ 0):=fun m hm ↦ by rw [b1,e0,hZ m hm]
    refine sq (sPW_spec y1 (by lia) hP1 hZ1) fun y2 ⟨a2,z2,f2,g2⟩ ↦ ?_
    refine sq (F_setI y2 172 _) fun y3 ⟨e3,i3,f3⟩ ↦ ?_
    refine sq (F_ptE y3 46 172 i3 (by lia)) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
    refine sq (sProd_spec y4 (by lia) (by decide) (by decide) (by decide)) fun y5 ⟨e5,f5,g5⟩ ↦ ?_
    refine sq1 (F_mulE y5 44 44 42) fun y6 ⟨i6,e6,f6⟩ ↦ ⟨fun m hm ↦ ?_,fun m hm ↦ ?_,?_,fun c c1 c2 ↦ ?_,?_⟩
    · rw [f6 _ (by unfold tP; lia),f5 _ (by unfold tP; lia) (by unfold tP; lia),f4 _ (by unfold tP; lia),
        e3,a2 m hm,if_pos hb]; rfl
    · rw [f6 _ (by unfold tZ; lia),f5 _ (by unfold tZ; lia) (by unfold tZ; lia),f4 _ (by unfold tZ; lia),
        e3,z2 m hm]
    · rw [e6,e5,f5 44 (by decide) (by decide),f4 44 (by decide),e4,e3,
        f2 44 (by unfold RgS; lia) (by unfold tP; lia),b1,e0,if_pos hb,cBM]; rfl
    · unfold Rg at c1
      rw [f6 c (by lia),f5 c (by lia) (by lia),f4 c (by lia),e3,f2 c (by unfold RgS; lia) c2,b1,e0]
    · rw [i6,g5 162 (by decide) (by decide),i4,f3 162 (by decide),
        g2 162 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),b2 162 (by decide) (by decide),
        f0 162 (by decide)]
  · refine sq1 (F_setI y1 173 0) fun y6 ⟨e6,i6,f6⟩ ↦ ⟨fun m hm ↦ ?_,fun m hm ↦ ?_,?_,fun c c1 c2 ↦ ?_,?_⟩
    · rw [e6,b1,e0,if_neg (by simp [hb]),hP m hm]
    · rw [e6,b1,e0,hZ m hm]
    · rw [e6,b1,e0,if_neg (by simp [hb]),mul_one]
    · rw [e6,b1,e0]
    · rw [f6 162 (by decide),b2 162 (by decide) (by decide),f0 162 (by decide)]
theorem sNb_spec' (x:QS) {i u:ℕ} {p:E2[X]} (hi:i < 4) (hu:u < 16) (hx:x.i 162=toWord u)
    (hP:Arr x tP p.coeff) (hZ:Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tP ((if u.testBit i then WiM i else 1) * p).coeff∧Arr y tZ (fun _ ↦ 0) ∧
      y.e 44=(if u.testBit i then cBM i else 1) * x.e 44 ∧
      (∀ c,¬ Rg c → ¬ (tP≤c∧c < tP + 32)→y.e c=x.e c)∧y.i 162=x.i 162) (evalQ inp (sNb i) x):=by
  refine sq1 (sNb_spec x hi hu hx hP hZ) fun y ⟨a,b,c,d,e⟩ ↦ ⟨fun m hm ↦ ?_,b,?_,d,e⟩
  · rw [a m hm]; split_ifs <;> simp
  · rw [c,mul_comm]
def sAcV:Q:=forQ 164 16 (.seq (adr 170 tP 2 164) (.seq (.ldE 40 170) (.seq (.mulE 40 40 44)
  (.seq (adr 171 tV 2 164) (.seq (.ldE 42 171) (.seq (.addE 42 42 40) (.stE 171 42)))))))
theorem sAcV_spec (x:QS) {a P:ℕ→E2} (hV:Arr x tV a) (hP:Arr x tP P) :
    At (fun y ↦ Arr y tV (fun m ↦ a m + x.e 44 * P m) ∧
      (∀ c,c≠40→c≠42 → ¬ (tV≤c∧c < tV + 32)→y.e c=x.e c)∧y.i 162=x.i 162)
      (evalQ inp sAcV x):=by
  unfold sAcV
  have H:=forQ_spec (inp:=inp) (r:=164) (n:=16) (b := .seq (adr 170 tP 2 164) (.seq (.ldE 40 170)
    (.seq (.mulE 40 40 44) (.seq (adr 171 tV 2 164) (.seq (.ldE 42 171) (.seq (.addE 42 42 40) (.stE 171 42)))))))
    (by simp [wrI,adr]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < 16,y.e (tV + 2 * m)=if m < j then a m + x.e 44 * P m else a m) ∧
      (∀ c,c≠40→c≠42 → ¬ (tV≤c∧c < tV + 32)→y.e c=x.e c)∧y.i 162=x.i 162)
    (fun j y w1 w2 ⟨h1,h2,h3⟩ ↦ ⟨h1,h2,by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide),Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨fun m hm ↦ by rw [if_neg (by lia),hV m hm],fun _ _ _ _ ↦ rfl,rfl⟩ ?_
  · exact ⟨fun m hm ↦ by rw [H.1.1 m hm,if_pos hm],H.1.2⟩
  rintro j hj y hy ⟨h1,h2,h3⟩
  refine sq (F_adr y hy (d:=170) (base:=tP) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tP; lia)) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine sq (F_mulE y2 40 40 44) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
  have hy3:y3.i 164=toWord j:=by rw [i3,i2,f1 164 (by decide) (by decide) (by decide),hy]
  refine sq (F_adr y3 hy3 (d:=171) (base:=tV) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y4 ⟨e4,i4,f4⟩ ↦ ?_
  refine sq (F_ldE y4 42 171 i4 (by unfold tV; lia)) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
  refine sq (F_addE y5 42 42 40) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
  have hy6:y6.i 171=toWord (2 * j + tV):=by rw [i6,i5]; exact i4
  refine sq1 (F_stE y6 171 42 hy6 (by unfold tV; lia) (by unfold Zw tV; lia)
    (by unfold tV; lia)) fun y7 ⟨i7,e7,f7⟩ ↦ ⟨fun m hm ↦ ?_,fun c c1 c2 c3 ↦ ?_,?_⟩
  · by_cases e:m=j
    · subst e
      have v40:y5.e 40=P m * x.e 44:=by
        rw [f5 40 (by decide),e4,e3,e2,ldv_zone (by unfold Zw tP; lia) (by unfold tP; lia),f2 44 (by decide),
          e1,add_comm (2 * m),h2 _ (by unfold tP; lia) (by unfold tP; lia) (by unfold tP tV; lia),
          h2 44 (by decide) (by decide) (by unfold tV; lia),hP m hm]
      have v42:y5.e 42=a m:=by
        rw [e5,ldv_zone (by unfold Zw tV; lia) (by unfold tV; lia),e4,f3 _ (by unfold tV; lia),
          f2 _ (by unfold tV; lia),e1,add_comm (2 * m),h1 m hm,if_neg (by lia)]
      rw [add_comm,e7,e6,v40,v42,if_pos (by lia),mul_comm (P m)]
    · rw [f7 _ (by lia),f6 _ (by unfold tV; lia),f5 _ (by unfold tV; lia),e4,f3 _ (by unfold tV; lia),
        f2 _ (by unfold tV; lia),e1,h1 m hm]
      by_cases e':m < j
      · rw [if_pos e',if_pos (by lia)]
      · rw [if_neg e',if_neg (by lia)]
  · rw [f7 c (by lia),f6 c c2,f5 c c2,e4,f3 c c1,f2 c c1,e1,h2 c c1 c2 c3]
  · rw [i7,i6,i5,f4 162 (by decide) (by decide) (by decide),i3,i2,f1 162 (by decide) (by decide) (by decide),h3]
theorem F_iteS {P:QS→Prop} {r:ℕ} {p q t:Q} {x:QS} (h1:x.i r≠0→At P (evalQ inp (.seq p t) x))
    (h2:x.i r=0→At P (evalQ inp (.seq q t) x)):At P (evalQ inp (.seq (.ite r p q) t) x):=by
  unfold At at *; rw [ev_seq,ev_ite]; split
  · exact h2 ‹_›
  · exact h1 ‹_›
theorem sqL {P:QS→Prop} {a b t:Q} {x:QS} (h:At P (evalQ inp (.seq a (.seq b t)) x)) :
    At P (evalQ inp (.seq (.seq a b) t) x):=h
noncomputable def NovM (u:ℕ):E2[X] := ∏ i∈range 4,if u.testBit i then WiM i else 1
def scM (u:ℕ):E2:=(∏ i∈range 4,if u.testBit i then cBM i else 1)⁻¹
def VuM (inp:ℕ→Word) (v15:E2) (u:ℕ):E2:=if u=15 then v15 else VM inp u
def sVu:Q := .seq (sOneA tP) (.seq (.cstE 44 1 0) (.seq (sNb 0) (.seq (sNb 1) (.seq (sNb 2) (.seq (sNb 3)
  (.seq (.invE 44 44) (.seq (.setI 172 15) (.seq (.opI .xor 165 162 172)
  (.seq (.ite 165 (.seq (adr 166 (aL + 132) 2 162) (.ldE 46 166)) (.movE 46 30))
  (.seq (.mulE 44 44 46) sAcV))))))))))
theorem prod4 (g:ℕ→E2[X]) (p:E2[X]):g 3 * (g 2 * (g 1 * (g 0 * p)))=(∏ i∈range 4,g i) * p:=by
  simp only [prod_range_succ,prod_range_zero]; ring
theorem prod4' (g:ℕ→E2) (p:E2):g 3 * (g 2 * (g 1 * (g 0 * p)))=(∏ i∈range 4,g i) * p:=by
  simp only [prod_range_succ,prod_range_zero]; ring
theorem sVu_spec (x:QS) {u:ℕ} {A:E2[X]} (hu:u < 16) (hx:x.i 162=toWord u) (hV:Arr x tV A.coeff)
    (hZ:Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tV (A + C (VuM inp (x.e 30) u * scM u) * NovM u).coeff∧Arr y tZ (fun _ ↦ 0) ∧
      (∀ c,64≤c → ¬ (tP≤c∧c < tP + 32) → ¬ (tV≤c∧c < tV + 32)→y.e c=x.e c) ∧
      y.e 30=x.e 30∧y.i 162=x.i 162) (evalQ inp sVu x):=by
  unfold sVu
  have hP':AZ tP:=by unfold AZ tP; lia
  refine sq (sOneA_spec x hP') fun y1 ⟨a1,f1,g1⟩ ↦ ?_
  refine sq (F_cstE y1 44 1 0) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  have hu2:y2.i 162=toWord u:=by
    rw [i2,g1 162 (by decide) (by decide) (by decide) (by decide),hx]
  have P2:Arr y2 tP (1:E2[X]).coeff:=fun m hm ↦ by
    rw [f2 _ (by unfold tP; lia),a1 m hm,coeff_one]
  have Z2:Arr y2 tZ (fun _ ↦ 0):=fun m hm ↦ by
    rw [f2 _ (by unfold tZ; lia),f1 _ (by unfold tZ; lia) (by unfold tZ tP; lia),hZ m hm]
  refine sq (sNb_spec' y2 (i:=0) (by lia) hu hu2 P2 Z2) fun y3 ⟨P3,Z3,c3,f3,g3⟩ ↦ ?_
  refine sq (sNb_spec' y3 (i:=1) (by lia) hu (g3.trans hu2) P3 Z3) fun y4 ⟨P4,Z4,c4,f4,g4⟩ ↦ ?_
  refine sq (sNb_spec' y4 (i:=2) (by lia) hu (g4.trans (g3.trans hu2)) P4 Z4) fun y5 ⟨P5,Z5,c5,f5,g5⟩ ↦ ?_
  refine sq (sNb_spec' y5 (i:=3) (by lia) hu (g5.trans (g4.trans (g3.trans hu2))) P5 Z5)
    fun y6 ⟨P6,Z6,c6,f6,g6⟩ ↦ ?_
  have fr6 : ∀ c,¬ Rg c → ¬ (tP≤c∧c < tP + 32)→y6.e c=y2.e c:=fun c h1 h2 ↦ by
    rw [f6 c h1 h2,f5 c h1 h2,f4 c h1 h2,f3 c h1 h2]
  refine sq (F_invE y6 44 44) fun y7 ⟨i7,e7,f7⟩ ↦ ?_
  refine sq (F_setI y7 172 15) fun y8 ⟨e8,i8,f8⟩ ↦ ?_
  refine sq (F_opI y8 .xor 165 162 172 (by decide) (by decide)) fun y9 ⟨e9,i9,f9⟩ ↦ ?_
  have hu9:y9.i 165=XOp.xor.eval (toWord u) (toWord 15):=by
    rw [i9,i8,f8 162 (by decide),i7,g6,g5,g4,g3,hu2]; rfl
  have x30:y9.e 30=x.e 30:=by
    rw [e9,e8,f7 30 (by decide),fr6 30 (by unfold Rg; lia) (by unfold tP; lia),f2 30 (by decide),
      f1 30 (by decide) (by unfold tP; lia)]
  have w9:y9.e 44=scM u:=by
    rw [e9,e8,e7,c6,c5,c4,c3,e2,cst_one,scM]; simp only [prod_range_succ,prod_range_zero]; ring
  have P9:Arr y9 tP (NovM u).coeff:=fun m hm ↦ by
    have:((if u.testBit 3 then WiM 3 else 1) * ((if u.testBit 2 then WiM 2 else 1) *
        ((if u.testBit 1 then WiM 1 else 1) * ((if u.testBit 0 then WiM 0 else 1) * 1))):E2[X])=NovM u:=by
      simp only [NovM,prod_range_succ,prod_range_zero]; ring
    rw [e9,e8,f7 _ (by unfold tP; lia),P6 m hm,this]
  have V9:Arr y9 tV A.coeff:=fun m hm ↦ by
    rw [e9,e8,f7 _ (by unfold tV; lia),fr6 _ (by unfold Rg tV; lia) (by unfold tP tV; lia),
      f2 _ (by unfold tV; lia),f1 _ (by unfold tV; lia) (by unfold tP tV; lia),hV m hm]
  have fr9 : ∀ c,¬ Rg c → ¬ (tP≤c∧c < tP + 32)→c≠58→y9.e c=x.e c:=fun c h1 h2 h3 ↦ by
    rw [e9,e8,f7 c (by unfold Rg at h1; lia),fr6 c h1 h2,f2 c (by unfold Rg at h1; lia),f1 c h3 h2]
  have k : ∀ y10:QS,(∀ c,c≠46→y10.e c=y9.e c)→y10.e 46=VuM inp (x.e 30) u→y10.i 162=y9.i 162 →
      At (fun y ↦ Arr y tV (A + C (VuM inp (x.e 30) u * scM u) * NovM u).coeff∧Arr y tZ (fun _ ↦ 0) ∧
      (∀ c,64≤c → ¬ (tP≤c∧c < tP + 32) → ¬ (tV≤c∧c < tV + 32)→y.e c=x.e c) ∧
      y.e 30=x.e 30∧y.i 162=x.i 162) (evalQ inp (.seq (.mulE 44 44 46) sAcV) y10):=fun y10 f10 v10 g10 ↦ by
    refine sq (F_mulE y10 44 44 46) fun y11 ⟨i11,e11,f11⟩ ↦ ?_
    have V11:Arr y11 tV A.coeff:=fun m hm ↦ by
      rw [f11 _ (by unfold tV; lia),f10 _ (by unfold tV; lia),V9 m hm]
    have P11:Arr y11 tP (NovM u).coeff:=fun m hm ↦ by
      rw [f11 _ (by unfold tP; lia),f10 _ (by unfold tP; lia),P9 m hm]
    refine sq1 (sAcV_spec y11 V11 P11) fun y12 ⟨a12,f12,g12⟩ ↦ ⟨fun m hm ↦ ?_,fun m hm ↦ ?_,
      fun c c0 c1 c2 ↦ ?_,?_,?_⟩
    · rw [a12 m hm,e11,v10,f10 44 (by decide),w9,coeff_add,coeff_C_mul,mul_comm (scM u)]
    · rw [f12 _ (by unfold tZ; lia) (by unfold tZ; lia) (by unfold tZ tV; lia),f11 _ (by unfold tZ; lia),
        f10 _ (by unfold tZ; lia),e9,e8,f7 _ (by unfold tZ; lia),Z6 m hm]
    · rw [f12 c (by lia) (by lia) c2,f11 c (by lia),f10 c (by lia),
        fr9 c (by unfold Rg; lia) c1 (by lia)]
    · rw [f12 30 (by decide) (by decide) (by unfold tV; lia),f11 30 (by decide),f10 30 (by decide),x30]
    · rw [g12,i11,g10,f9 162 (by decide),f8 162 (by decide),i7,g6,g5,g4,g3,hu2,hx]
  refine F_iteS (fun h ↦ ?_) fun h ↦ ?_
  · rw [hu9,ne_eq,xor_ne (by lia) (by lia)] at h
    refine sqL (sq (F_adr y9 (j:=u) (d:=166) (base:=aL + 132) (m:=2) (by
      rw [f9 162 (by decide),f8 162 (by decide),i7,g6,g5,g4,g3,hu2]) (by decide) (by decide) (by decide)
      (by decide)) fun y10 ⟨e10,i10,f10⟩ ↦ ?_)
    refine sq (F_ldE y10 46 166 i10 (by unfold aL; lia)) fun y11 ⟨i11,e11,f11⟩ ↦ k y11 (fun c hc ↦ by
      rw [f11 c hc,e10]) ?_ (by rw [i11,f10 162 (by decide) (by decide) (by decide)])
    rw [e11,ldv_inp (by unfold Gd aL; lia) (by unfold Zw aL; lia) (by unfold Zw aL; lia),VuM,if_neg h,VM,
      show 2 * u + (aL + 132)=aL + 132 + 2 * u by lia]
  · rw [hu9,xor_ne (by lia) (by lia)] at h
    refine sq (F_movE y9 46 30) fun y10 ⟨i10,e10,f10⟩ ↦ k y10 f10 ?_ (by rw [i10])
    rw [e10,x30,VuM,if_pos h]
noncomputable def VcM (inp:ℕ→Word) (v15:E2):E2[X] :=
  ∑ u∈range 16,C (VuM inp v15 u * scM u) * NovM u
def sVc:Q := .seq (sZero tV) (forQ 162 16 sVu)
theorem sVc_spec (x:QS) (hZ:Arr x tZ (fun _ ↦ 0)) :
    At (fun y ↦ Arr y tV (VcM inp (x.e 30)).coeff∧Arr y tZ (fun _ ↦ 0) ∧
      (∀ c,64≤c → ¬ (tP≤c∧c < tP + 32) → ¬ (tV≤c∧c < tV + 32)→y.e c=x.e c)) (evalQ inp sVc x):=by
  unfold sVc
  have hV':AZ tV:=by unfold AZ tV; lia
  refine sq (sZero_spec x hV') fun y1 ⟨a1,f1,_⟩ ↦ ?_
  have H:=forQ_spec (inp:=inp) (r:=162) (n:=16) (b:=sVu)
    (by simp [wrI,sVu,sOneA,sZero,sNb,sBit,sPW,sSt,sProd,sAcV,forQ,adr,inc]) (by decide) (by decide)
    (by decide)
    (fun j y ↦ Arr y tV (∑ u∈range j,C (VuM inp (x.e 30) u * scM u) * NovM u).coeff∧Arr y tZ (fun _ ↦ 0) ∧
      (∀ c,64≤c → ¬ (tP≤c∧c < tP + 32) → ¬ (tV≤c∧c < tV + 32)→y.e c=x.e c)∧y.e 30=x.e 30)
    (fun j y w1 w2 h ↦ h) y1 ⟨fun m hm ↦ by rw [a1 m hm,sum_range_zero,coeff_zero],
      fun m hm ↦ by rw [f1 _ (by unfold tZ; lia) (by unfold tZ tV; lia),hZ m hm],
      fun c c0 c1 c2 ↦ f1 c (by lia) c2,f1 30 (by decide) (by unfold tV; lia)⟩ ?_
  · exact ⟨H.1.1,H.1.2.1,H.1.2.2.1⟩
  rintro j hj y hy ⟨h1,h2,h3,h4⟩
  refine sq1 (sVu_spec y hj hy h1 h2) fun z ⟨a,b,c,d,_⟩ ↦ ⟨fun m hm ↦ ?_,b,fun c' c0 c1 c2 ↦ ?_,?_⟩
  · rw [a m hm,h4,sum_range_succ]
  · rw [c c' c0 c1 c2,h3 c' c0 c1 c2]
  · rw [d,h4]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
variable {inp:ℕ→Word}
                    def tR:ℕ:=8400102800
                                    def tT:ℕ:=8400105000
theorem mod_deg (z:E2) (p:E2[X]):(p %ₘ Nz z).natDegree < 16:=by
  have:=natDegree_modByMonic_lt p (Nz_monic z) (fun h ↦ by
    have:=natDegree_Nz z; rw [h,natDegree_one] at this; lia)
  rwa [natDegree_Nz] at this
theorem C_mod (z w:E2):(C w) %ₘ Nz z=C w:=by
  rw [(modByMonic_eq_self_iff (Nz_monic z)).2]
  rw [degree_eq_natDegree (Nz_monic z).ne_zero,natDegree_Nz]
  exact (degree_C_le).trans_lt (by exact_mod_cast (show (0:ℕ) < 16 by lia))
theorem prod_stepP (f:ℕ→E2[X]) (k j:ℕ) : ∏ k'∈(range (j + 1)).erase k,f k' =
    if j=k then ∏ k'∈(range j).erase k,f k' else f j * ∏ k'∈(range j).erase k,f k':=by
  rw [Finset.range_add_one]
  split
  · subst_vars; rw [erase_insert_eq_erase]
  · rename_i h
    rw [erase_insert_of_ne h,prod_insert (by simp)]
noncomputable def Rj (inp:ℕ→Word) (z:E2) (k j:ℕ):E2[X] :=
  (C (WK inp k) * ∏ k'∈(range j).erase k,(X - C (XK inp k'))) %ₘ Nz z
def sRk:Q:=forQ 161 696 (.seq (.opI .xor 165 160 161)
  (.ite 165 (.seq (adr 166 aX 1 161) (.seq (.ldK 48 166) (sSt tR tN))) (.setI 173 0)))
theorem sRk_spec (x:QS) {k:ℕ} {z:E2} (hk:k < 696) (hx:x.i 160=toWord k) (hN:Arr x tN (Nz z).coeff)
    (hR:Arr x tR (Rj inp z k 0).coeff) :
    At (fun y ↦ Arr y tR (Rj inp z k 696).coeff ∧
      (∀ c,¬ RgS c → ¬ (tR≤c∧c < tR + 32)→y.e c=x.e c)∧y.i 160=x.i 160) (evalQ inp sRk x):=by
  unfold sRk
  have hR':AZ tR:=by unfold AZ tR; lia
  have hN':AZ tN:=by unfold AZ tN; lia
  have H:=forQ_spec (inp:=inp) (r:=161) (n:=696) (b := .seq (.opI .xor 165 160 161)
    (.ite 165 (.seq (adr 166 aX 1 161) (.seq (.ldK 48 166) (sSt tR tN))) (.setI 173 0)))
    (by simp [wrI,adr,sSt,forQ,inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ Arr y tR (Rj inp z k j).coeff ∧
      (∀ c,¬ RgS c → ¬ (tR≤c∧c < tR + 32)→y.e c=x.e c)∧y.i 160=x.i 160)
    (fun j y w1 w2 ⟨h1,h2,h3⟩ ↦ ⟨h1,h2,by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide),Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨hR,fun _ _ _ ↦ rfl,rfl⟩ ?_
  · exact H.1
  rintro j hj y hy ⟨h1,h2,h3⟩
  refine sq (F_opI y .xor 165 160 161 (by decide) (by decide)) fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  have fl:y1.i 165=XOp.xor.eval (toWord k) (toWord j):=by rw [i1,h3,hx,hy]
  refine F_ite (fun h ↦ ?_) fun h ↦ ?_
  · rw [fl,ne_eq,xor_ne (by lia) (by lia)] at h
    have a2:1 * j + aX < 2 ^ 64:=by unfold aX; lia
    refine sq (F_adr y1 (j:=j) (d:=166) (base:=aX) (m:=1) (by rw [f1 161 (by decide)]; exact hy)
      (by decide) (by decide) (by decide) (by decide)) fun y2 ⟨e2,i2,f2⟩ ↦ ?_
    refine sq (F_ldK y2 48 166 i2 a2) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
    have R3:Arr y3 tR (Rj inp z k j).coeff:=fun m hm ↦ by
      rw [f3 _ (by unfold tR; lia),e2,e1,h1 m hm]
    have N3:Arr y3 tN (Nz z).coeff:=fun m hm ↦ by
      rw [f3 _ (by unfold tN; lia),e2,e1,h2 _ (by unfold RgS tN; lia) (by unfold tN tR; lia),hN m hm]
    refine sq1 (sSt_spec y3 hR' hN' (by unfold tR tN; lia) R3 N3) fun y4 ⟨a4,f4,g4⟩ ↦
      ⟨fun m hm ↦ ?_,fun c c1 c2 ↦ ?_,?_⟩
    · have hd:(Rj inp z k j).natDegree < 16:=mod_deg z _
      rw [a4 m hm,e3,ldk_inp (by unfold Gd aX; lia) (by unfold Zw aX; lia),← step_mod z _ hd,
        Rj,Rj,mul_modByMonic_right,prod_stepP,if_neg (Ne.symm h),show 1 * j + aX=aX + j by lia]
      rw [mul_left_comm]; rfl
    · unfold RgS at c1
      rw [f4 c (by lia) (by lia) (by lia) (by lia) c2,f3 c (by lia),e2,e1,h2 c (by unfold RgS; lia) c2]
    · rw [g4 160 (by decide) (by decide) (by decide) (by decide) (by decide),i3,
        f2 160 (by decide) (by decide) (by decide),f1 160 (by decide),h3]
  · rw [fl,xor_ne (by lia) (by lia)] at h
    refine sq1 (F_setI y1 173 0) fun y2 ⟨e2,i2,f2⟩ ↦ ⟨fun m hm ↦ ?_,fun c c1 c2 ↦ ?_,?_⟩
    · rw [e2,e1,h1 m hm,Rj,Rj,prod_stepP,if_pos h.symm]
    · rw [e2,e1,h2 c c1 c2]
    · rw [f2 160 (by decide),f1 160 (by decide),h3]
def sTk:Q:=forQ 162 16 (.seq (adr 170 tR 2 162) (.seq (.ldE 40 170) (.seq (.mulE 40 40 44)
  (.seq (adr2 171 tT 32 160 2 162) (.stE 171 40)))))
theorem sTk_spec (x:QS) {k:ℕ} {R:ℕ→E2} (hk:k < 696) (hx:x.i 160=toWord k) (hR:Arr x tR R) :
    At (fun y ↦ (∀ m < 16,y.e (tT + 32 * k + 2 * m)=x.e 44 * R m) ∧
      (∀ c,c≠40 → ¬ (tT + 32 * k≤c∧c < tT + 32 * k + 32)→y.e c=x.e c)∧y.i 160=x.i 160)
      (evalQ inp sTk x):=by
  unfold sTk
  have H:=forQ_spec (inp:=inp) (r:=162) (n:=16) (b := .seq (adr 170 tR 2 162) (.seq (.ldE 40 170)
    (.seq (.mulE 40 40 44) (.seq (adr2 171 tT 32 160 2 162) (.stE 171 40)))))
    (by simp [wrI,adr,adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < j,y.e (tT + 32 * k + 2 * m)=x.e 44 * R m) ∧
      (∀ c,c≠40 → ¬ (tT + 32 * k≤c∧c < tT + 32 * k + 32)→y.e c=x.e c)∧y.i 160=x.i 160)
    (fun j y w1 w2 ⟨h1,h2,h3⟩ ↦ ⟨h1,h2,by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide),Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨fun m h ↦ absurd h (by lia),fun _ _ _ ↦ rfl,rfl⟩ ?_
  · exact ⟨H.1.1,H.1.2⟩
  rintro j hj y hy ⟨h1,h2,h3⟩
  refine sq (F_adr y hy (d:=170) (base:=tR) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tR; lia)) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  refine sq (F_mulE y2 40 40 44) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
  have k3:y3.i 160=toWord k:=by rw [i3,i2,f1 160 (by decide) (by decide) (by decide),h3,hx]
  have j3:y3.i 162=toWord j:=by rw [i3,i2,f1 162 (by decide) (by decide) (by decide),hy]
  refine sq (F_adr2 y3 k3 j3 (d:=171) (base:=tT) (m1:=32) (m2:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y4 ⟨e4,i4,f4⟩ ↦ ?_
  refine sq1 (F_stE y4 171 40 i4 (by unfold tT; lia) (by unfold Zw tT; lia) (by unfold tT; lia))
    fun y5 ⟨i5,e5,f5⟩ ↦ ⟨fun m hm ↦ ?_,fun c c1 c2 ↦ ?_,?_⟩
  · by_cases e:m=j
    · subst e
      rw [show tT + 32 * k + 2 * m=32 * k + tT + 2 * m by lia,e5,e4,e3,e2,f2 44 (by decide),e1,
        ldv_zone (by unfold Zw tR; lia) (by unfold tR; lia),e1,show 2 * m + tR=tR + 2 * m by lia,
        h2 _ (by unfold tR; lia) (by unfold tR tT; lia),hR m hj,h2 44 (by decide) (by unfold tT; lia),
        mul_comm]
    · rw [f5 _ (by lia),e4,f3 _ (by unfold tT; lia),f2 _ (by unfold tT; lia),e1,h1 m (by lia)]
  · rw [f5 c (by lia),e4,f3 c c1,f2 c c1,e1,h2 c c1 c2]
  · rw [i5,f4 160 (by decide) (by decide) (by decide),i3,i2,f1 160 (by decide) (by decide) (by decide),h3]
def sMk:Q := .seq (sZero tR) (.seq (adr 166 aW 1 160) (.seq (.ldK 58 166) (.seq (.setI 170 (toWord tR))
  (.seq (.stE 170 58) (.seq sRk (.seq (adr 166 tY 2 160) (.seq (.ldE 44 166) sTk)))))))
theorem sMk_spec (x:QS) {k:ℕ} {z:E2} {Y:ℕ→E2} (hk:k < 696) (hx:x.i 160=toWord k)
    (hN:Arr x tN (Nz z).coeff) (hY:x.e (tY + 2 * k)=Y k) :
    At (fun y ↦ (∀ m < 16,y.e (tT + 32 * k + 2 * m)=Y k * (Rj inp z k 696).coeff m) ∧
      (∀ c,64≤c → ¬ (tR≤c∧c < tR + 32) → ¬ (tT + 32 * k≤c∧c < tT + 32 * k + 32)→y.e c=x.e c) ∧
      y.i 160=x.i 160) (evalQ inp sMk x):=by
  unfold sMk
  have hR':AZ tR:=by unfold AZ tR; lia
  refine sq (sZero_spec x hR') fun y1 ⟨a1,f1,g1⟩ ↦ ?_
  have k1:y1.i 160=toWord k:=by rw [g1 160 (by decide) (by decide) (by decide) (by decide),hx]
  have a2:1 * k + aW < 2 ^ 64:=by unfold aW; lia
  refine sq (F_adr y1 k1 (d:=166) (base:=aW) (m:=1) (by decide) (by decide) (by decide) (by decide))
    fun y2 ⟨e2,i2,f2⟩ ↦ ?_
  refine sq (F_ldK y2 58 166 i2 a2) fun y3 ⟨i3,e3,f3⟩ ↦ ?_
  refine sq (F_setI y3 170 (toWord tR)) fun y4 ⟨e4,i4,f4⟩ ↦ ?_
  refine sq (F_stE y4 170 58 (a:=tR) i4 (by unfold tR; lia) (by unfold Zw tR; lia) (by unfold tR; lia))
    fun y5 ⟨i5,e5,f5⟩ ↦ ?_
  have k5:y5.i 160=toWord k:=by
    rw [i5,f4 160 (by decide),i3,f2 160 (by decide) (by decide) (by decide),k1]
  have N5:Arr y5 tN (Nz z).coeff:=fun m hm ↦ by
    rw [f5 _ (by unfold tN tR; lia),e4,f3 _ (by unfold tN; lia),e2,f1 _ (by unfold tN; lia)
      (by unfold tN tR; lia),hN m hm]
  have R5:Arr y5 tR (Rj inp z k 0).coeff:=fun m hm ↦ by
    rw [Rj,Finset.range_zero,erase_empty,prod_empty,mul_one,C_mod,coeff_C]
    by_cases e:m=0
    · subst e; rw [if_pos rfl,mul_zero,add_zero,e5,e4,e3,ldk_inp (by unfold Gd aW; lia)
        (by unfold Zw aW; lia),WK,show 1 * k + aW=aW + k by lia]
    · rw [if_neg e,f5 _ (by lia),e4,f3 _ (by unfold tR; lia),e2,a1 m hm]
  refine sq (sRk_spec y5 hk k5 N5 R5) fun y6 ⟨a6,f6,g6⟩ ↦ ?_
  have k6:y6.i 160=toWord k:=by rw [g6,k5]
  have a7:2 * k + tY < 2 ^ 64:=by unfold tY; lia
  refine sq (F_adr y6 k6 (d:=166) (base:=tY) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y7 ⟨e7,i7,f7⟩ ↦ ?_
  refine sq (F_ldE y7 44 166 i7 a7) fun y8 ⟨i8,e8,f8⟩ ↦ ?_
  have k8:y8.i 160=toWord k:=by rw [i8,f7 160 (by decide) (by decide) (by decide),k6]
  have R8:Arr y8 tR (Rj inp z k 696).coeff:=fun m hm ↦ by
    rw [f8 _ (by unfold tR; lia),e7,a6 m hm]
  have fr6 : ∀ c,64≤c → ¬ (tR≤c∧c < tR + 32)→y6.e c=x.e c:=fun c c0 c1 ↦ by
    rw [f6 c (by unfold RgS; lia) c1,f5 c (by unfold tR at *; lia),e4,f3 c (by lia),e2,f1 c (by lia) c1]
  refine sq1 (sTk_spec y8 hk k8 R8) fun y9 ⟨a9,f9,g9⟩ ↦ ⟨fun m hm ↦ ?_,fun c c0 c1 c2 ↦ ?_,?_⟩
  · rw [a9 m hm,e8,ldv_zone (by unfold Zw tY; lia) (by unfold tY; lia),e7,
      fr6 _ (by unfold tY; lia) (by unfold tY tR; lia),show 2 * k + tY=tY + 2 * k by lia,hY]
  · rw [f9 c (by lia) c2,f8 c (by lia),e7,fr6 c c0 c1]
  · rw [g9,k8,hx]
def sMain:Q:=forQ 160 696 sMk
theorem sMain_spec (x:QS) {z:E2} {Y:ℕ→E2} (hN:Arr x tN (Nz z).coeff)
    (hY : ∀ k < 696,x.e (tY + 2 * k)=Y k) :
    At (fun y ↦ (∀ k < 696,∀ m < 16,y.e (tT + 32 * k + 2 * m)=Y k * (Rj inp z k 696).coeff m) ∧
      (∀ c,64≤c → ¬ (tR≤c∧c < tR + 32) → ¬ (tT≤c∧c < tT + 22272)→y.e c=x.e c))
      (evalQ inp sMain x):=by
  unfold sMain
  have H:=forQ_spec (inp:=inp) (r:=160) (n:=696) (b:=sMk)
    (by simp [wrI,sMk,sZero,sRk,sSt,sTk,forQ,adr,adr2,inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < j,∀ m < 16,y.e (tT + 32 * k + 2 * m)=Y k * (Rj inp z k 696).coeff m) ∧
      (∀ c,64≤c → ¬ (tR≤c∧c < tR + 32) → ¬ (tT≤c∧c < tT + 32 * j)→y.e c=x.e c))
    (fun j y w1 w2 h ↦ h) x ⟨fun k h ↦ absurd h (by lia),fun _ _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1,fun c c0 c1 c2 ↦ H.1.2 c c0 c1 (by omega)⟩
  rintro j hj y hy ⟨h1,h2⟩
  have hN':Arr y tN (Nz z).coeff:=fun m hm ↦ by
    rw [h2 _ (by unfold tN; lia) (by unfold tN tR; lia) (by unfold tN tT; lia),hN m hm]
  have hY':y.e (tY + 2 * j)=Y j:=by
    rw [h2 _ (by unfold tY; lia) (by unfold tY tR; lia) (by unfold tY tT; lia),hY j hj]
  refine sq1 (sMk_spec y hj hy hN' hY') fun y1 ⟨a1,f1,_⟩ ↦ ⟨fun k hk m hm ↦ ?_,fun c c0 c1 c2 ↦ ?_⟩
  · by_cases e:k=j
    · subst e; exact a1 m hm
    · rw [f1 _ (by unfold tT; lia) (by unfold tT tR; lia) (by lia),h1 k (by lia) m hm]
  · rw [f1 c c0 c1 (by lia),h2 c c0 c1 (by lia)]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
variable {inp:ℕ→Word}
                        def tU:ℕ:=8400102900
                            def tAc:ℕ:=8400104600
def tTc (k m:ℕ):ℕ:=tT + 32 * k + 2 * m
theorem tTc_lt {k m:ℕ} (hk:k < 696) (hm:m < 16):tT≤tTc k m∧tTc k m < tT + 22272∧tTc k m % 2=0:=by
  unfold tTc tT; omega
theorem tTc_inj {k m k' m':ℕ} (hm:m < 16) (hm':m' < 16) (h:tTc k m=tTc k' m'):k=k'∧m=m':=by
  unfold tTc at h; omega
def sAk:Q:=forQ 162 16 (.seq (adr2 171 tT 32 160 2 162) (.seq (.ldE 40 171) (.seq (adr 170 tAc 2 162)
  (.seq (.ldE 42 170) (.seq (.addE 42 42 40) (.seq (.stE 170 42) (.seq (.mulE 40 40 44) (.stE 171 40))))))))
theorem sAk_spec (x:QS) {k:ℕ} {a T:ℕ→E2} (hk:k < 696) (hx:x.i 160=toWord k) (hA:Arr x tAc a)
    (hT : ∀ m < 16,x.e (tTc k m)=T m) :
    At (fun y ↦ Arr y tAc (fun m ↦ a m + T m)∧(∀ m < 16,y.e (tTc k m)=T m * x.e 44) ∧
      (∀ c,c≠40→c≠42 → ¬ (tAc≤c∧c < tAc + 32) → ¬ (∃ m < 16,c=tTc k m)→y.e c=x.e c) ∧
      y.i 160=x.i 160∧y.i 163=x.i 163) (evalQ inp sAk x):=by
  unfold sAk
  have H:=forQ_spec (inp:=inp) (r:=162) (n:=16) (b := .seq (adr2 171 tT 32 160 2 162) (.seq (.ldE 40 171)
    (.seq (adr 170 tAc 2 162) (.seq (.ldE 42 170) (.seq (.addE 42 42 40) (.seq (.stE 170 42) (.seq (.mulE 40 40 44)
    (.stE 171 40))))))))
    (by simp [wrI,adr,adr2]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ m < 16,y.e (tAc + 2 * m)=if m < j then a m + T m else a m) ∧
      (∀ m < 16,y.e (tTc k m)=if m < j then T m * x.e 44 else T m) ∧
      (∀ c,c≠40→c≠42 → ¬ (tAc≤c∧c < tAc + 32) → ¬ (∃ m < 16,c=tTc k m)→y.e c=x.e c) ∧
      y.i 160=x.i 160∧y.i 163=x.i 163)
    (fun j y w1 w2 ⟨h1,h2,h3,h4,h5⟩ ↦ ⟨h1,h2,h3,by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide),Function.update_of_ne (by decide)]; exact h4,by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide),Function.update_of_ne (by decide)]; exact h5⟩)
    x ⟨fun m hm ↦ by rw [if_neg (by lia),hA m hm],fun m hm ↦ by rw [if_neg (by lia),hT m hm],
      fun _ _ _ _ _ ↦ rfl,rfl,rfl⟩ ?_
  · exact ⟨fun m hm ↦ by rw [H.1.1 m hm,if_pos hm],fun m hm ↦ by rw [H.1.2.1 m hm,if_pos hm],H.1.2.2⟩
  rintro j hj y hy ⟨h1,h2,h3,h4,h5⟩
  have k0:y.i 160=toWord k:=by rw [h4,hx]
  obtain ⟨t1,t2,t3⟩:=tTc_lt hk hj
  refine sq (F_adr2 y k0 hy (d:=171) (base:=tT) (m1:=32) (m2:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 171 i1 (by unfold tT; lia)) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  have j2:y2.i 162=toWord j:=by rw [i2,f1 162 (by decide) (by decide) (by decide),hy]
  refine sq (F_adr y2 j2 (d:=170) (base:=tAc) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3,i3,f3⟩ ↦ ?_
  refine sq (F_ldE y3 42 170 i3 (by unfold tAc; lia)) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
  refine sq (F_addE y4 42 42 40) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
  have i5':y5.i 170=toWord (2 * j + tAc):=by rw [i5,i4]; exact i3
  refine sq (F_stE y5 170 42 i5' (by unfold tAc; lia) (by unfold Zw tAc; lia)
    (by unfold tAc; lia)) fun y6 ⟨i6,e6,f6⟩ ↦ ?_
  refine sq (F_mulE y6 40 40 44) fun y7 ⟨i7,e7,f7⟩ ↦ ?_
  have i7':y7.i 171=toWord (32 * k + tT + 2 * j):=by
    rw [i7,i6,i5,i4,f3 171 (by decide) (by decide) (by decide),i2,i1]
  have z7:Zw (32 * k + tT + 2 * j):=by unfold Zw tT; lia
  refine sq1 (F_stE y7 171 40 i7' (by unfold tT; lia) z7 (by unfold tT; lia)) fun y8 ⟨i8,e8,f8⟩ ↦ ?_
  have ce:32 * k + tT + 2 * j=tTc k j:=by unfold tTc; lia
  have v40:y2.e 40=T j:=by
    rw [e2,ldv_zone z7 (by unfold tT; lia),e1,ce,h2 j hj,if_neg (by lia)]
  have v42:y4.e 42=a j:=by
    rw [e4,ldv_zone (by unfold Zw tAc; lia) (by unfold tAc; lia),e3,f2 _ (by unfold tAc; lia),e1,
      show 2 * j + tAc=tAc + 2 * j by lia,h1 j hj,if_neg (by lia)]
  have s5:y5.e 42=a j + T j:=by rw [e5,v42,f4 40 (by decide),e3,v40]
  have x44:y.e 44=x.e 44:=h3 44 (by decide) (by decide) (by unfold tAc; lia)
    (fun ⟨m',_,h⟩ ↦ by unfold tTc tT at h; lia)
  have s7:y7.e 40=T j * x.e 44:=by
    rw [e7,f6 40 (by unfold tAc; lia),f6 44 (by unfold tAc; lia),f5 40 (by decide),f5 44 (by decide),
      f4 40 (by decide),f4 44 (by decide),e3,v40,f2 44 (by decide),e1,x44]
  have fr8 : ∀ c,c≠40→c≠42→c≠2 * j + tAc→c≠tTc k j→y8.e c=y.e c:=fun c c1 c2 c3 c4 ↦ by
    rw [f8 c (by rw [ce]; exact c4),f7 c c1,f6 c c3,f5 c c2,f4 c c2,e3,f2 c c1,e1]
  refine ⟨fun m hm ↦ ?_,fun m hm ↦ ?_,fun c c1 c2 c3 c4 ↦ ?_,?_,?_⟩
  · have:=tTc_lt hk hj
    by_cases e:m=j
    · subst e
      rw [f8 _ (by rw [ce]; unfold tTc tAc tT; lia),f7 _ (by unfold tAc; lia),
        show tAc + 2 * m=2 * m + tAc by lia,e6,s5,if_pos (by lia)]
    · rw [fr8 _ (by unfold tAc; lia) (by unfold tAc; lia) (by lia) (by unfold tTc tAc tT; lia),h1 m hm]
      by_cases e':m < j
      · rw [if_pos e',if_pos (by lia)]
      · rw [if_neg e',if_neg (by lia)]
  · have:=tTc_lt hk hm
    by_cases e:m=j
    · subst e
      rw [← ce,e8,s7,if_pos (by lia)]
    · rw [fr8 _ (by unfold tT at this; lia) (by unfold tT at this; lia) (by unfold tTc tAc tT; lia) (fun h ↦ e (tTc_inj hm hj h).2),h2 m hm]
      by_cases e':m < j
      · rw [if_pos e',if_pos (by lia)]
      · rw [if_neg e',if_neg (by lia)]
  · rw [fr8 c c1 c2 (fun h ↦ c3 (by unfold tAc at *; lia)) (fun h ↦ c4 ⟨j,hj,h⟩),h3 c c1 c2 c3 c4]
  · rw [i8,i7,i6,i5,i4,f3 160 (by decide) (by decide) (by decide),i2,f1 160 (by decide) (by decide)
      (by decide),h4]
  · rw [i8,i7,i6,i5,i4,f3 163 (by decide) (by decide) (by decide),i2,f1 163 (by decide) (by decide)
      (by decide),h5]
def sAll:Q:=forQ 160 696 (.seq (adr 166 aX 1 160) (.seq (.ldK 44 166) sAk))
def InT (c:ℕ):Prop:=tT≤c∧c < tT + 22272
theorem sAll_spec (x:QS) {a:ℕ→E2} {T:ℕ→ℕ→E2} (hA:Arr x tAc a)
    (hT : ∀ k < 696,∀ m < 16,x.e (tTc k m)=T k m) :
    At (fun y ↦ Arr y tAc (fun m ↦ a m + ∑ k∈range 696,T k m) ∧
      (∀ k < 696,∀ m < 16,y.e (tTc k m)=T k m * XK inp k) ∧
      (∀ c,64≤c → ¬ (tAc≤c∧c < tAc + 32) → ¬ InT c→y.e c=x.e c)∧y.i 163=x.i 163)
      (evalQ inp sAll x):=by
  unfold sAll
  have H:=forQ_spec (inp:=inp) (r:=160) (n:=696) (b := .seq (adr 166 aX 1 160) (.seq (.ldK 44 166) sAk))
    (by simp [wrI,adr,adr2,sAk,forQ,inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ Arr y tAc (fun m ↦ a m + ∑ k∈range j,T k m) ∧
      (∀ k < 696,∀ m < 16,y.e (tTc k m)=if k < j then T k m * XK inp k else T k m) ∧
      (∀ c,64≤c → ¬ (tAc≤c∧c < tAc + 32) → ¬ InT c→y.e c=x.e c)∧y.i 163=x.i 163)
    (fun j y w1 w2 ⟨h1,h2,h3,h4⟩ ↦ ⟨h1,h2,h3,by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide),Function.update_of_ne (by decide)]; exact h4⟩)
    x ⟨fun m hm ↦ by simp only [sum_range_zero,add_zero]; exact hA m hm,fun k hk m hm ↦ by rw [if_neg (by lia),hT k hk m hm],
      fun _ _ _ _ ↦ rfl,rfl⟩ ?_
  · exact ⟨H.1.1,fun k hk m hm ↦ by rw [H.1.2.1 k hk m hm,if_pos hk],H.1.2.2⟩
  rintro j hj y hy ⟨h1,h2,h3,h4⟩
  have a2:1 * j + aX < 2 ^ 64:=by unfold aX; lia
  refine sq (F_adr y hy (d:=166) (base:=aX) (m:=1) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ldK y1 44 166 i1 a2) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  have A2:Arr y2 tAc (fun m ↦ a m + ∑ k∈range j,T k m):=fun m hm ↦ by
    rw [f2 _ (by unfold tAc; lia),e1,h1 m hm]
  have T2 : ∀ m < 16,y2.e (tTc j m)=T j m:=fun m hm ↦ by
    have:=tTc_lt hj hm
    rw [f2 _ (by unfold tT at this; lia),e1,h2 j hj m hm,if_neg (by lia)]
  refine sq1 (sAk_spec y2 hj (by rw [i2,f1 160 (by decide) (by decide) (by decide)]; exact hy) A2 T2)
    fun y3 ⟨a3,t3,f3,g3,k3⟩ ↦ ⟨fun m hm ↦ ?_,fun k hk m hm ↦ ?_,fun c c0 c1 c2 ↦ ?_,?_⟩
  · rw [a3 m hm]; dsimp only; rw [sum_range_succ,add_assoc]
  · have:=tTc_lt hk hm
    by_cases e:k=j
    · subst e
      rw [t3 m hm,e2,ldk_inp (by unfold Gd aX; lia) (by unfold Zw aX; omega),if_pos (by lia),XK,
        show 1 * k + aX=aX + k by lia]
    · rw [f3 _ (by unfold tT at this; lia) (by unfold tT at this; lia) (by unfold tT at this; unfold tAc; lia)
        (fun ⟨m',hm',h⟩ ↦ e (tTc_inj hm hm' h).1),f2 _ (by unfold tT at this; lia),e1,h2 k hk m hm]
      by_cases e':k < j
      · rw [if_pos e',if_pos (by lia)]
      · rw [if_neg e',if_neg (by lia)]
  · rw [f3 c (by lia) (by lia) c1 (fun ⟨m',hm',h⟩ ↦ c2 (by have:=tTc_lt hj hm'; rw [h]; exact ⟨this.1,
      this.2.1⟩)),f2 c (by lia),e1,h3 c c0 c1 c2]
  · rw [k3,i2,f1 163 (by decide) (by decide) (by decide),h4]
                                                 def aR:ℕ:=8400072608
def stc (m j:ℕ):ℕ:=aR + 882 * m + 2 * j
def sOut:Q:=forQ 162 16 (.seq (adr 170 tAc 2 162) (.seq (.ldE 40 170) (.seq (adr 171 tU 2 162)
  (.seq (.ldE 42 171) (.seq (.addE 40 40 42) (.seq (adr2 168 aR 882 162 2 163) (.stE 168 40)))))))
theorem sOut_spec (x:QS) {j:ℕ} {A U:ℕ→E2} (hj:j < 441) (hx:x.i 163=toWord j) (hA:Arr x tAc A)
    (hU:Arr x tU U) :
    At (fun y ↦ (∀ m < 16,y.e (stc m j)=A m + U m) ∧
      (∀ c,c≠40→c≠42 → ¬ (∃ m < 16,c=stc m j)→y.e c=x.e c)∧y.i 163=x.i 163)
      (evalQ inp sOut x):=by
  unfold sOut
  have H:=forQ_spec (inp:=inp) (r:=162) (n:=16) (b := .seq (adr 170 tAc 2 162) (.seq (.ldE 40 170)
    (.seq (adr 171 tU 2 162) (.seq (.ldE 42 171) (.seq (.addE 40 40 42) (.seq (adr2 168 aR 882 162 2 163)
    (.stE 168 40)))))))
    (by simp [wrI,adr,adr2]) (by decide) (by decide) (by decide)
    (fun i y ↦ (∀ m < i,y.e (stc m j)=A m + U m) ∧
      (∀ c,c≠40→c≠42 → ¬ (∃ m < 16,c=stc m j)→y.e c=x.e c)∧y.i 163=x.i 163)
    (fun i y w1 w2 ⟨h1,h2,h3⟩ ↦ ⟨h1,h2,by
      simp only [setIs_i]; rw [Function.update_of_ne (by decide),Function.update_of_ne (by decide)]; exact h3⟩)
    x ⟨fun m h ↦ absurd h (by lia),fun _ _ _ _ ↦ rfl,rfl⟩ ?_
  · exact ⟨H.1.1,H.1.2⟩
  rintro i hi y hy ⟨h1,h2,h3⟩
  refine sq (F_adr y hy (d:=170) (base:=tAc) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tAc; lia)) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  have i2':y2.i 162=toWord i:=by rw [i2,f1 162 (by decide) (by decide) (by decide),hy]
  refine sq (F_adr y2 i2' (d:=171) (base:=tU) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3,i3,f3⟩ ↦ ?_
  refine sq (F_ldE y3 42 171 i3 (by unfold tU; lia)) fun y4 ⟨i4,e4,f4⟩ ↦ ?_
  refine sq (F_addE y4 40 40 42) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
  have i5a:y5.i 162=toWord i:=by rw [i5,i4,f3 162 (by decide) (by decide) (by decide),i2']
  have i5b:y5.i 163=toWord j:=by
    rw [i5,i4,f3 163 (by decide) (by decide) (by decide),i2,f1 163 (by decide) (by decide) (by decide),h3,hx]
  refine sq (F_adr2 y5 i5a i5b (d:=168) (base:=aR) (m1:=882) (m2:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun y6 ⟨e6,i6,f6⟩ ↦ ?_
  have ce:882 * i + aR + 2 * j=stc i j:=by unfold stc; lia
  refine sq1 (F_stE y6 168 40 i6 (by unfold aR; lia) (by unfold Zw aR; lia) (by unfold aR; lia))
    fun y7 ⟨i7,e7,f7⟩ ↦ ⟨fun m hm ↦ ?_,fun c c1 c2 c3 ↦ ?_,?_⟩
  · by_cases e:m=i
    · subst e
      have vA:y2.e 40=A m:=by
        rw [e2,ldv_zone (by unfold Zw tAc; lia) (by unfold tAc; lia),e1,
          h2 _ (by unfold tAc; lia) (by unfold tAc; lia) (fun ⟨m',_,h⟩ ↦ by unfold stc aR tAc at h; lia),
          show 2 * m + tAc=tAc + 2 * m by lia,hA m (by lia)]
      have vU:y4.e 42=U m:=by
        rw [e4,ldv_zone (by unfold Zw tU; lia) (by unfold tU; lia),e3,f2 _ (by unfold tU; lia),e1,
          h2 _ (by unfold tU; lia) (by unfold tU; lia) (fun ⟨m',_,h⟩ ↦ by unfold stc aR tU at h; lia),
          show 2 * m + tU=tU + 2 * m by lia,hU m (by lia)]
      rw [← ce,e7,e6,e5,vU,f4 40 (by decide),e3,vA]
    · rw [f7 _ (by unfold stc aR; lia),e6,f5 _ (by unfold stc aR; lia),f4 _ (by unfold stc aR; lia),e3,
        f2 _ (by unfold stc aR; lia),e1,h1 m (by lia)]
  · rw [f7 c (fun h ↦ c3 ⟨i,hi,h.trans ce⟩),e6,f5 c c1,f4 c c2,e3,f2 c c1,e1,h2 c c1 c2 c3]
  · rw [i7,f6 163 (by decide) (by decide) (by decide),i5b,hx]
def sCp:Q:=forQ 164 16 (.seq (adr 170 tV 2 164) (.seq (.ldE 40 170) (.seq (adr 171 tU 2 164) (.stE 171 40))))
theorem sCp_spec (x:QS) {V:ℕ→E2} (hV:Arr x tV V) :
    At (fun y ↦ Arr y tU V∧(∀ c,c≠40 → ¬ (tU≤c∧c < tU + 32)→y.e c=x.e c)) (evalQ inp sCp x):=by
  unfold sCp
  have H:=forQ_spec (inp:=inp) (r:=164) (n:=16) (b := .seq (adr 170 tV 2 164) (.seq (.ldE 40 170)
    (.seq (adr 171 tU 2 164) (.stE 171 40))))
    (by simp [wrI,adr]) (by decide) (by decide) (by decide)
    (fun i y ↦ (∀ m < i,y.e (tU + 2 * m)=V m)∧(∀ c,c≠40 → ¬ (tU≤c∧c < tU + 32)→y.e c=x.e c))
    (fun i y w1 w2 h ↦ h) x ⟨fun m h ↦ absurd h (by lia),fun _ _ _ ↦ rfl⟩ ?_
  · exact ⟨H.1.1,H.1.2⟩
  rintro i hi y hy ⟨h1,h2⟩
  refine sq (F_adr y hy (d:=170) (base:=tV) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y1 ⟨e1,i1,f1⟩ ↦ ?_
  refine sq (F_ldE y1 40 170 i1 (by unfold tV; lia)) fun y2 ⟨i2,e2,f2⟩ ↦ ?_
  have i2':y2.i 164=toWord i:=by rw [i2,f1 164 (by decide) (by decide) (by decide),hy]
  refine sq (F_adr y2 i2' (d:=171) (base:=tU) (m:=2) (by decide) (by decide) (by decide) (by decide))
    fun y3 ⟨e3,i3,f3⟩ ↦ ?_
  refine sq1 (F_stE y3 171 40 i3 (by unfold tU; lia) (by unfold Zw tU; lia) (by unfold tU; lia))
    fun y4 ⟨i4,e4,f4⟩ ↦ ⟨fun m hm ↦ ?_,fun c c1 c2 ↦ ?_⟩
  · by_cases e:m=i
    · subst e
      rw [show tU + 2 * m=2 * m + tU by lia,e4,e3,e2,ldv_zone (by unfold Zw tV; lia) (by unfold tV; lia),
        e1,h2 _ (by unfold tV; lia) (by unfold tV tU; lia),show 2 * m + tV=tV + 2 * m by lia,
        hV m (by lia)]
    · rw [f4 _ (by lia),e3,f2 _ (by unfold tU; lia),e1,h1 m (by lia)]
  · rw [f4 c (by lia),e3,f2 c c1,e1,h2 c c1 c2]
def sRF:Q := .seq sCp (forQ 163 441 (.seq (sZero tAc) (.seq sAll (.seq sOut (.seq (.cstE 48 0 0) (sSt tU tN))))))
theorem stc_lt {m j:ℕ} (hm:m < 16) (hj:j < 441):aR≤stc m j∧stc m j < 8400086720∧stc m j % 2=0:=by
  unfold stc aR; omega
theorem stc_inj {m j m' j':ℕ} (hj:j < 441) (hj':j' < 441) (h:stc m j=stc m' j'):m=m'∧j=j':=by
  unfold stc at h; omega
theorem sRF_spec (x:QS) {V:E2[X]} {z:E2} {T:ℕ→ℕ→E2} (hVd:V.natDegree < 16) (hV:Arr x tV V.coeff)
    (hN:Arr x tN (Nz z).coeff) (hT : ∀ k < 696,∀ m < 16,x.e (tTc k m)=T k m) :
    At (fun y ↦ (∀ m < 16,∀ j < 441,y.e (stc m j) =
        ∑ k∈range 696,XK inp k ^ j * T k m + ((X ^ j * V) %ₘ Nz z).coeff m) ∧
      (∀ c,64≤c→c < aR→y.e c=x.e c)) (evalQ inp sRF x):=by
  unfold sRF
  have hAc:AZ tAc:=by unfold AZ tAc; lia
  have hU':AZ tU:=by unfold AZ tU; lia
  have hN':AZ tN:=by unfold AZ tN; lia
  refine sq (sCp_spec x hV) fun y1 ⟨a1,f1⟩ ↦ ?_
  have H:=forQ_spec (inp:=inp) (r:=163) (n:=441)
    (b := .seq (sZero tAc) (.seq sAll (.seq sOut (.seq (.cstE 48 0 0) (sSt tU tN)))))
    (by simp [wrI,sZero,sAll,sAk,sOut,sSt,forQ,adr,adr2,inc]) (by decide) (by decide) (by decide)
    (fun j y ↦ (∀ k < 696,∀ m < 16,y.e (tTc k m)=XK inp k ^ j * T k m) ∧
      Arr y tU ((X ^ j * V) %ₘ Nz z).coeff∧Arr y tN (Nz z).coeff ∧
      (∀ j' < j,∀ m < 16,y.e (stc m j') =
        ∑ k∈range 696,XK inp k ^ j' * T k m + ((X ^ j' * V) %ₘ Nz z).coeff m) ∧
      (∀ c,64≤c→c < aR→y.e c=x.e c))
    (fun j y w1 w2 h ↦ h) y1 ⟨fun k hk m hm ↦ by
        have:=tTc_lt hk hm
        rw [f1 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),pow_zero,one_mul,hT k hk m hm],
      fun m hm ↦ by
        rw [a1 m hm,pow_zero,one_mul,(modByMonic_eq_self_iff (Nz_monic z)).2]
        rw [degree_eq_natDegree (Nz_monic z).ne_zero,natDegree_Nz]
        exact (degree_le_natDegree).trans_lt (by exact_mod_cast hVd),
      fun m hm ↦ by rw [f1 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),hN m hm],
      fun j h ↦ absurd h (by lia),fun c c0 c1 ↦ f1 c (by lia) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia)))⟩ ?_
  · exact ⟨fun m hm j hj ↦ H.1.2.2.2.1 j hj m hm,H.1.2.2.2.2⟩
  rintro j hj y hy ⟨h1,h2,h3,h4,h5⟩
  refine sq (sZero_spec y hAc) fun y2 ⟨a2,f2,g2⟩ ↦ ?_
  have T2 : ∀ k < 696,∀ m < 16,y2.e (tTc k m)=XK inp k ^ j * T k m:=fun k hk m hm ↦ by
    have:=tTc_lt hk hm
    rw [f2 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),h1 k hk m hm]
  refine sq (sAll_spec y2 a2 T2) fun y3 ⟨a3,t3,f3,g3⟩ ↦ ?_
  have j3:y3.i 163=toWord j:=by rw [g3,g2 163 (by decide) (by decide) (by decide) (by decide),hy]
  have U3:Arr y3 tU ((X ^ j * V) %ₘ Nz z).coeff:=fun m hm ↦ by
    rw [f3 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),
      f2 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),h2 m hm]
  refine sq (sOut_spec y3 hj j3 a3 U3) fun y4 ⟨a4,f4,g4⟩ ↦ ?_
  refine sq (F_cstE y4 48 0 0) fun y5 ⟨i5,e5,f5⟩ ↦ ?_
  have nst : ∀ c,(64≤c∧c < aR)∨8400086720≤c → ¬ (∃ m < 16,c=stc m j):=fun c hc ⟨m,hm,h⟩ ↦ by
    have:=stc_lt hm hj; unfold aR at *; lia
  have U5:Arr y5 tU ((X ^ j * V) %ₘ Nz z).coeff:=fun m hm ↦ by
    rw [f5 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),f4 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (nst _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia)))),
      U3 m hm]
  have N5:Arr y5 tN (Nz z).coeff:=fun m hm ↦ by
    rw [f5 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),f4 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (nst _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia)))),
      f3 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),
      f2 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),h3 m hm]
  refine sq1 (sSt_spec y5 hU' hN' (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) U5 N5) fun y6 ⟨a6,f6,g6⟩ ↦
    ⟨fun k hk m hm ↦ ?_,fun m hm ↦ ?_,fun m hm ↦ ?_,fun j' hj' m hm ↦ ?_,fun c c0 c1 ↦ ?_⟩
  · have:=tTc_lt hk hm
    rw [f6 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia)))
      (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),f5 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),
      f4 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (nst _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia)))),
      t3 k hk m hm,pow_succ]; ring
  · rw [a6 m hm,e5,show (⟨wK 0,wK 0⟩:E2)=0 from cst_zero,← step_mod z 0 (mod_deg z _),map_zero,sub_zero,
      mul_modByMonic_right,← mul_assoc,← pow_succ']
  · rw [f6 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia)))
      (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),N5 m hm]
  · have:=stc_lt hm (show j' < 441 by lia)
    rw [f6 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia)))
      (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),f5 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia)))]
    by_cases e:j'=j
    · subst e; rw [a4 m hm]; simp only [zero_add]
    · rw [f4 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia)))
        (fun ⟨m',hm',h⟩ ↦ e (stc_inj (by lia) hj h).2),
        f3 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),
        f2 _ (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),h4 j' (by lia) m hm]
  · rw [f6 c (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia)))
      (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),f5 c (by lia),
      f4 c (by lia) (by lia) (nst c (Or.inl ⟨c0,c1⟩)),
      f3 c c0 (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),
      f2 c (by lia) (by (((try simp only [tT,tU,tN,tAc,aR,InT,tTc,stc,tV] at *); lia))),h5 c c0 c1]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2
variable {inp:ℕ→Word}
def YM (inp:ℕ→Word) (k:ℕ):E2 :=
  ∑ ℓ∈range 16,Gw inp (QK inp k) ℓ * eqm (fun i ↦ inE inp (aL + 6 + 8 * i)) ℓ
def sF:Q := .seq sNz (.seq (sEq (aL + 6) tE) (.seq sYk (.seq sV15 (.seq sVc (.seq sMain sRF)))))
theorem sF_spec (x:QS) {z:E2} (hq : ∀ k < 696,QK inp k < 2 ^ 22) (hNz:Nm inp=Nz z)
    (hVd:(VcM inp (V15M inp (zM inp))).natDegree < 16) :
    At (fun y ↦ (∀ m < 16,∀ j < 441,y.e (stc m j) = ∑ k∈range 696,XK inp k ^ j * (YM inp k *
        (Rj inp z k 696).coeff m) + ((X ^ j * VcM inp (V15M inp (zM inp))) %ₘ Nz z).coeff m) ∧
      (∀ c,64≤c→c < aR→y.e c=x.e c)) (evalQ inp sF x):=by
  unfold sF
  have hE:AZ tE:=by unfold AZ tE; lia
  refine sq (sNz_spec x) fun y1 ⟨N1,Z1,z1,c1,f1⟩ ↦ ?_
  rw [hNz] at N1
  refine sq (sEq_spec y1 (base:=aL + 6) (by unfold Inp aL; lia) hE) fun y2 ⟨E2',f2⟩ ↦ ?_
  refine sq (sYk_spec y2 hq E2') fun y3 ⟨Y3,f3⟩ ↦ ?_
  have g3 : ∀ c,64≤c → ¬ (tE≤c∧c < tE + 32) → ¬ (tY≤c∧c < tY + 1392)→y3.e c=y1.e c :=
    fun c c0 c1 c2 ↦ by rw [f3 c (by lia) (by lia) (by lia) c2,f2 c (by lia) (by lia) (by lia) c1]
  have r3 : ∀ c,c < 64→c≠34→c≠36→c≠38→c≠58→c≠60→c≠62→y3.e c=y1.e c :=
    fun c c0 c1 c2 c3 c4 c5 c6 ↦ by
      rw [f3 c c1 c2 c3 (by unfold tY; lia),f2 c c4 c5 c6 (by unfold tE; lia)]
  have h28:y3.e 28=cEm:=by rw [r3 28 (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
    (by lia),c1]
  refine sq (sV15_spec y3 h28) fun y4 ⟨v4,f4⟩ ↦ ?_
  rw [r3 24 (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia),z1] at v4
  have Z4:Arr y4 tZ (fun _ ↦ 0):=fun m hm ↦ by
    rw [f4 _ (by unfold tZ; lia) (by unfold InV tZ tG tPk tE2; lia),g3 _ (by unfold tZ; lia)
      (by unfold tZ tE; lia) (by unfold tZ tY; lia),Z1 m hm]
  refine sq (sVc_spec y4 Z4) fun y5 ⟨V5,_,f5⟩ ↦ ?_
  rw [v4] at V5
  have g5 : ∀ c,64≤c→c < 8400102600∨8400102732≤c → ¬ InV c → ¬ (tE≤c∧c < tE + 32) →
      ¬ (tY≤c∧c < tY + 1392)→y5.e c=y1.e c:=fun c c0 c1 c2 c3 c4 ↦ by
    rw [f5 c c0 (by unfold tP; omega) (by unfold tV; omega),f4 c c0 c2,g3 c c0 c3 c4]
  have N5:Arr y5 tN (Nz z).coeff:=fun m hm ↦ by
    rw [g5 _ (by unfold tN; lia) (by unfold tN; lia) (by unfold InV tN tG tPk tE2; lia)
      (by unfold tN tE; lia) (by unfold tN tY; lia),N1 m hm]
  have Y5 : ∀ k < 696,y5.e (tY + 2 * k)=YM inp k:=fun k hk ↦ by
    rw [f5 _ (by unfold tY; lia) (by unfold tY tP; lia) (by unfold tY tV; lia),
      f4 _ (by unfold tY; lia) (by unfold InV tY tG tPk tE2; lia),Y3 k hk]
    rfl
  refine sq (sMain_spec y5 N5 Y5) fun y6 ⟨T6,f6⟩ ↦ ?_
  have V6:Arr y6 tV (VcM inp (V15M inp (zM inp))).coeff:=fun m hm ↦ by
    rw [f6 _ (by unfold tV; lia) (by unfold tV tR; lia) (by unfold tV tT; lia),V5 m hm]
  have N6:Arr y6 tN (Nz z).coeff:=fun m hm ↦ by
    rw [f6 _ (by unfold tN; lia) (by unfold tN tR; lia) (by unfold tN tT; lia),N5 m hm]
  refine sq1 (sRF_spec y6 hVd V6 N6 (fun k hk m hm ↦ T6 k hk m hm)) fun y7 ⟨a7,f7⟩ ↦ ⟨a7,fun c c0 c1 ↦ ?_⟩
  have:=c1; unfold aR at this
  rw [f7 c c0 c1,f6 c c0 (by unfold tR; lia) (by unfold tT; lia),g5 c c0 (by lia)
    (by unfold InV tG tPk tE2; lia) (by unfold tE; lia) (by unfold tY; lia),f1 c (by lia) c0]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Whir.PQ.Rep Lvm6.PQFields Lvm6.Subfield32.Whir
theorem consts:Lvm6.Whir.PQ.Rep.bS=aS∧Lvm6.Whir.PQ.Rep.bV=aV∧Lvm6.Whir.PQ.Rep.bL2=aL ∧
    XGB.wB6 2=wB2∧xsB=aXs∧mXK=aX∧mW=aW∧mStage=aSt:=by decide +kernel
theorem am (x:K):algebraMap K E2 x=⟨x,0⟩:=rfl
theorem ptM_eq (v:ℕ):ptM v=algebraMap K E2 (Lvm6.Subfield32.point v):=rfl
theorem ptM_B {v:ℕ} (hv:v < 2 ^ 32):ptM v=algebraMap B32 E2 (ptB v):=by
  rw [ptM_eq,← ptB_coe hv]; rfl
theorem lanes_image:(univ:Finset (Fin (0 + 4)→Bool)).image laneN=range 16:=by decide
theorem sum_lanes {M:Type*} [AddCommMonoid M] (f:ℕ→M) :
    ∑ u:Fin (0 + 4)→Bool,f (laneN u) = ∑ ℓ∈range 16,f ℓ:=by
  rw [← lanes_image,sum_image fun a _ b _ h ↦ laneN_injective h]
theorem bits_lane (u:Fin (0 + 4)→Bool):bitsToNat u=laneN u:=by
  unfold bitsToNat laneN
  refine sum_congr rfl fun i _ ↦ ?_
  cases u i <;> simp
theorem WiM_eq {i:ℕ} (hi:i≤4):WiM i=(vanB i).map (algebraMap B32 E2):=by
  have:2 ^ i≤2 ^ 4:=Nat.pow_le_pow_right (by lia) hi
  rw [WiM,vanB,Polynomial.map_prod]
  refine prod_congr rfl fun v hv ↦ ?_
  rw [Polynomial.map_add,map_X,map_C,ptM_B (by simp at hv; lia)]
theorem cBM_eq {i:ℕ} (hi:i≤4):cBM i=algebraMap B32 E2 (cB i):=by
  have:2 ^ i≤2 ^ 4:=Nat.pow_le_pow_right (by lia) hi
  rw [cBM,cB,vanB,eval_prod,map_prod]
  refine prod_congr rfl fun v hv ↦ ?_
  rw [eval_add,eval_X,eval_C,map_add,ptM_B (by lia),ptM_B (by simp at hv; lia)]
theorem W4m_eq:W4m=W4B.map (algebraMap B32 E2):=WiM_eq (le_refl 4)
theorem cEm_eq:cEm=cE:=by
  have:cEm=cBM 4:=by unfold cEm cBM; rw [show (2:ℕ) ^ 4=16 from rfl]
  rw [this,cBM_eq (le_refl 4)]; rfl
theorem Nm_eq (inp:ℕ→Word):Nm inp=Nz (cE * zM inp):=by
  rw [Nm,Nz,W4m_eq,cEm_eq,CharTwo.sub_eq_add]
theorem cBM_ne {i:ℕ} (hi:i≤4):cBM i≠0:=by
  rw [cBM_eq hi]; exact (map_ne_zero (algebraMap B32 E2)).2 (cB_ne_zero hi)
theorem nov_eq {u:ℕ}:C (scM u) * NovM u=(novelB u).map (algebraMap B32 E2):=by
  rw [scM,NovM,novelB,Polynomial.map_prod,← prod_inv_distrib,map_prod,← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi4:i≤4:=by simp at hi; lia
  split
  · rw [WhB,Polynomial.map_mul,Polynomial.map_C,map_inv₀ (algebraMap B32 E2),← cBM_eq hi4,WiM_eq hi4]
  · rw [inv_one,map_one,mul_one,Polynomial.map_one]
theorem novelB_coe (u:Fin 16):((basisNovel u:degreeLT B32 16):B32[X])=novelB u:=by
  rw [basisNovel,Module.Basis.coe_mk]
theorem vanK (a:ℕ):algebraMap K E2 (vanishingAt 4 (Lvm6.Subfield32.point a)) =
    ∏ v∈range 16,(ptM a + ptM v):=by
  rw [vanishingAt,show (2:ℕ) ^ 4=16 from rfl,map_prod]
  exact prod_congr rfl fun v _ ↦ by rw [map_add,← ptM_eq,← ptM_eq]
theorem cEm_K:cEm=algebraMap K E2 (vanishingAt 4 (basisVec 4)):=by
  rw [basisVec,vanK,show (2:ℕ) ^ 4=16 from rfl]; rfl
theorem gM_eq (j:ℕ):gM j=algebraMap K E2 (gam' j):=by
  rw [gM,gam',normVanishingAt,map_mul,map_inv₀,← cEm_K,basisVec,vanK]
theorem spanM_eq (k v:ℕ):spanM k v=algebraMap K E2 (spanPt k v):=by
  rw [spanM,spanPt,map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split
  · rw [gM_eq]
  · rw [map_zero]
theorem PkM_eq (k:ℕ) (y:E2):PkM k y=Pk k y:=by
  rw [PkM,Pk,div_eq_mul_inv,map_prod]
  simp only [spanM_eq,gM_eq,map_add]
theorem XpM_eq (c:ℕ) (y:E2):XpM (fun k ↦ PkM k y) c=Xp c y:=by
  rw [XpM,Xp]
  exact prod_congr rfl fun k _ ↦ by rw [PkM_eq]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Whir.PQ.Rep Lvm6.PQFields Lvm6.Subfield32.Whir
open LeanVM.Protocol.Compile (Ev)
variable {M:Mem} {cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)}
  {o:TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22)} {l2:List Ev}
theorem inE_rd (a:ℕ):inE (rd M) a=rdE2 M a:=rfl
theorem ev_cell (hB:BldIn (V2 bFmt) M cs o l2) (hL:LogRS l2) {k:ℕ} (hk:k < 306) :
    inE (rd M) (aL + 2 * k)=l2Val l2 k:=by
  rw [inE_rd,← consts.2.2.1]
  rcases hL k hk with ⟨x,hx⟩ | ⟨x,hx⟩
  · have:=hB.evs k hk _ hx
    rw [EvCell] at this; rw [this,l2Val,hx]
  · have:=hB.evs k hk _ hx
    rw [EvCell] at this; rw [this,l2Val,hx]
theorem ofFn_getD {n:ℕ} (f:Fin n→E2) {i:ℕ} (hi:i < n):(List.ofFn f).getD i 0=f ⟨i,hi⟩:=by
  simp [hi]
theorem take_getD (l:List E2) {i n:ℕ} (hi:i < n):(l.take n).getD i 0=l.getD i 0:=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_take,hi]
theorem len_rs (e:ℕ→E2):(decBo e).rs.length=12:=by simp [decBo]
theorem rs_getD (e:ℕ→E2) {i:ℕ} (hi:i < 12):(decBo e).rs.getD i 0=e (4 * i + 3):=by
  simp only [decBo]; rw [ofFn_getD _ hi]
theorem eqm_eq (e:ℕ→E2) (r:ℕ→E2) (hr : ∀ i < 4,r i=e (4 * i + 3)) (ℓ:ℕ) :
    eqm r ℓ=eqAt ((decBo e).rs.take 4) ℓ:=by
  rw [eqm,eqAt,List.length_take,len_rs,show min 4 12=4 from rfl]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi:i < 4:=by simpa using hi
  rw [take_getD _ hi,rs_getD _ (by lia),hr i hi]
theorem eqm_eq' (e:ℕ→E2) (r:ℕ→E2) (hr : ∀ i < 4,r i=e (4 * (4 + i) + 3)) (ℓ:ℕ) :
    eqm r ℓ=eqAt (((decBo e).rs.drop 4).take 4) ℓ:=by
  rw [eqm,eqAt,List.length_take,List.length_drop,len_rs,show min 4 (12 - 4)=4 from rfl]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi:i < 4:=by simpa using hi
  rw [take_getD _ hi,List.getD_eq_getElem?_getD,List.getElem?_drop,← List.getD_eq_getElem?_getD,
    rs_getD _ (by omega),hr i hi]
theorem r58_eq (e:ℕ→E2) (r:ℕ→E2) (hr : ∀ i < 4,r i=e (4 * (4 + i) + 3)) :
    ∏ i∈range 4,r i=r58 (decBo e).rs:=by
  rw [r58,rs_getD _ (by lia),rs_getD _ (by lia),rs_getD _ (by lia),rs_getD _ (by lia)]
  simp only [prod_range_succ,prod_range_zero,one_mul]
  rw [hr 0 (by lia),hr 1 (by lia),hr 2 (by lia),hr 3 (by lia)]
theorem decBo_ζ (e:ℕ→E2):(decBo e).ζ=e 65:=rfl
theorem h_getD (e:ℕ→E2) {c:ℕ} (hc:c < 16):(decBo e).h.getD c 0=e (48 + c):=by
  simp only [decBo]; rw [ofFn_getD _ hc]
theorem V_getD (e:ℕ→E2) {u:ℕ} (hu:u < 15):(decBo e).V.getD u 0=e (66 + u):=by
  simp only [decBo]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hu),← List.getD_eq_getElem?_getD,
    ofFn_getD _ hu]
theorem V_getD15 (e:ℕ→E2):(decBo e).V.getD 15 0=v15 (decBo e).rs (decBo e).h
    (List.ofFn fun u:Fin 15 ↦ e (66 + u)) (e 65):=by
  simp only [decBo]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
  simp
variable (hB:BldIn (V2 bFmt) M cs o l2) (hL:LogRS l2)
include hB hL
theorem zM_eq:zM (rd M)=(decBo (l2Val l2)).ζ:=by
  rw [decBo_ζ,zM,show aL + 130=aL + 2 * 65 from rfl,ev_cell hB hL (by lia)]
theorem rM_eq {i:ℕ} (hi:i < 4):rM (rd M) i=l2Val l2 (4 * (4 + i) + 3):=by
  rw [rM,show aL + 38 + 8 * i=aL + 2 * (4 * (4 + i) + 3) by lia,ev_cell hB hL (by lia)]
theorem V15M_eq:V15M (rd M) (zM (rd M))=(decBo (l2Val l2)).V.getD 15 0:=by
  rw [V_getD15,V15M,v15,div_eq_mul_inv,r58_eq _ _ fun i hi ↦ rM_eq hB hL hi,zM_eq hB hL,decBo_ζ,hAt]
  refine congrArg (· * _) (congrArg₂ (· + ·) ?_ ?_)
  · refine sum_congr rfl fun c hc ↦ ?_
    have hc:c < 16:=by simpa using hc
    rw [XpM_eq,h_getD _ hc,hM,show aL + 96 + 2 * c=aL + 2 * (48 + c) by lia,ev_cell hB hL (by lia),
      mul_comm]
  · refine sum_congr rfl fun u hu ↦ ?_
    have hu:u < 15:=by simpa using hu
    rw [eqm_eq' _ _ (fun i hi ↦ rM_eq hB hL hi),VM,ofFn_getD _ hu,
      show aL + 132 + 2 * u=aL + 2 * (66 + u) by lia,ev_cell hB hL (by lia)]
theorem VuM_eq {u:ℕ} (hu:u < 16) :
    VuM (rd M) (V15M (rd M) (zM (rd M))) u=(decBo (l2Val l2)).V.getD u 0:=by
  rw [VuM]
  split
  · subst_vars; exact V15M_eq hB hL
  · rw [V_getD _ (by lia),VM,show aL + 132 + 2 * u=aL + 2 * (66 + u) by lia,ev_cell hB hL (by lia)]
theorem VcM_eq:VcM (rd M) (V15M (rd M) (zM (rd M)))=VpolB (decBo (l2Val l2)):=by
  rw [VcM,VpolB,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [novelB_coe,← nov_eq,map_mul,mul_assoc,VuM_eq hB hL u.isLt]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Whir.PQ.Rep Lvm6.PQFields Lvm6.Subfield32.Whir
open LeanVM.Protocol.Compile (Ev)
variable {M:Mem} {cs:List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)}
  {o:TailOutPQ E2 159 Lvm6.PQM1.M1.L.t (2 ^ 22)} {l2:List Ev} {xs:ℕ→Fin (2 ^ 22)}
theorem XK_eq (hW:WOut M xs) {k:ℕ} (hk:k < 696):XK (rd M) k=XA xs k:=by
  rw [← (hW k hk).1,consts.2.2.2.2.2.1]; rfl
theorem WK_eq (hW:WOut M xs) {k:ℕ} (hk:k < 696):WK (rd M) k=wA xs k:=by
  rw [← (hW k hk).2,consts.2.2.2.2.2.2.1]; rfl
theorem QK_eq (hX:XsAt M xs) {k:ℕ} (hk:k < 696):QK (rd M) k=xs k:=by
  rw [QK,← consts.2.2.2.2.1]; exact hX.1 k hk
theorem bits_lane' (u:Fin (0 + 4)→Bool):LeanVM.Protocol.Whir.bitsToNat u=laneN u:=by
  unfold LeanVM.Protocol.Whir.bitsToNat laneN
  refine sum_congr rfl fun i _ ↦ ?_
  cases u i <;> simp
theorem Gw_eq (hB:BldIn (V2 bFmt) M cs o l2) (hX:XsAt M xs) {k:ℕ} (hk:k < 696) (u:Fin (0 + 4)→Bool) :
    Gw (rd M) (QK (rd M) k) (laneN u)=wordOf cs u (xs k):=by
  have:=hB.word (xs k) u
  rw [bits_lane',consts.2.2.2.1,show (2:ℕ) ^ (0 + 4)=16 from rfl] at this
  rw [Gw,QK_eq hX hk,inE_rd]
  exact this
theorem dot_eq (hB:BldIn (V2 bFmt) M cs o l2) (hX:XsAt M xs) {k:ℕ} (hk:k < 696) (f:ℕ→E2) :
    ∑ ℓ∈range 16,Gw (rd M) (QK (rd M) k) ℓ * f ℓ = ∑ u,f (laneN u) * wordOf cs u (xs k):=by
  rw [← sum_lanes]
  exact sum_congr rfl fun u _ ↦ by rw [Gw_eq hB hX hk,mul_comm]
theorem prod_eq (hW:WOut M xs) {k:ℕ} (ξ:E2) :
    ∏ k'∈(range 696).erase k,(ξ + XK (rd M) k') = ∏ k'∈(range 696).erase k,(ξ - XA xs k') :=
  prod_congr rfl fun k' hk' ↦ by
    rw [XK_eq hW (by simp at hk'; lia),CharTwo.sub_eq_add]
theorem cS_eq (hB:BldIn (V2 bFmt) M cs o l2) (hX:XsAt M xs) (hW:WOut M xs) {k:ℕ} (hk:k < 696)
    (ξ α:E2):cS (rd M) ξ α k=cA (wordOf cs) xs ξ α k:=by
  rw [cS,cA,WK_eq hW hk,prod_eq hW,dot_eq hB hX hk,SE]
theorem coin_val (s:Fin (159 + 1)→E2) (l:Fin 80) :
    ((coinD bFmt s l).1:E2)=if (s (ixi l)).im≠0 then s (ixi l) else gen0:=by
  unfold coinD; dsimp only; by_cases h:(s (ixi l)).im≠0 <;> simp [h]
theorem RSl_eq (hB:BldIn (V2 bFmt) M cs o l2) (hX:XsAt M xs) (hW:WOut M xs) {l:ℕ} (hl:l < 80)
    (j:ℕ):RSl (rd M) l j =
      RsA (wordOf cs) xs (coinD bFmt o.s ⟨l,hl⟩).1.1 (o.s (ixa ⟨l,hl⟩)) (o.v.getD l 0) j:=by
  have hs : ∀ i (hi:i < 160),inE (rd M) (aS + 2 * i)=o.s ⟨i,hi⟩:=fun i hi ↦ by
    rw [inE_rd,← consts.1]; exact hB.smp ⟨i,hi⟩
  have hξ:xiM (rd M) l=(coinD bFmt o.s ⟨l,hl⟩).1.1:=by
    rw [xiM,show aS + 4 * l=aS + 2 * (2 * l) by lia,hs _ (by lia),coin_val]
    rfl
  have hα:inE (rd M) (aS + 2 * (2 * l + 1))=o.s (ixa ⟨l,hl⟩):=hs _ _
  have hv:inE (rd M) (aV + 2 * l)=o.v.getD l 0:=by rw [inE_rd,← consts.2.1]; exact hB.ans l hl
  have hsum : ∀ ξ α:E2,∑ k∈range 696,XK (rd M) k ^ j * cS (rd M) ξ α k =
      ∑ k∈range 696,XA xs k ^ j * cA (wordOf cs) xs ξ α k:=fun ξ α ↦ sum_congr rfl fun k hk ↦ by
    rw [XK_eq hW (by simpa using hk),cS_eq hB hX hW (by simpa using hk)]
  rw [RSl,RS,RsA,hξ,hα,hv,CharTwo.sub_eq_add,hsum]
theorem YM_eq (hB:BldIn (V2 bFmt) M cs o l2) (hL:LogRS l2) (hX:XsAt M xs) {k:ℕ} (hk:k < 696) :
    YM (rd M) k=LrE (decBo (l2Val l2)) (fun u ↦ wordOf cs u (xs k)):=by
  have hr : ∀ i < 4,inE (rd M) (aL + 6 + 8 * i)=l2Val l2 (4 * i + 3):=fun i hi ↦ by
    rw [show aL + 6 + 8 * i=aL + 2 * (4 * i + 3) by lia,ev_cell hB hL (by lia)]
  rw [YM,dot_eq hB hX hk,LrE]
  exact sum_congr rfl fun u _ ↦ by rw [eqm_eq _ _ hr]
theorem Rj_eq (hW:WOut M xs) (z:E2) {k:ℕ} (hk:k < 696):Rj (rd M) z k 696=LbA xs (Nz z) k:=by
  have : ∏ k'∈(range 696).erase k,(X - C (XK (rd M) k')) = ∏ k'∈(range 696).erase k,(X - C (XA xs k')) :=
    prod_congr rfl fun k' hk' ↦ by rw [XK_eq hW (by simp at hk'; lia)]
  rw [Rj,LbA,WK_eq hW hk,this]
theorem Frow (hB:BldIn (V2 bFmt) M cs o l2) (hL:LogRS l2) (hX:XsAt M xs) (hW:WOut M xs) (m j:ℕ) :
    ∑ k∈range 696,XK (rd M) k ^ j * (YM (rd M) k * (Rj (rd M) (zeta' (decBo (l2Val l2))) k 696).coeff m) +
      ((X ^ j * VcM (rd M) (V15M (rd M) (zM (rd M)))) %ₘ Nz (zeta' (decBo (l2Val l2)))).coeff m =
      (RfA (wordOf cs) xs (decBo (l2Val l2)) j).coeff m:=by
  have hsum : ∑ k∈range 696,XK (rd M) k ^ j * (YM (rd M) k *
      (Rj (rd M) (zeta' (decBo (l2Val l2))) k 696).coeff m) = ∑ k∈range 696,
      (C (XA xs k ^ j * LrE (decBo (l2Val l2)) (fun u ↦ wordOf cs u (xs k))) *
        LbA xs (Nz (zeta' (decBo (l2Val l2)))) k).coeff m:=sum_congr rfl fun k hk ↦ by
    have hk:k < 696:=by simpa using hk
    rw [coeff_C_mul,XK_eq hW hk,YM_eq hB hL hX hk,Rj_eq hW _ hk,mul_assoc]
  rw [RfA,coeff_sub,finsetSum_coeff,CharTwo.sub_eq_add,VcM_eq hB hL,hsum]
theorem natDeg_VpolB (bo:OutD):(VpolB bo).natDegree < 16:=by
  have:(VpolB bo).natDegree≤15:=by
    refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map,novelB_coe,natDegree_novelB u.isLt]; omega
  omega
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
namespace Lvm6.Whir.PQ.BLD.MQ
open RecursionFast Lvm.X Lvm6.X LeanVM.Parameters Lvm6.Whir.PQ.BLD Finset Polynomial
open Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.CNPD2 Lvm6.Whir.PQ.Rep Lvm6.PQFields
open LeanVM.Protocol.Compile (Ev)
def sfQ:Q := .seq sPh sF
def sf:XIR:=comp 0 sfQ
instance (a:ℕ):Decidable (ER a):=by unfold ER; infer_instance
instance (a:ℕ):Decidable (IR a):=by unfold IR; infer_instance
def wfB:ℕ→Q→Bool
  | _,.mulE d a b => decide (ER d∧ER a∧ER b)
  | _,.addE d a b => decide (ER d∧ER a∧ER b)
  | _,.invE d a => decide (ER d∧ER a)
  | _,.movE d a => decide (ER d∧ER a)
  | _,.cstE d _ _ => decide (ER d)
  | _,.ptE d r => decide (ER d∧IR r)
  | _,.ldE d r => decide (ER d∧IR r)
  | _,.ldK d r => decide (ER d∧IR r)
  | _,.ldI d r => decide (IR d∧IR r)
  | _,.stE r d => decide (IR r∧ER d)
  | _,.setI d _ => decide (IR d)
  | _,.opI _ d a b => decide (IR d∧(IR a∨a < 4)∧(IR b∨b < 4))
  | _,.imI r d => decide (IR r∧ER d)
  | k,.seq p q => wfB k p && wfB k q
  | k,.ite r p q => decide (IR r) && wfB k p && wfB k q
  | k,.loop n b => decide (k < 5∧n < 2 ^ 64) && wfB (k + 1) b
theorem wfB_sound : ∀ (c:Q) (k:ℕ),wfB k c=true→WFQ k c
  | .mulE ..,_,h | .addE ..,_,h | .invE ..,_,h | .movE ..,_,h | .cstE ..,_,h | .ptE ..,_,h
  | .ldE ..,_,h | .ldK ..,_,h | .ldI ..,_,h | .stE ..,_,h | .setI ..,_,h | .opI ..,_,h
  | .imI ..,_,h => by simpa [wfB,WFQ] using h
  | .seq p q,k,h => by
    simp only [wfB,Bool.and_eq_true] at h
    exact ⟨wfB_sound p k h.1,wfB_sound q k h.2⟩
  | .ite r p q,k,h => by
    simp only [wfB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,wfB_sound p k h.1.2,wfB_sound q k h.2⟩
  | .loop n b,k,h => by
    simp only [wfB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,wfB_sound b (k + 1) h.2⟩
theorem wf_sf:WFQ 0 sfQ:=wfB_sound _ _ (by decide +kernel)
open Lvm6.Subfield32.Machine in
private theorem wf_comp_frame (q:Q) (k:ℕ) (h:WFQ k q) :
    WF (comp k q) ∧ ∀ i,182 ≤ i → i < 182 + 2*k → ¬ Writes (comp k q) i:=by
  have blk {d:ℕ} {ps:List Prim} (hd:ER d) (hp:DstOk d ps) (n:ℕ) :
      WF (.blk ps) ∧ ∀ i,182 ≤ i → i < 182 + 2*n → ¬ Writes (.blk ps) i:=by
    unfold ER at hd
    refine ⟨dst_ge4 hp (by omega),?_⟩
    rintro i hi _ ⟨p,hm,rfl⟩
    have := hp p hm
    omega
  induction q generalizing k with
  | mulE d a b => exact blk h.1 (mulE2C_dst d a b) k
  | addE d a b => exact blk h.1 (addE2C_dst d a b) k
  | invE d a => exact blk h.1 (invE2C_dst d a) k
  | seq p q hp hq =>
    obtain ⟨a,b⟩:=hp k h.1
    obtain ⟨c,d⟩:=hq k h.2
    exact ⟨⟨a,c⟩,fun i l u z => Or.elim z (b i l u) (d i l u)⟩
  | ite r p q hp hq =>
    obtain ⟨a,b⟩:=hp k h.2.1
    obtain ⟨c,d⟩:=hq k h.2.2
    exact ⟨⟨a,c⟩,fun i l u z => Or.elim z (b i l u) (d i l u)⟩
  | loop n b ih =>
    have hk:k < 5:=h.1
    obtain ⟨a,b'⟩:=ih (k+1) h.2.2
    refine ⟨⟨by simp [WF,Prim.dst]; omega,by unfold cTmp; omega,by unfold regs; omega,
      b' _ (by omega) (by omega),a⟩,?_⟩
    intro i l u
    simp [comp,Writes,Prim.dst,cTmp,b' i l (by omega)]
    omega
  | ptE d r =>
    have hd:ER d:=h.1
    unfold ER at hd
    refine ⟨⟨copyPoint_wf d r (by omega),by simp [WF,Prim.dst]; omega⟩,?_⟩
    intro i l u
    have hx:=basis_no_write d i (by omega) (by omega) (by omega) Lvm6.Subfield32.gates
    simp [comp,copyPoint,Writes,Prim.dst,hx]
    omega
  | _ =>
    simp only [WFQ,ER,IR] at h
    constructor
    · simp [comp,WF,gPs,zPs,Prim.dst,cTmp] <;> omega
    · intro i l u
      simp [comp,Writes,gPs,zPs,Prim.dst,cTmp] <;> omega
open Lvm6.Subfield32.Machine Lvm6.Subfield32.Static Lvm6.FD in
private theorem comp_static (q:Q) (k:ℕ) :
    fixed (comp k q)=true ∧ hasOutF (comp k q)=false:=by
  have h (d:ℕ) (gs:List Lvm6.Subfield32.Shear) :
      fixed (basisCode d gs)=true ∧ hasOutF (basisCode d gs)=false:=by
    induction gs with
    | nil => exact ⟨rfl,rfl⟩
    | cons g gs ih => simp only [basisCode,fixed,hasOutF,ih.1,ih.2,Bool.and_true,Bool.or_false,true_and] <;> exact ⟨rfl,rfl⟩
  induction q generalizing k with
  | ptE d r =>
    obtain ⟨a,b⟩:=h d Lvm6.Subfield32.gates
    simp only [comp,copyPoint,fixed,hasOutF,a,b,Bool.and_true,Bool.or_false,true_and] <;> exact ⟨rfl,rfl⟩
  | seq p q ip iq | ite _ p q ip iq =>
    obtain ⟨a,b⟩:=ip k
    obtain ⟨c,d⟩:=iq k
    simp only [comp,fixed,hasOutF,a,b,c,d,Bool.and_true,Bool.or_false,true_and] <;> exact ⟨rfl,rfl⟩
  | loop n p ih =>
    obtain ⟨a,b⟩:=ih (k+1)
    simp only [comp,fixed,hasOutF,a,b,Bool.and_true,Bool.or_false,true_and] <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩
open Lvm6.Subfield32.Machine Lvm6.Subfield32 in
private theorem matrix_copy (d b:ℕ):
    cost (copyPoint d b) 0=1875 ∧ sizeIR (copyPoint d b)=1875:=by
  have basis (gs:List Shear) :
      cost (basisCode d gs) 0=12 * gs.length + 1 ∧
      sizeIR (basisCode d gs)=12 * gs.length + 1:=by
    induction gs with
    | nil => exact ⟨rfl,rfl⟩
    | cons g gs ih =>
      simp only [basisCode,cost,sizeIR,List.length_cons,ih.1,ih.2]
      change (11 + (12 * gs.length + 1) + 1 = _) ∧ (11 + (12 * gs.length + 1) + 1 = _)
      omega
  obtain ⟨p,q⟩:=basis gates
  have h:gates.length=156:=by rfl
  simp only [copyPoint,cost,sizeIR,p,q,h]
  exact ⟨rfl,rfl⟩
private theorem matrix_cost (e:Q) (d:ℕ) :
    cost (comp d e) 0 =
    Q.rec (motive := fun _ => ℕ)
    (fun _ _ _ => 69) (fun _ _ _ => 3) (fun _ _ => 1109)
    (fun _ _ => 3) (fun _ _ _ => 3) (fun _ _ => 1877)
    (fun _ _ => 16) (fun _ _ => 14) (fun _ _ => 12) (fun _ _ => 44)
    (fun _ _ => 1) (fun _ _ _ _ => 1) (fun _ _ => 1)
    (fun _ _ a b => Nat.add (Nat.add a b) 1)
    (fun _ _ _ a b => Nat.add (max a b) 1)
    (fun n _ a => Nat.add (Nat.add 1 (Nat.add 8 (Nat.mul (toWord n).toNat (Nat.add a 3)))) 1) e:=by
  have copy_eq (r t:ℕ) := (matrix_copy r t).1
  induction e generalizing d <;>
    simp only [comp,cost,copy_eq,len_addE2C,len_mulE2C,len_invE2C, *] <;> rfl
private theorem matrix_size (e:Q) (d:ℕ) :
    sizeIR (comp d e) =
    Q.rec (motive := fun _ => ℕ)
    (fun _ _ _ => 69) (fun _ _ _ => 3) (fun _ _ => 1109)
    (fun _ _ => 3) (fun _ _ _ => 3) (fun _ _ => 1877)
    (fun _ _ => 19) (fun _ _ => 17) (fun _ _ => 13) (fun _ _ => 47)
    (fun _ _ => 1) (fun _ _ _ _ => 1) (fun _ _ => 1)
    (fun _ _ a b => Nat.add (Nat.add a b) 1)
    (fun _ _ _ a b => Nat.add (Nat.add a b) 1)
    (fun n _ a => Nat.add (Nat.add 1 (Nat.add a 11)) 1) e:=by
  have copy_eq (r t:ℕ) := (matrix_copy r t).2
  induction e generalizing d <;>
    simp only [comp,sizeIR,copy_eq,len_addE2C,len_mulE2C,len_invE2C, *] <;> rfl
theorem cost_sf_exact : cost sf 0=11620230249:=by
  rw [sf,matrix_cost]
  decide +kernel
theorem sf_checked:Checked sf 85000000000000 70000:=by
  refine ⟨(Lvm6.Subfield32.Static.wellFormed_iff sf).mpr (wf_comp_frame sfQ 0 wf_sf).1,(comp_static sfQ 0).1,(comp_static sfQ 0).2,?_⟩
  refine ⟨Nat.le_trans (Nat.le_of_eq cost_sf_exact) (by decide),?_⟩
  rw [sf,matrix_size]
  decide +kernel
theorem regs_eq:regs=256:=rfl
theorem sfOK:SFOK sf:=by
  intro I s cs o l2 hInv hsz hB
  have hR0:Rel (rd s.M) s.M ⟨rdE2 s.M,rd s.M⟩ :=
    ⟨hInv,hsz,fun _ _ ↦ rfl,fun _ _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩
  have hR:Rel (rd s.M) (semXIR I sf s).M (evalQ (rd s.M) sfQ ⟨rdE2 s.M,rd s.M⟩):=sim I sfQ 0 s _ wf_sf hR0
  refine ⟨⟨hR.inv,Lvm6.FD.sem_oF I sf s sf_checked.2.2.1,fun x hx1 hx2 ↦ ?_⟩,fun xs hL hadm hX hW ↦ ?_⟩
  · rw [regs_eq] at hx1
    refine hR.hp x hx1 ?_
    have:=iface_ok
    rw [zw_eq]; dsimp only; lia
  have hq : ∀ k < 696,QK (rd s.M) k < 2 ^ 22:=fun k hk ↦ by rw [QK_eq hX hk]; exact (xs k).isLt
  have e1:evalQ (rd s.M) sfQ ⟨rdE2 s.M,rd s.M⟩=evalQ (rd s.M) sF (evalQ (rd s.M) sPh ⟨rdE2 s.M,rd s.M⟩) :=
    ev_seq sPh sF _
  obtain ⟨hS,-⟩:=sPh_spec (inp:=rd s.M) ⟨rdE2 s.M,rd s.M⟩ hq
  have hF:=sF_spec (inp:=rd s.M) (evalQ (rd s.M) sPh ⟨rdE2 s.M,rd s.M⟩) (z:=zeta' (decBo (l2Val l2))) hq
    (by rw [Nm_eq,zM_eq hB hL]; rfl) (by rw [VcM_eq hB hL]; exact natDeg_VpolB _)
  unfold At at hF
  obtain ⟨hF1,hF2⟩:=hF
  have hz : ∀ a,Zw a→a % 2=0→ rdE2 (semXIR I sf s).M a =
      (evalQ (rd s.M) sF (evalQ (rd s.M) sPh ⟨rdE2 s.M,rd s.M⟩)).e a:=fun a h1 h2 ↦ by
    rw [hR.ez a h1 h2,e1]
  refine ⟨fun r hr j hj ↦ ?_,fun kk hkk j hj ↦ ?_⟩
  · rw [consts.2.2.2.2.2.2.2,hz _ (by unfold Zw aSt; lia) (by unfold aSt; lia),
      hF2 _ (by unfold aSt; lia) (by unfold aSt aR; lia),hS r hr j hj,RSl_eq hB hX hW hr]
  · rw [consts.2.2.2.2.2.2.2,show aSt + 2 * (441 * (80 + kk) + j)=stc kk j by unfold stc aR aSt; lia,
      hz _ (by unfold stc aR Zw at *; lia) (by unfold stc aR; lia),hF1 kk hkk j hj,Frow hB hL hX hW]
end Lvm6.Whir.PQ.BLD.MQ
end
section
set_option autoImplicit false
namespace Lvm6.Whir.PQ.BLD
open RecursionFast Lvm.X Lvm6.Whir.PQ.Rep
                               def matB:XIR:=matOf MQ.sf
theorem matB_ok:MatOK matB:=matOK_of MQ.sfOK
theorem matB_checked:Checked matB cMat zMat:=checked_matOf MQ.sf_checked
theorem buildOK_scan {scan:XIR} (hscan:ScanOK scan):BuildOK bFmt (bldOf scan wr matB) :=
  buildOK_final hscan MQ.sfOK
theorem checked_scan {scan:XIR} (hs:Checked scan cScan zScan) :
    Checked (bldOf scan wr matB) (cScan + (cWr + cMat + 1) + 1) (zScan + (zWr + zMat + 1) + 1) :=
  checked_final hs MQ.sf_checked
end Lvm6.Whir.PQ.BLD
end
