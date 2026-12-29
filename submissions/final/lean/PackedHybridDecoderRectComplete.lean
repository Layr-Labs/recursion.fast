import PackedV15RestoreTinyPivot
section SourceOrdinaryKSDualStart
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def firstStart:=prep ++ [const 5309 (ds+12*68096)] ++ pos 5308 6001
def firstBody:=firstStart ++ [.repeatK 202 6309 16096 Dual.z27] ++ [const 5309 base] ++
  [plus 5308 6000 5311] ++ [.repeatK 202 5303 65536 Dual.z27]
def topBody:=firstBody ++ invert ++ [cp 5313 5309] ++ many (emit true) 12 ++ [inc 5303]
def UW (k:Nat):=dry k∨k=5318
def cell (M:Mem) (i j:Nat):=packedRead M (matrixBase+32768*i) j
def holdDot (M:Mem) (j:Nat) :=
  dot M (matrixBase+32768*68096) (ds+12*68096) 32768 j 16096
def topDot (M:Mem) (j:Nat):=dot M matrixBase base 32768 j j
def rawTop (M:Mem) (j:Nat) (k:Axis) :=
  (holdDot M j k + topDot M j k) * (cell M j j)⁻¹
theorem head_29:flat Dual.z29=topBody:=by rfl
theorem uw_small : ∀ i,UW i→small i:=by
  unfold UW dry PW sites BV small;intro;lia
theorem firstStart_spec (h:Regs s.M) (he:rd s.M 5303=toWord j) (hj:j < 65536) :
    let u:=run I firstStart s
    Shift s.M u.M UW∧rd u.M 5308=toWord (matrixBase+32768*68096+j/2) ∧
    rd u.M 5309=toWord (ds+12*68096)∧rd u.M 5311=toWord (j/2) ∧
    rd u.M 5314=Tiny.shift j∧rd u.M 5318=toWord (matrixBase+32768*j+j/2)∧Acc u.M 0:=by
  obtain ⟨h1,ha,hb,hc,hz⟩:=prep_spec (I:=I) h he hj
  obtain ⟨h2,hv⟩:=set_spec (I:=I) (d:=5309) (n:=ds+12*68096) h1.ok (by unfold tmp;decide)
  have h12:=h1.merge h2 (Y:=UW) (by unfold UW PM dry BV clearSet PW sites;intro;tauto)
  have h2':=regs h h12 uw_small
  obtain ⟨h3,hm⟩:=pos_spec (I:=I) h2' (.inr rfl) h2'.goals
    ((h2.frame _ (by decide) (by decide)).trans ha)
  have h23:=h2.merge h3 (Y:=fun k => k=5309∨k=5308) (fun _ h => h)
  rw [firstStart,append,append]
  exact ⟨h12.merge h3 (by unfold UW dry PW;tauto),hm,(h3.frame _ (by decide) (by decide)).trans hv,
    (h23.frame _ (by decide) (by decide)).trans ha,(h23.frame _ (by decide) (by decide)).trans hb,
    (h23.frame _ (by decide) (by decide)).trans hc,acc_keep hz (fun _ _ _ => h23.frame _ (by lia) (by lia))⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualStart
section SourceOrdinaryKSDualTop
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
theorem firstBody_spec (h:Regs s.M) (he:rd s.M 5303=toWord j) (hj:j < 65536)
    (hw:span s.M (ds+12*68096) 16096) (hv:span s.M base j) :
    let u:=run I firstBody s
    Shift s.M u.M UW∧rd u.M 5309=toWord (base+12*j)∧rd u.M 5314=Tiny.shift j ∧
    rd u.M 5318=toWord (matrixBase+32768*j+j/2)∧Acc u.M (fun k => holdDot s.M j k + topDot s.M j k):=by
  obtain ⟨h1,hm,hb,ha,hs,hd,hc⟩:=firstStart_spec (I:=I) h he hj
  have h1':=regs h h1 uw_small
  obtain ⟨h2,_,hc'⟩:=dot_loop (I:=I) h1' Dual.z27 head_27 (by decide) (by unfold PW sites;decide)
    h1'.pitch h1'.held (le_refl 16096) (by decide) (by decide)
    (by intro i hi;unfold matrixBase;lia) hm hs hb (by unfold ds;decide) (by unfold ds;decide)
    (span_move hw (fun _ h _ => high h1.frame uw_small _ (by unfold ds at h;exact Nat.le_trans (by decide) h))) hc
  obtain ⟨h3,hb'⟩:=set_spec (I:=I) (d:=5309) (n:=base) h2.ok (by unfold tmp;decide)
  have h23:=h2.merge h3 (Y:=PW) (by unfold PW sites;rintro _ (h|rfl);exact h;decide)
  have h13:=h1.merge h23 (Y:=UW) (fun _ h => h.elim id (fun e => .inl (.inl e)))
  have h3':=regs h h13 uw_small
  obtain ⟨h4,hm'⟩:=plus_spec (I:=I) (d:=5308) h3.ok (by unfold tmp;decide) h3'.matrix
    ((h23.frame _ (by decide) (by unfold PW sites;decide)).trans ha)
  have h24:=h23.merge h4 (Y:=PW) (by unfold PW;tauto)
  have h14:=h1.merge h24 (Y:=UW) (fun _ h => h.elim id (fun e => .inl (.inl e)))
  have h4':=regs h h14 uw_small
  have he':=(h14.frame 5303 (by decide) (by unfold UW dry BV PW sites;decide)).trans he
  have h34:=h3.merge h4 (Y:=fun k => k=5309∨k=5308) (fun _ h => h)
  obtain ⟨h5,hp,ht⟩:=dot_loop (I:=I) h4' Dual.z27 head_27 (by decide) (by unfold PW sites;decide)
     h4'.pitch he' hj.le (by decide) (by decide) (by intro i hi;unfold matrixBase;lia) hm'
     ((h24.frame _ (by decide) (by unfold PW sites;decide)).trans hs)
     ((h4.frame _ (by decide) (by decide)).trans hb') (by unfold base;decide) (by unfold base;lia)
     (span_move hv (fun _ h _ => high h14.frame uw_small _ (by unfold base at h;exact Nat.le_trans (by decide) h)))
     (acc_keep hc' (fun _ _ _ => h34.frame _ (by lia) (by lia)))
  have h25:=h24.merge h5 (Y:=PW) (fun _ h => h.elim id id)
  have ht1:=dot_high (a:=matrixBase+32768*68096) (b:=ds+12*68096) (c:=32768) (j:=j) (n:=16096)
    h1.frame uw_small (by unfold matrixBase;decide) (by unfold ds;decide)
  have ht2:=dot_high (a:=matrixBase) (b:=base) (c:=32768) (j:=j) (n:=j) h14.frame uw_small
    (by unfold matrixBase;decide) (by unfold base;decide)
  rw [firstBody,append,append,append,append,step_single,step_single I (.repeatK 202 6309 16096 Dual.z27)]
  refine ⟨h1.merge h25 (fun _ h => h.elim id (fun e => .inl (.inl e))),hp,
    (h25.frame _ (by decide) (by unfold PW sites;decide)).trans hs,
    (h25.frame _ (by decide) (by unfold PW sites;decide)).trans hd,?_⟩
  simpa only [ht1,ht2,Pi.zero_apply,zero_add,holdDot,topDot] using ht
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualTop
section SourceOrdinaryKSDualTopStep
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
theorem top_step (h:Regs s.M) (he:rd s.M 5303=toWord j) (hj:j < 65536)
    (hw:span s.M (ds+12*68096) 16096) (hv:span s.M base j) :
    let u:=step I Dual.z29 s
    Shift s.M u.M (frame (base+12*j) 1)∧rd u.M 5303=toWord (j+1)∧rd u.M 5304=rd s.M 5304 ∧
      Row u.M (base+12*j) (rawTop s.M j):=by
  obtain ⟨h1,hb,hs,hd,hc⟩:=firstBody_spec (I:=I) h he hj hw hv
  obtain ⟨h2,hi⟩:=inv_spec (I:=I) (regs h h1 uw_small) hs hd hj
  obtain ⟨h3,hp⟩:=move_spec (I:=I) (d:=5313) (a:=5309) h2.ok (by unfold tmp;decide)
  rw [h2.frame 5309 (by decide) (by unfold IW;decide),hb] at hp
  have h23:=h2.merge h3 (Y:=fun k => IW k∨k=5313) (fun _ h => h)
  rw [← h3.frame 6072 (by decide) (by decide)] at hi
  obtain ⟨h4,_,hr⟩:=emit_all (I:=I) (f:=true) h3.ok
    (acc_keep hc (fun _ _ _ => h23.frame _ (by lia) (by unfold IW;lia))) hi
    (by unfold base;exact Bounds.step (by decide)) (by unfold base;lia) hp
  have h13:=h1.merge h23 (Y:=fun k => UW k∨IW k∨k=5313) (fun _ h => h)
  have h13s : ∀ i,UW i∨IW i∨i=5313→small i:=by
    rintro i (hu|hu)
    · exact uw_small i hu
    unfold IW at hu;unfold small;lia
  have h14:=h13.merge h4 (Y:=frame (base+12*j) 1) (by
    rintro k (hk|hk)
    · exact .inl (h13s _ hk)
    unfold outputs at hk;unfold frame small;lia)
  have he':=(h4.frame 5303 (by decide) (by unfold outputs base;lia)).trans
    ((h13.frame 5303 (by decide) (by unfold UW dry PW BV sites IW;decide)).trans he)
  obtain ⟨h5,hj'⟩:=inc_spec (I:=I) (d:=5303) h4.ok (by unfold tmp;decide) he'
  have hc':packedRead (run I firstBody s).M (matrixBase+32768*j) j=cell s.M j j:=by
    unfold cell packedRead lane
    rw [high h1.frame uw_small _ (by unfold matrixBase;exact Bounds.offset (by decide))]
  rw [hc'] at hr
  rw [step_run,head_29,topBody,append,append,append,append]
  refine ⟨h14.merge h5 (by unfold frame small;intro;lia),hj',?_,?_⟩
  · rw [h5.frame 5304 (by decide) (by decide),h4.frame 5304 (by decide) (by unfold outputs base;lia),
      h13.frame 5304 (by decide) (by unfold UW dry PW sites BV IW;decide)]
  exact hr.move (fun _ ha _ => h5.frame _ (by unfold base at ha;lia) (by unfold base at ha;lia))
def trow (M:Mem) (i:Nat):=reg M (base+12*i)
def topResult (M N:Mem) (j:Nat) (k:Axis):H :=
   (holdDot M j k + ∑ i∈Finset.range j,trow N i k * cell M i j) * (cell M j j)⁻¹
def Top (M N:Mem) (n:Nat) :=
   ∀ j,j<n→Row N (base+12*j) (topResult M N j)
theorem row_self (hr:Row M addr p):Row M addr (reg M addr):=by
  intro k;exact read_elem (hr k).1
theorem top_span (ht:Top M N n):span N base n:=fun i h => row_self (ht i h)
theorem top_move {j:Nat} (hf : ∀ i,base≤ i→i<base+12*j→ rd O i=rd N i) :
    topResult M O j=topResult M N j:=by
  funext k
  unfold topResult
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  replace hi:=Finset.mem_range.mp hi
  rw [trow,reg,hf _ (by lia) (by lia)]
  rfl
theorem Top.move (hh:Top M N n) (hf : ∀ i,base≤ i→i<base+12*n→ rd O i=rd N i) :
    Top M O n:=by
  intro j hj
  rw [top_move (N:=N) (fun _ ha hb => hf _ ha (by lia))]
  exact (hh j hj).move (fun _ _ _ => hf _ (by lia) (by lia))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualTopStep
section SourceOrdinaryKSDualFirst
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def live:=frame base 65536
theorem live_safe : ∀ i,live i → ¬constReg i ∧ ¬protectedReg i :=
  frame_safe (by unfold base;decide)
theorem far (hf:Keep M N live) (hl:65536≤ i)
    (hu:i<base∨base+12*65536≤ i):rd N i=rd M i :=
  hf i (Nat.le_trans (by decide) hl) (by unfold live frame small;omega)
theorem hold_saved (hf:Keep M N live) (hj:j<65536) :
    holdDot N j=holdDot M j:=by
  unfold holdDot
  apply dot_move
  · intro i hi _
    exact far hf (by unfold ds at hi;exact Nat.le_trans (by decide) hi) (by unfold ds at hi;unfold base;exact .inr (Nat.le_trans (by decide) hi))
  · intro i hi
    exact far hf (by unfold matrixBase;exact Bounds.offset (by decide)) (by unfold matrixBase base;lia)
theorem reader_saved (hf:Keep M N live) (hi:i<84192) (hj:j<65536) :
    cell N i j=cell M i j:=by
  unfold cell packedRead lane
  rw [far hf (by unfold matrixBase;exact Bounds.offset (by decide)) (by unfold matrixBase base;lia)]
theorem hold_span (hf:Keep M N live) (hw:span M (ds+12*68096) 16096) :
    span N (ds+12*68096) 16096:=span_move hw
  (fun _ e _ => far hf (by unfold ds at e;exact Nat.le_trans (by decide) e) (by unfold ds at e;unfold base;exact .inr (Nat.le_trans (by decide) e)))
theorem raw_result (hf:Keep M N live) (hj:j<65536):rawTop N j=topResult M N j:=by
  funext k
  unfold rawTop topResult
  rw [hold_saved hf hj,reader_saved hf (Nat.lt_trans hj (by decide)) hj]
  congr 2
  unfold topDot dot
  apply Finset.sum_congr rfl
  intro i hi
  replace hi:=Finset.mem_range.mp hi
  rw [← reader_saved hf (by lia) hj]
  rfl
theorem Top.next (ht:Top M N j) (hf:Keep M N live) (hj:j<65536)
    (he:Keep N O (frame (base+12*j) 1)) (hr:Row O (base+12*j) (rawTop N j)):Top M O (j+1):=by
  have hpr (i:Nat) (h0:base≤ i) (hi:i<base+12*j):rd O i=rd N i :=
    he i (by unfold base at h0;exact Nat.le_trans (by decide) h0) (by unfold frame small;unfold base at hi h0 ⊢;omega)
  intro k hk
  by_cases he:k=j
  · subst k
    rw [top_move (M:=M) hpr,← raw_result hf hj]
    exact hr
  exact ht.move hpr k (by omega)
def first:=[const 5303 0] ++ [const 5304 base] ++ [.repeatK 201 6002 65536 Dual.z29]
theorem first_spec (h:Regs s.M) (hw:span s.M (ds+12*68096) 16096) :
    let u:=run I first s
    Shift s.M u.M live∧rd u.M 5303=toWord 65536∧rd u.M 5304=toWord base∧Top s.M u.M 65536:=by
  obtain ⟨h1,hv⟩:=set_spec (I:=I) (d:=5303) (n:=0) h.toGood (by unfold tmp;decide)
  obtain ⟨h2,hp⟩:=set_spec (I:=I) (d:=5304) (n:=base) h1.ok (by unfold tmp;decide)
  have h12:=h1.merge h2 (Y:=live) (by unfold live frame small;intro;lia)
  have hg:=h.via h12 (fun _ hw => (live_safe _ hw).1)
  let R:=fun n M => rd M 5303=toWord n∧rd M 5304=toWord base∧Top s.M M n
  have h0:R 0 (run I [const 5304 base] (run I [const 5303 0] s)).M :=
    ⟨(h2.frame _ (by decide) (by decide)).trans hv,hp,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have hmv (j:Nat) (M N:Mem) (hr:R j M) (hf:Tiny.Pres M N):R j N :=
    ⟨(hf _ (by decide)).trans hr.1,(hf _ (by decide)).trans hr.2.1,
      hr.2.2.move (fun _ hk _ => hf _ (by unfold base at hk;exact Nat.le_trans (by decide) hk))⟩
  obtain ⟨hh,he,hk,hr⟩:=collect (I:=I) (c:=201) hg (by decide) (by decide) (by decide)
    (le_refl 65536) (by decide) hg.dim live_safe Dual.z29 R h0 hmv (by
      rintro j u hj hu hf ⟨he,ht,hb⟩
      have hf':=h12.frame.add hf
      obtain ⟨ha,he',ht',hv⟩:=top_step (I:=I) hu he hj (hold_span hf' hw) (top_span hb)
      exact ⟨⟨ha.ok,ha.frame.simple (by unfold live frame small;intro;lia)⟩,he',ht'.trans ht,
        hb.next hf' hj ha.frame hv⟩)
  rw [first,append,append,step_single]
  exact ⟨⟨hh.ok,h12.frame.add hh.frame⟩,he,hk,hr⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualFirst
section SourceOrdinaryKSDualLower
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def lower0:=[op .sub 5303 5303 3006] ++ prep ++ strides 5313 5303 5212 5304 ++
    [cp 5309 5313] ++ many fetch 12
def lower1:=[plus 5308 5318 6040] ++ [op .sub 5321 6001 5303] ++ [op .sub 5321 5321 3006]
def lower2:=lower0 ++ lower1 ++ [.repeatK 202 5321 68096 Dual.z27] ++ many (emit false) 12
def tailDot (M:Mem) (j:Nat) :=
   dot M (matrixBase+32768*(j+1)) (base+12*(j+1)) 32768 j (68096-(j+1))
def lowReg (i:Nat):=small i∧i≠5304
def floorReg (i:Nat):=lowReg i∧i≠5303
theorem head_30:flat Dual.z30=lower2:=by rfl
theorem step0 (h:Regs s.M) (he:rd s.M 5303=toWord (j+1)) (hj:j<65536)
    (hb:rd s.M 5304=toWord base) (hr:Row s.M (base+12*j) p) :
    let u:=run I lower0 s
    Shift s.M u.M lowReg∧rd u.M 5303=toWord j∧rd u.M 5313=toWord (base+12*j) ∧
    rd u.M 5309=toWord (base+12*(j+1)) ∧
    rd u.M 5314=Tiny.shift j∧rd u.M 5318=toWord (matrixBase+32768*j+j/2)∧Acc u.M p:=by
  obtain ⟨h1,ha⟩:=sub_spec (I:=I) (d:=5303) (j:=1) (b:=3006)
      h.toGood (by unfold tmp;decide) he h.one (by lia) (by lia)
  rw [Nat.add_sub_cancel] at ha
  obtain ⟨h2,_,hs,hd,_⟩:=prep_spec (I:=I) (regs h h1 (by unfold small;intro;lia)) ha hj
  have hb':=(h2.frame 5304 (by decide) (by unfold PM BV clearSet;decide)).trans
    ((h1.frame 5304 (by decide) (by decide)).trans hb)
  have ha':=(h2.frame 5303 (by decide) (by unfold PM BV clearSet;decide)).trans ha
  obtain ⟨h3,hp⟩:=stride_spec (I:=I) (dst:=5313) (f:=12) (y:=5212)
    h2.ok (by unfold tmp;decide) ha' h2.ok.width hb' (by decide) (by decide)
  obtain ⟨h4,hv⟩:=move_spec (I:=I) (d:=5309) (a:=5313) h3.ok (by unfold tmp;decide)
  rw [hp] at hv
  have h12:=h1.merge h2 (Y:=lowReg) (by unfold lowReg small PM BV clearSet;intro;lia)
  have h34:=h3.merge h4 (Y:=fun i => i=5313∨i=5309) (fun _ h => h)
  have h14:=h12.merge h34 (Y:=lowReg) (by unfold lowReg small;rintro _ (h|rfl|rfl);exact h;all_goals decide)
  obtain ⟨h5,hv',hc⟩:=fetch_spec (I:=I) h4.ok hv (by unfold base;exact Bounds.step (by decide))
    (by unfold base;lia)
    (hr.move (fun _ ha _ => high h14.frame (fun _ h => h.1) _ (by unfold base at ha;lia)))
  have h35:=h34.merge h5 (Y:=fun i => i=5313∨FW 12 i) (by unfold FW;tauto)
  rw [lower0,append,append,append,append]
  refine ⟨h14.merge h5 (by unfold FW clearSet lowReg small;intro;lia),?_,?_,?_,?_,?_,hc⟩
  · exact (h35.frame _ (by decide) (by unfold FW clearSet;decide)).trans ha'
  · rw [h5.frame 5313 (by decide) (by unfold FW clearSet;decide),
      h4.frame 5313 (by decide) (by decide),hp]
  · rw [hv',show base+12*(j+1)=base+12*j+12 by lia]
  · exact (h35.frame _ (by decide) (by unfold FW clearSet;decide)).trans hs
  exact (h35.frame _ (by decide) (by unfold FW clearSet;decide)).trans hd
theorem step1 (h:Regs s.M) (he:rd s.M 5303=toWord j) (hj:j<65536)
    (hd:rd s.M 5318=toWord (matrixBase+32768*j+j/2)) :
    let u:=run I lower1 s
    Shift s.M u.M (fun k => k=5308∨k=5321) ∧
    rd u.M 5308=toWord (matrixBase+32768*(j+1)+j/2) ∧
    rd u.M 5321=toWord (68096-(j+1)):=by
  obtain ⟨h1,ha⟩:=plus_spec (I:=I) (d:=5308) h.toGood (by unfold tmp;decide) hd h.pitch
  have h1':=regs h h1 (by unfold small;intro;lia)
  obtain ⟨h2,hb⟩:=sub_spec (I:=I) (d:=5321) h1.ok (by unfold tmp;decide) h1'.goals
    ((h1.frame _ (by decide) (by decide)).trans he) (by decide) (by lia)
  obtain ⟨h3,hc⟩:=sub_spec (I:=I) (d:=5321) (j:=1) (b:=3006)
    h2.ok (by unfold tmp;decide) hb h2.ok.one (Bounds.diff (by decide)) (by lia)
  have h23:=h2.merge h3 (Y:=fun i => i=5321) (fun _ h => h.elim id id)
  rw [lower1,append,append]
  refine ⟨h1.merge h23 (fun _ h => h),?_,?_⟩
  · rw [h23.frame 5308 (by decide) (by decide),ha]
    congr 1;lia
  rw [hc,Nat.sub_sub]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualLower
section SourceOrdinaryKSDualDown
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def LW (j k:Nat):=lowReg k∨base+12*j≤k∧k<base+12*(j+1)
theorem lower_step (h:Regs s.M) (he:rd s.M 5303=toWord (j+1)) (hj:j<65536)
    (hb:rd s.M 5304=toWord base) (hr:Row s.M (base+12*j) p)
    (hv:span s.M base 68096) :
    let u:=step I Dual.z30 s
    Shift s.M u.M (LW j)∧rd u.M 5303=toWord j ∧
      Row u.M (base+12*j) (fun k => p k + tailDot s.M j k):=by
  obtain ⟨h1,hj',hp,ha,hs,hd,hc⟩:=step0 (I:=I) h he hj hb hr
  obtain ⟨h2,hm,hn⟩:=step1 (I:=I) (regs h h1 (fun _ h => h.1)) hj' hj hd
  have h12:=h1.merge h2 (Y:=lowReg) (by unfold lowReg small;rintro _ (h|rfl|rfl);exact h;all_goals decide)
  have h2':=regs h h12 (fun _ h => h.1)
  have hw:=span_shift (r:=j+1) (m:=68096-(j+1)) hv (by lia) h12.frame (fun _ h => h.1)
    (by unfold base;decide)
  obtain ⟨h3,_,hu⟩:=dot_loop (I:=I) h2' Dual.z27 head_27 (by decide) (by unfold PW sites;decide)
    h2'.pitch hn (Nat.sub_le 68096 (j+1)) (by decide) (by decide)
    (by intro i hi;unfold matrixBase; lia) hm
    ((h2.frame _ (by decide) (by decide)).trans hs)
    ((h2.frame _ (by decide) (by decide)).trans ha)
    (by unfold base;exact Bounds.step (by decide)) (by unfold base;lia) hw
    (acc_keep hc (fun _ _ _ => h2.frame _ (by lia) (by lia)))
  have ht1:=dot_high (a:=matrixBase+32768*(j+1)) (b:=base+12*(j+1)) (c:=32768) (j:=j)
      (n:=68096-(j+1)) h12.frame (fun _ h => h.1)
    (by unfold matrixBase;exact Bounds.step (by decide)) (by unfold base;exact Bounds.step (by decide))
  rw [ht1] at hu
  have h23:=h2.merge h3 (Y:=floorReg) (by unfold floorReg lowReg small PW sites;intro;lia)
  obtain ⟨h4,_,hw'⟩:=emit_all (I:=I) (f:=false) (x:=1) h3.ok hu
    (by rfl) (by unfold base;exact Bounds.step (by decide)) (by unfold base;lia)
    ((h3.frame _ (by decide) (by unfold PW sites;decide)).trans
      ((h2.frame _ (by decide) (by decide)).trans hp))
  have h13:=h1.merge h23 (Y:=lowReg) (fun _ h => h.elim id And.left)
  rw [step_run,head_30,lower2,append,append,append,step_single]
  refine ⟨h13.merge h4 (by unfold LW lowReg small outputs;intro;lia),?_,?_⟩
  · exact (h4.frame _ (by decide) (by unfold outputs base;lia)).trans
      ((h23.frame _ (by decide) (fun h => h.2 rfl)).trans hj')
  simpa only [tailDot,mul_one] using hw'
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualDown
section SourceOrdinaryKSDualSecond
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def lowerResult (M N:Mem) (j:Nat) (k:Axis):H:=trow M j k + tailDot N j k
structure Bottom (M N:Mem) (j:Nat):Prop where
  low:span N base 68096
  src : ∀ i,base≤ i→i<base+12*j→ rd N i=rd M i
  solved : ∀ i,j≤ i→i<65536→Row N (base+12*i) (lowerResult M N i)
theorem lower_move (hj:j<65536) (hf : ∀ i,base+12*(j+1)≤ i→i<base+12*68096→ rd O i=rd N i)
    (hl : ∀ i,65536≤ i→i<base→ rd O i=rd N i) :
    lowerResult M O j=lowerResult M N j:=by
  have hh:tailDot O j=tailDot N j:=by
    unfold tailDot
    apply dot_move
    · intro i hi hu
      exact hf i hi (by omega)
    intro i hi
    exact hl _ (by unfold matrixBase;lia) (by unfold matrixBase base;omega)
  unfold lowerResult
  rw [hh]
theorem Bottom.move (h:Bottom M N j) (hf:Tiny.Pres N O):Bottom M O j:=by
  have he (i:Nat) (hi:base≤ i):=hf i (by unfold base at hi;exact Nat.le_trans (by decide) hi)
  refine ⟨span_move h.low (fun _ hi _ => he _ hi),
    fun i hi hu => (he _ hi).trans (h.src i hi hu),?_⟩
  intro i hi hu
  rw [lower_move (M:=M) (N:=N) hu (fun _ h0 _ => he _ (by lia)) (fun _ hi _ => hf _ (Nat.le_trans (by decide) hi))]
  exact (h.solved _ hi hu).move (fun _ h _ => he _ (by lia))
theorem Bottom.next (h:Bottom M N (j+1)) (he:Keep N O (LW j)) (hj:j<65536)
    (hr:Row O (base+12*j) (fun k => trow M j k + tailDot N j k)):Bottom M O j:=by
  have hf (i:Nat) (hi:65536≤ i) (hl:i < base+12*j∨base+12*(j+1)≤ i) :=
    he i (Nat.le_trans (by decide) hi) (by unfold LW lowReg small;omega)
  have hb (i:Nat) (hi:base≤ i) (hl:i<base+12*j):rd O i=rd M i :=
    (hf _ (by unfold base at hi;exact Nat.le_trans (by decide) hi) (Or.inl hl)).trans (h.src _ hi (by omega))
  have hm (i:Nat) (hi:j≤ i) (hu:i<65536):lowerResult M O i=lowerResult M N i :=
    lower_move hu (fun k h0 _ => hf _ (by unfold base at h0;omega) (by omega))
      (fun _ h0 h1 => hf _ h0 (.inl (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))))
  refine ⟨?_,hb,?_⟩
  · intro i hi
    by_cases hij:i=j
    · subst i;exact row_self hr
    exact row_self ((h.low i hi).move (fun k hk hk' =>
      hf _ (by unfold base at hk;omega) (by omega)))
  intro i hi hu
  rw [hm i hi hu]
  by_cases hij:i=j
  · subst i;exact hr
  exact (h.solved i (by omega) hu).move (fun k hk hk' =>
    hf _ (by unfold base at hk;omega) (by omega))
def second:=Op.repeatK 201 6002 65536 Dual.z30
theorem second_spec (h:Regs s.M) (he:rd s.M 5303=toWord 65536)
    (hb:rd s.M 5304=toWord base) (hv:span s.M base 68096) :
    let u:=step I second s
    Shift s.M u.M live∧Bottom s.M u.M 0:=by
  let R:=fun n M => rd M 5303=toWord (65536-n)∧rd M 5304=toWord base∧Bottom s.M M (65536-n)
  have h0:R 0 s.M:=⟨he,hb,hv,fun _ _ _ => rfl,fun _ hi hu => by lia⟩
  have hmv (j:Nat) (M N:Mem) (hr:R j M) (hf:Tiny.Pres M N):R j N :=
    ⟨(hf _ (by decide)).trans hr.1,(hf _ (by decide)).trans hr.2.1,hr.2.2.move hf⟩
  obtain ⟨hh,_,_,hr⟩:=collect (I:=I) (c:=201) h (by decide) (by decide) (by decide)
    (le_refl 65536) (by decide) h.dim live_safe Dual.z30 R h0 hmv (by
      rintro n u hn hu _ ⟨he,ht,hb⟩
      let j:=65536-(n+1)
      have hj:j<65536:=by unfold j;lia
      rw [show 65536-n=j+1 by unfold j;lia] at he hb
      have hl:Row u.M (base+12*j) (trow s.M j) :=
        (hv j (Nat.lt_trans hj (by decide))).move (fun _ hi hu => hb.src _ (by lia) (by lia))
      obtain ⟨ha,he',hr⟩:=lower_step (I:=I) hu he hj ht hl hb.low
      refine ⟨⟨ha.ok,ha.frame.simple (by unfold live frame LW lowReg small;intro;lia)⟩,he',?_,hb.next ha.frame hj hr⟩
      exact (ha.frame 5304 (by decide) (by unfold LW lowReg base;lia)).trans ht)
  exact ⟨hh,hr⟩
def transpose:=first ++ [second]
theorem transpose_spec (h:Regs s.M) (hw:span s.M (ds+12*68096) 16096)
    (hb:span s.M (base+12*65536) 2560) :
    let u:=run I transpose s
    Shift s.M u.M live ∧ ∃ N:Mem,Top s.M N 65536∧Bottom N u.M 0 ∧
      Keep s.M N live∧Keep N u.M live:=by
  obtain ⟨h1,he,hv,ht⟩:=first_spec (I:=I) h hw
  have hspan:span (run I first s).M base 68096:=by
    intro i hi
    by_cases hj:i < 65536
    · exact top_span ht _ hj
    rw [show base+12*i=base+12*65536+12*(i-65536) by omega]
    exact span_move hb (fun k h _ => far h1.frame (by unfold base at h;exact Nat.le_trans (by decide) h) (.inr h)) _ (by omega)
  obtain ⟨h2,hr⟩:=second_spec (I:=I) (h.via h1 (fun k h => (live_safe k h).1)) he hv hspan
  rw [transpose,append,step_single]
  exact ⟨⟨h2.ok,h1.frame.add h2.frame⟩,_,ht,hr,h1.frame,h2.frame⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualSecond
section SourceOrdinaryKSDualEquations
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def upper (M:Mem) (i j:Nat):=if i≤j then cell M i j else 0
def lower (M:Mem) (i j:Nat):=if i=j then (1:H) else if j < i then cell M i j else 0
def weights (M:Mem) (i:Nat):=reg M (ds+12*(68096+i))
theorem double (x:H):x+x=0:=by
  apply embed.injective
  rw [map_add,map_zero]
  exact Quad.Tasks.OuterSetup.Geometry.EC.twice _
theorem split_range (f:Nat→H) (h:j<n) :
    ∑ i∈Finset.range n,f i=(∑ i∈Finset.range j,f i) + f j +
       ∑ i∈Finset.range (n-(j+1)),f (j+1+i):=by
  have he:=Finset.sum_range_add f (j+1) (n-(j+1))
  rw [Nat.add_sub_of_le h,Finset.sum_range_succ] at he
  exact he
theorem held_form (M:Mem) (j:Nat) (r:Axis) :
    holdDot M j r = ∑ i∈Finset.range 16096,weights M i r * cell M (68096+i) j:=by
  unfold holdDot dot
  apply Finset.sum_congr rfl
  intro i _
  unfold weights cell
  rw [show ds+12*(68096+i)=ds+12*68096+12*i by lia,
      show matrixBase+32768*(68096+i)=matrixBase+32768*68096+32768*i by lia]
theorem Top.equation (ht:Top M N 65536) (hj:j<65536)
    (hd:cell M j j≠0) (r:Axis) :
    ∑ i∈Finset.range 65536,trow N i r * upper M i j =
      ∑ i∈Finset.range 16096,weights M i r * cell M (68096+i) j:=by
  let f:=fun i => trow N i r * upper M i j
  have hl : ∑ i∈Finset.range j,f i = ∑ i∈Finset.range j,trow N i r * cell M i j:=by
    apply Finset.sum_congr rfl
    intro i hi
    have hi':=Finset.mem_range.mp hi
    simp only [f,upper,ite_eq_left hi'.le]
  have hr : ∑ i∈Finset.range (65536-(j+1)),f (j+1+i)=0:=by
    apply Finset.sum_eq_zero
    intro i _
    simp only [f,upper,ite_eq_right (show ¬(j+1+i≤j) by lia),mul_zero]
  have hc:trow N j r=topResult M N j r:=elem_eq (ht j hj r)
  rw [← held_form]
  change (∑ i∈Finset.range 65536,f i)=_
  rw [split_range f hj,hl,hr,add_zero]
  have hh:f j=topResult M N j r * cell M j j:=by
    dsimp only [f]
    rw [hc,upper,ite_eq_left (Nat.le_refl _)]
  rw [hh,topResult,mul_assoc,inv_mul_cancel₀ hd,mul_one,add_left_comm,double,add_zero]
theorem Bottom.equation (ht:Bottom M N 0) (hf:Keep O N live) (hj:j<65536) (r:Axis) :
    ∑ i∈Finset.range 68096,trow N i r * lower O i j=trow M j r:=by
  let f:=fun i => trow N i r * lower O i j
  have hl : ∑ i∈Finset.range j,f i=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    have hi':=Finset.mem_range.mp hi
    simp only [f,lower,ite_eq_right hi'.ne,ite_eq_right (not_lt_of_ge hi'.le),mul_zero]
  have hr : ∑ i∈Finset.range (68096-(j+1)),f (j+1+i)=tailDot N j r:=by
    unfold tailDot dot
    apply Finset.sum_congr rfl
    intro i hi
    replace hi:=Finset.mem_range.mp hi
    dsimp only [f]
    rw [lower,ite_eq_right (show j+1+i≠j by lia),ite_eq_left (show j<j+1+i by lia),
        ← reader_saved hf (by lia) hj]
    unfold trow cell
    rw [show base+12*(j+1+i)=base+12*(j+1)+12*i by lia,
      show matrixBase+32768*(j+1+i)=matrixBase+32768*(j+1)+32768*i by lia]
  have hc:trow N j r=lowerResult M N j r:=elem_eq (ht.solved j (Nat.zero_le _) hj r)
  have hh:f j=lowerResult M N j r:=by dsimp only [f];rw [hc,lower,ite_eq_left rfl,mul_one]
  change (∑ i∈Finset.range 68096,f i)=_
  rw [split_range f (show j<68096 by lia),hl,hr,hh,zero_add,lowerResult,add_assoc,double,add_zero]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualEquations
section SourceHybridDecoderSpare
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Spare
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 640000
set_option maxRecDepth 6200
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
def mark:=Op.seq (.seq (.block [.op .add 6052 6004 6049]) (.load 6052 6052))
    (.block [.op .ltu 6018 6052 6003,.op .eq 6018 6018 3015])
def extra (i:Nat):=256≤ i∧i≠5003∧i≠6052∧i≠6018
def out (i:Nat):=extra i∧i≠6048∧i≠6049∧i≠6047
def Frame (M N:Mem) := ∀ i,out i→ rd N i=rd M i
theorem Frame.trans (h:Frame M N) (k:Frame N P):Frame M P :=
  fun i hi => (k i hi).trans (h i hi)
def isSpare (M:Mem) (j:Nat) := ¬ (Scan.Index M j < toWord 68090)
instance (M:Mem) (j:Nat):Decidable (isSpare M j):=by unfold isSpare;infer_instance
structure Data (M:Mem) (c d:Nat):Prop where
  state:State M 2
  ids:rd M 6004=toWord 9672065024
  bound:rd M 6003=toWord 68090
  stride:rd M 6040=toWord 32768
  first : ∀ r,c≤r→ r < d → ¬ isSpare M r
  here:isSpare M d
theorem Data.move (h:Data M c d) (hv:Ready N) (hf:Frame M N):Data N c d:=by
  have he (r:Nat):isSpare N r↔isSpare M r:=by
    unfold isSpare Scan.Index;rw [hf _ (by unfold Scan.idAddr out extra;lia)]
  refine ⟨⟨hv,(hf _ (by unfold out extra;decide)).trans h.state.on,
    (hf _ (by unfold out extra;decide)).trans h.state.off,
    (hf _ (by unfold out extra;decide)).trans h.state.phase,
    fun i hi => (hf _ (by unfold out extra;lia)).trans (h.state.constants i hi)⟩,
    (hf _ (by unfold out extra;decide)).trans h.ids,
    (hf _ (by unfold out extra;decide)).trans h.bound,
    (hf _ (by unfold out extra;decide)).trans h.stride,
    fun r hr hu => fun hx => h.first r hr hu ((he r).mp hx),(he d).mpr h.here⟩
theorem mark_ok (I:Array Word) (h:Data s.M c d)
    (ha:rd s.M 6049=toWord j) (hj:j < 68096) :
    let x:=semXIR I mark.ir s
    Ready x.M∧(∀ i,extra i→ rd x.M i=rd s.M i) ∧
    rd x.M 6018=if isSpare s.M j then 1 else 0:=by
  have hs:=h.state.ready.size
  have hw:WF mark.ir:=by simp +decide [WF,mark,Op.ir]
  have hf (i:Nat) (hi:extra i):rd (semXIR I mark.ir s).M i=rd s.M i:=by
    simp only [mark,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm hi.2.2.1),
      rd_set_ne (Ne.symm hi.2.2.2)]
  refine ⟨h.state.ready.move (inv_sem I hw h.state.ready.inv) (size_sem ..)
    (fun i hi => hf i (by unfold Tiny.frozen at hi;unfold extra;lia)),hf,?_⟩
  have hl:(XOp.add.eval (toWord 9672065024) (toWord j)).toNat=Scan.idAddr j:=by
    change (toWord 9672065024 + toWord j).toNat=_
    rw [toWord_add,toNat_toWord (by lia)];rfl
  simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [mark,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.ids,h.bound,
      ha,hl,h.state.ready.zero]
  rw [rd_set_ne (by unfold Scan.idAddr;exact Bounds.before (by decide):6052≠Scan.idAddr j)]
  change XOp.eq.eval (XOp.ltu.eval (Scan.Index s.M j) (toWord 68090)) 0=_
  unfold isSpare
  by_cases hx:Scan.Index s.M j < toWord 68090 <;> simp [XOp.eval,hx]
end Lvm6.Hybrid.Decoder.Walk.Dense.Spare
end SourceHybridDecoderSpare
section SourceHybridDecoderSparePoint
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Spare
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
def amt (d j:Nat):=if d < j then 0 else 68096-j
structure Cursor (M:Mem) (c d j:Nat):Prop where
  data:Data M c d
  ptr:rd M 6047=toWord (Scan.cell (min d j) c)
  idx:rd M 6049=toWord (min d j)
  span:rd M 6048=toWord (amt d j)
  lower:c≤j
  high:d < 68096
theorem Cursor.move (h:Cursor M c d j) (hv:Ready N)
    (hf : ∀ i,extra i→ rd N i=rd M i):Cursor N c d j :=
  ⟨h.data.move hv (fun i hi => hf i hi.1),(hf _ (by unfold extra;decide)).trans h.ptr,
    (hf _ (by unfold extra;decide)).trans h.idx,(hf _ (by unfold extra;decide)).trans h.span,h.lower,h.high⟩
theorem done (I:Array Word) (h:Cursor s.M c d j) (hj:j=d) :
    let x:=semXIR I Solve.z86.ir s
    Cursor x.M c d (j+1)∧Frame s.M x.M:=by
  subst j
  have hs:=h.data.state.ready.size
  have hv:Ready (semXIR I Solve.z86.ir s).M:=by
    rw [Solve.z86,Op.ir,semXIR]
    exact h.data.state.ready.block (by simp +decide [Tiny.frozen,Prim.dst])
  have hf (a:Nat) (ha:a≠6048):rd (semXIR I Solve.z86.ir s).M a=rd s.M a:=by
    rw [Solve.z86,Op.ir,semXIR];exact rd_set_ne (Ne.symm ha)
  have hw:Frame s.M (semXIR I Solve.z86.ir s).M:=fun i hi => hf i hi.2.1
  refine ⟨⟨h.data.move hv hw,?_,?_,?_,h.lower.trans (Nat.le_add_right _ _),h.high⟩,hw⟩
  · rw [hf _ (by decide),h.ptr,min_self,min_eq_left (Nat.le_add_right _ _)]
  · rw [hf _ (by decide),h.idx,min_self,min_eq_left (Nat.le_add_right _ _)]
  · simp (disch:=omega) only [Solve.z86,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,amt,
      ite_eq_left (show d < d+1 by lia)]
    rfl
theorem skip (I:Array Word) (h:Cursor s.M c d j) (hj:j < d) :
    let x:=semXIR I Solve.z87.ir s
    Cursor x.M c d (j+1)∧Frame s.M x.M:=by
  have hs:=h.data.state.ready.size
  have hd:=h.high
  have hv:Ready (semXIR I Solve.z87.ir s).M:=by
    rw [Solve.z87,Op.ir,semXIR]
    exact h.data.state.ready.block (by simp +decide [Tiny.frozen,Prim.dst])
  have hf:Frame s.M (semXIR I Solve.z87.ir s).M:=by
    intro i hi
    simp only [Solve.z87,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm hi.2.1),
      rd_set_ne (Ne.symm hi.2.2.1),rd_set_ne (Ne.symm hi.2.2.2)]
  refine ⟨⟨h.data.move hv hf,?_,?_,?_,h.lower.trans (Nat.le_add_right _ _),hd⟩,hf⟩
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [Solve.z87,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,
      h.idx,h.span,h.data.state.ready.one,min_eq_right hj.le,
      min_eq_right (show j+1≤d by lia),amt,ite_eq_right (show ¬d < j by lia),
      ite_eq_right (show ¬d < j+1 by lia)]
  · exact Scan.nextCell (h.ptr.trans (congrArg (fun i => toWord (Scan.cell i c)) (min_eq_right hj.le)))
      h.data.stride
  · exact toWord_add j 1
  · change XOp.sub.eval (toWord (68096-j)) (toWord 1)=_
    rw [sub_toWord (Bounds.diff (by decide)) (by lia),Nat.sub_sub]
end Lvm6.Hybrid.Decoder.Walk.Dense.Spare
end SourceHybridDecoderSparePoint
section SourceHybridDecoderSpareScan
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Spare
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 680000
set_option maxRecDepth 6100
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
theorem nonzero (h:j≤d) (hu:d < 68096):toWord (amt d j)≠0:=by
  rw [amt,ite_eq_right (by omega)]
  intro hh
  have he:=congrArg BitVec.toNat hh
  rw [toNat_toWord (Bounds.diff (by decide))] at he
  change 68096-j=0 at he
  omega
theorem once (I:Array Word) (h:Cursor s.M c d j) :
    let y:=semXIR I Solve.z89.ir s
    Cursor y.M c d (j+1)∧Frame s.M y.M:=by
  have hv:semXIR I Solve.z89.ir s =
      if rd s.M 6048=0 then s
      else semXIR I (.ite 6018 Solve.z86.ir Solve.z87.ir) (semXIR I mark.ir s):=by
    rw [Solve.z89,Op.ir,semXIR,Scan.ok I _ h.data.state.ready.zero]
    simp only [Solve.z88,mark,Op.ir,semXIR_seq]
  rw [hv,h.span]
  by_cases hh:d < j
  · have he:toWord (amt d j)=0:=by rw [amt,ite_eq_left hh];rfl
    rw [ite_eq_left he]
    refine ⟨⟨h.data,?_,?_,?_,h.lower.trans (Nat.le_add_right _ _),h.high⟩,fun _ _ => rfl⟩
    · rw [h.ptr,min_eq_left hh.le,min_eq_left (by omega)]
    · rw [h.idx,min_eq_left hh.le,min_eq_left (by omega)]
    rw [h.span,amt,amt,ite_eq_left hh,ite_eq_left (Nat.lt_of_lt_of_le hh (Nat.le_add_right _ _))]
  have hl:j≤d:=by omega
  obtain ⟨hr,hf,hv'⟩:=mark_ok I h.data (h.idx.trans (congrArg toWord (min_eq_right hl)))
    (lt_of_le_of_lt hl h.high)
  have hx:=h.move hr hf
  have hf':Frame s.M (semXIR I mark.ir s).M:=fun a ha => hf a ha.1
  rw [ite_eq_right (nonzero hl h.high),semXIR,hv']
  by_cases hj:j=d
  · subst j
    rw [ite_eq_left h.data.here,ite_eq_right (by decide)]
    exact ⟨(done I hx rfl).1,hf'.trans (done I hx rfl).2⟩
  have hk:j < d:=by omega
  rw [ite_eq_right (h.data.first _ h.lower hk),ite_eq_left rfl]
  exact ⟨(skip I hx hk).1,hf'.trans (skip I hx hk).2⟩
structure Seen (M N:Mem) (c d j:Nat):Prop where
  cursor:Cursor N c d j
  frame:Frame M N
theorem Seen.extra (h:Seen M N c d j) (hi:Inv P) (hs:P.size=N.size)
    (hf : ∀ i,256≤ i→ rd P i=rd N i):Seen M P c d j :=
  ⟨h.cursor.move (h.cursor.data.state.ready.move hi hs (fun i he => hf _ (by unfold Tiny.frozen at he;lia)))
    (fun i he => hf _ he.1),h.frame.trans (fun i he => hf _ he.1.1)⟩
def count (j:Nat):=min (68096-j) 4096
def batch:=Op.repeatK 201 6048 4096 Solve.z89
theorem scan (I:Array Word) (h:Cursor s.M c d j) (hj:j≤d) :
    Seen s.M (semXIR I batch.ir s).M c d (j+count j):=by
  have hi:=h.data.state.ready.inv
  apply count_limit I Solve.z89.ir (fun a t => Seen s.M t.M c d (j+a)) s hi
    (by decide) (by decide) (by decide) (by decide)
    (by rw [h.span,amt,ite_eq_right (show ¬ d < j by omega)]:rd s.M 6048=toWord (68096-j))
    (Bounds.diff (by decide)) (by decide)
  · have h0:Seen s.M s.M c d j:=⟨h,fun _ _ => rfl⟩
    exact h0.extra (inv_entryK hi (by decide)) (size_entryK ..)
      (fun i hi => entryK_frame _ (Bounds.apart hi) (by unfold cTmp;exact Bounds.apart hi))
  · intro a t ha ht
    obtain ⟨hx,hf⟩:=once I ht.cursor
    have hw:Seen s.M (semXIR I Solve.z89.ir t).M c d (j+a+1):=⟨hx,ht.frame.trans hf⟩
    exact hw.extra (inv_decS hx.data.state.ready.inv (by decide)) (size_decS ..)
      (fun i hi => rd_decS (Bounds.apart hi) _)
end Lvm6.Hybrid.Decoder.Walk.Dense.Spare
end SourceHybridDecoderSpareScan
section SourceHybridDecoderSpareFinish
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Spare
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 800000
set_option maxRecDepth 5800
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
def steps (j d:Nat):=(d-j)/4096+1
structure Found (M N:Mem) (c d:Nat):Prop where
  data:Data N c d
  ptr:rd N 6047=toWord (Scan.cell d c)
  idx:rd N 6049=toWord d
  frame:Frame M N
theorem finish {j:Nat} {s:St} (I:Array Word) (h:Cursor s.M c d j) (hj:j≤d) :
    ∃ t:St,Found s.M t.M c d ∧
      Scan.turns I (steps j d) s=decS 200 (semXIR I Solve.z92.ir t):=by
  obtain ⟨x,hx,hf,he⟩:=phase2 I s h.data.state
  have hx':=h.move hx.ready (fun i hi => hf _ hi.2.1)
  let y:=semXIR I batch.ir x
  obtain ⟨hy,hxy⟩:=scan I hx' hj
  change Cursor y.M c d (j+count j) at hy
  have hsy:Frame s.M y.M:=fun i hi => (hxy _ hi).trans (hf _ hi.1.2.1)
  have hm:=h.high
  have hh:semXIR I Solve.z93.ir x =
      semXIR I (.ite 6048 Solve.z5.ir Solve.z92.ir) y:=by
    rw [Solve.z93,Op.ir,semXIR_seq];rfl
  rw [semXIR,hy.span] at hh
  by_cases hd:d < j+count j
  · have heq:toWord (amt d (j+count j))=0:=by rw [amt,ite_eq_left hd];rfl
    rw [ite_eq_left heq] at hh
    have hs:steps j d=1:=by unfold steps;unfold count at hd;lia
    refine ⟨y,⟨hy.data,?_,?_,hsy⟩,?_⟩
    · rw [hy.ptr,min_eq_left hd.le]
    · rw [hy.idx,min_eq_left hd.le]
    rw [hs,Scan.turns,iterL,iterL,he,hh]
  have hn:j+count j≤d:=by lia
  have hup:j < j+count j:=by unfold count;lia
  have hs:steps j d=steps (j+count j) d + 1:=by unfold steps;unfold count at *;lia
  let z:=decS 200 y
  have hv:Seen s.M z.M c d (j+count j):=(Seen.mk hy hsy).extra
    (inv_decS hy.data.state.ready.inv (by decide)) (size_decS ..)
      (fun i hi => rd_decS (Bounds.apart hi) _)
  obtain ⟨t,ht,he'⟩:=finish I hv.cursor hn
  refine ⟨t,⟨ht.data,ht.ptr,ht.idx,hv.frame.trans ht.frame⟩,?_⟩
  rw [ite_eq_right (nonzero hn hm),Scan.ok I _ hy.data.state.ready.zero] at hh
  rw [hs,Scan.turns,iterL,he,hh];exact he'
termination_by d-j
decreasing_by omega
theorem steps_le (hj:j≤d) (hd:d < 68096):steps j d≤Scan.steps j:=by
  unfold steps Scan.steps;omega
end Lvm6.Hybrid.Decoder.Walk.Dense.Spare
end SourceHybridDecoderSpareFinish
section SourceHybridDecoderInstall
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Spare
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 630000
set_option maxRecDepth 5200
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
def slot (n:Nat):=9672196096+n
def first:=Op.seq (.block [.op .add 6052 6005 6006,.op .add 6053 6004 6049]) (.load 6053 6053)
def second:=Op.block [.op .add 6006 6006 3006,.op .shl 6052 3006 6043]
def plant:=Op.seq first (.seq (.store 6052 6053) (.seq second (.store 6047 6052)))
theorem split_plant (I:Array Word) (s:St) :
    semXIR I Solve.z91.ir s=semXIR I Solve.z83.ir (semXIR I plant.ir s):=by
  simp only [Solve.z91,Solve.z83,plant,first,second,Op.ir,semXIR_seq]
theorem first_ok (I:Array Word) (h:Data s.M c d) (hd:d < 68096)
    (hi:rd s.M 6049=toWord d) (hn:rd s.M 6006=toWord n)
    (hf:rd s.M 6005=toWord 9672196096) :
    let x:=semXIR I first.ir s
    Ready x.M∧rd x.M 6052=toWord (slot n)∧rd x.M 6053=Scan.Index s.M d ∧
      ∀ a,a≠6052→a≠6053→ rd x.M a=rd s.M a:=by
  have hs:=h.state.ready.size
  have hg (a:Nat) (ha:a≠6052) (hb:a≠6053) :
      rd (semXIR I first.ir s).M a=rd s.M a:=by
    simp only [first,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm ha),rd_set_ne (Ne.symm hb)]
  refine ⟨h.state.ready.move (inv_sem I (by simp +decide [first,Op.ir,WF]) h.state.ready.inv)
    (size_sem ..) (fun i hi => hg _ (by unfold Tiny.frozen at hi;lia) (by unfold Tiny.frozen at hi;lia)),?_,?_,hg⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [first,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hf,hn]
    exact toWord_add _ _
  · have hl:(XOp.add.eval (toWord 9672065024) (toWord d)).toNat=Scan.idAddr d:=by
      change (toWord 9672065024 + toWord d).toNat=_
      rw [toWord_add,toNat_toWord (by lia)];rfl
    simp (disch:=first | decide | ((try simp only [size_set]);(try unfold Scan.idAddr);omega)) only
      [first,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hi,h.ids,hl]
    rfl
theorem second_ok (I:Array Word) (h:Ready s.M)
    (hj:rd s.M 6043=Tiny.shift j) (hn:rd s.M 6006=toWord n) :
    let x:=semXIR I second.ir s
    Ready x.M∧rd x.M 6052=high j 1∧rd x.M 6006=toWord (n+1) ∧
      ∀ a,a≠6052→a≠6006→ rd x.M a=rd s.M a:=by
  have hs:=h.size
  have hr:Ready (semXIR I second.ir s).M:=by
    rw [second,Op.ir,semXIR]
    exact h.block (by simp +decide [Prim.dst,Tiny.frozen])
  refine ⟨hr,?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [second,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.one,hj,high]
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [second,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.one,hn]
    exact toWord_add n 1
  · intro a ha hb
    simp only [second,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm ha),rd_set_ne (Ne.symm hb)]
end Lvm6.Hybrid.Decoder.Walk.Dense.Spare
end SourceHybridDecoderInstall
section SourceHybridDecoderPlant
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Spare
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 660000
set_option maxRecDepth 5500
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
structure Installed (M N:Mem) (c d n:Nat):Prop where
  ready:Ready N
  recorded:rd N (slot n)=Scan.Index M d
  added:rd N 6006=toWord (n+1)
  basic:rd N (Scan.cell d c)=high c 1
  keep : ∀ i,256≤ i→i≠6052→i≠6053→i≠6006 →
    i≠slot n→i≠Scan.cell d c→ rd N i=rd M i
theorem plant_ok (I:Array Word) (h:Data s.M c d) (hd:d < 68096) (hc:c < 65536)
    (hi:rd s.M 6049=toWord d) (hn:rd s.M 6006=toWord n)
    (hf:rd s.M 6005=toWord 9672196096) (hn':n < 6)
    (hp:rd s.M 6047=toWord (Scan.cell d c)) (hj:rd s.M 6043=Tiny.shift c) :
    Installed s.M (semXIR I plant.ir s).M c d n:=by
  let x:=semXIR I first.ir s
  let y:St:=⟨storeM x.M 6052 6053,x.o⟩
  let z:=semXIR I second.ir y
  obtain ⟨hx,h1,h2,h3⟩:=first_ok I h hd hi hn hf
  change Ready x.M at hx
  obtain ⟨hy,h4,h5⟩:=Tiny.write hx (by decide) (by decide:256≤6053) h1
    (by unfold slot;exact Bounds.step (by decide)) (by unfold slot;lia)
  change Ready y.M at hy
  have hm (i:Nat) (hl:256≤ i) (hu:i < 65536) (h1:i≠6052) (h2:i≠6053) :
      rd y.M i=rd s.M i :=
    (h5 i hl (by unfold slot;lia)).trans (h3 i h1 h2)
  obtain ⟨hz,h6,h7,h8⟩:=second_ok I hy
    ((hm 6043 (by decide) (by decide) (by decide) (by decide)).trans hj)
    ((hm 6006 (by decide) (by decide) (by decide) (by decide)).trans hn)
  change Ready z.M at hz
  obtain ⟨ht,h9,h10⟩:=Tiny.write hz (by decide) (by decide:256≤6052)
    ((h8 6047 (by decide) (by decide)).trans
      ((hm 6047 (by decide) (by decide) (by decide) (by decide)).trans hp))
    (by unfold Scan.cell matrixBase;exact Bounds.offset (by decide)) (by unfold Scan.cell matrixBase;lia)
  have he:(semXIR I plant.ir s).M=storeM z.M 6047 6052:=by
    simp only [plant,Op.ir,semXIR_seq,x,y,z,semXIR]
  rw [he]
  refine ⟨ht,?_,(h10 6006 (by decide) (by unfold Scan.cell matrixBase;lia)).trans h7,h9.trans h6,?_⟩
  · exact (h10 (slot n) (by unfold slot;exact Bounds.step (by decide)) (by unfold slot Scan.cell matrixBase;lia)).trans
      ((h8 (slot n) (by unfold slot;exact Bounds.after (by decide)) (by unfold slot;exact Bounds.after (by decide))).trans (h4.trans h2))
  intro i hi h52 h53 h06 ha hb
  exact (h10 i hi hb).trans ((h8 i h52 h06).trans ((h5 i hi ha).trans (h3 i h52 h53)))
end Lvm6.Hybrid.Decoder.Walk.Dense.Spare
end SourceHybridDecoderPlant
section SourceHybridDecoderBasic
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Spare
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 660000
set_option maxRecDepth 5500
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
theorem Installed.labels (h:Installed M N c d n) (hc:c < 65536) (hd:d < 68096) (i:Nat) (hi:i < 68096) :
    Scan.Index N i=Scan.Index M i :=
  h.keep _ (by unfold Scan.idAddr;exact Bounds.step (by decide)) (by unfold Scan.idAddr;exact Bounds.after (by decide)) (by unfold Scan.idAddr;exact Bounds.after (by decide))
    (by unfold Scan.idAddr;exact Bounds.after (by decide)) (by unfold Scan.idAddr slot;lia)
    (by unfold Scan.cell Scan.idAddr matrixBase;lia)
theorem Installed.memory (h:Installed M N c d n) (hc:c < 65536) (hd:d < 68096) (i j:Nat)
    (hi:i < 68096) (hj:j < 65536) (hz : ∀ j,j < 65536→Scan.scalar M d j=0) :
    Scan.scalar N i j =
      if i=d then (if j=c then 1 else 0) else Scan.scalar M i j:=by
  unfold Scan.scalar
  rw [lane_rd,lane_rd]
  by_cases he:i=d∧j/2=c/2
  · obtain ⟨rfl,hj'⟩:=he
    rw [ite_eq_left rfl,hj']
    change read j (rd N (Scan.cell i c))=_
    rw [h.basic,half_high' (by decide)]
    split_ifs <;> first | rfl | omega
  have hw:=h.keep (Scan.cell i j) (by unfold Scan.cell matrixBase;exact Bounds.offset (by decide))
    (by unfold Scan.cell matrixBase;omega) (by unfold Scan.cell matrixBase;omega)
    (by unfold Scan.cell matrixBase;omega) (by unfold Scan.cell matrixBase slot;omega)
    (by unfold Scan.cell;omega)
  unfold Scan.cell at hw
  rw [hw]
  split
  · rename_i ei
    subst i
    rw [ite_eq_right (by omega:j≠c)]
    exact hz j hj
  rfl
theorem branch_eq (I:Array Word) (u:St) (he:rd u.M 6018=0) :
    semXIR I (.ite 6018 Solve.z90.ir Solve.z91.ir) u=semXIR I Solve.z91.ir u:=by
  rw [semXIR,he,ite_eq_left rfl]
theorem invoke (I:Array Word) (hd:d < 68096)
    (hi:rd s.M 6049=toWord d) (h1:rd s.M 6001=toWord 68096) (h:Ready s.M) :
    let u:=semXIR I (.blk [.op .eq 6018 6049 6001]) s
    Ready u.M∧(∀ i,i≠6018→ rd u.M i=rd s.M i) ∧
      semXIR I Solve.z92.ir s=semXIR I Solve.z91.ir u:=by
  let u:=semXIR I (.blk [.op .eq 6018 6049 6001]) s
  have hs:=h.size
  have hv:Ready u.M:=by unfold u;rw [semXIR];exact h.block (by simp +decide [Tiny.frozen,Prim.dst])
  have hm:toWord d≠toWord 68096:=by
    intro he
    have hw:=congrArg BitVec.toNat he
    rw [toNat_toWord (Nat.lt_trans hd (by decide)),toNat_toWord (by decide)] at hw
    lia
  have he:rd u.M 6018=0:=by
    simp (disch:=refine Bounds.below hs ?_;decide) only [u,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,hi,h1,XOp.eval,ite_eq_right hm]
  refine ⟨hv,?_,?_⟩
  · intro i hi
    rw [semXIR];exact rd_set_ne (Ne.symm hi)
  · rw [Solve.z92,Op.ir,semXIR_seq]
    exact branch_eq I u he
end Lvm6.Hybrid.Decoder.Walk.Dense.Spare
end SourceHybridDecoderBasic
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
def holds (i:Nat):=protectedReg i∨i=6011∨i=6012∨i=6010∨i=6041∨i=6080∨i=6085
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
section SourceHybridDecoderDecision
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 630000
set_option maxRecDepth 5300
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
structure Pilot (M:Mem) (c:Nat):Prop where
  ready:Ready M
  on:rd M 6011=1
  off:rd M 6012=0
  constants : ∀ i,i < 5→ rd M (5200+i)=toWord i
  col:rd M 6041=toWord c
  base:rd M 6000=toWord matrixBase
  ids:rd M 6004=toWord 9672065024
  diag:Diag M c
  n:rd M 6001=toWord 68096
  real:rd M 6003=toWord 68090
  dummies:rd M 6005=toWord 9672196096
  half:rd M 5232=toWord 32
def protectedReg (i:Nat):=256≤ i∧i < 65536∧(i=6011∨i=6012 ∨
  5200≤ i∧i < 5205∨i=6041∨i=6000∨i=6004∨i=6046∨i=6043∨i=5263 ∨
  i=6080∨i=6033∨i=6040∨i=6001∨i=6003∨i=6005∨i=5232)
def guard (i:Nat):=Tiny.away i∧i≠6057∧i≠6048∧i≠5151∧i≠5003
def stable (i:Nat):=Spare.out i∧i≠5150∧Scan.Safe i
def fixed (a:Nat):=Keep a∧guard a∧untouched a
theorem preservedRegs (hi:protectedReg i∨Control.holds i) :
    (stable i∧fixed i∧i<65536)∧i≠6053∧i≠6006:=by
  have small:256≤ i∧i<65536∧(i<6060∨6073 < i):=by
    unfold protectedReg Control.holds Control.protectedReg at hi;omega
  have away:Tiny.away i:=⟨small.1,small.2.2.imp_right Or.inl⟩
  have ne (j:Nat) (hj:¬(protectedReg j∨Control.holds j)):i≠j:=fun e => hj (e ▸ hi)
  unfold stable Spare.out Spare.extra Scan.Safe Scan.Free fixed Keep
    Swap.Safe Swap.untouched Swap.safe Swap.lowSafe clean openAfter openCell
    Power.safe guard untouched
  split_ands <;> first | exact away.2 | exact small.1 | exact small.2.1 |
    exact ne _ (by unfold protectedReg Control.holds Control.protectedReg;decide)
theorem stableReg (hi:protectedReg i):stable i:=(preservedRegs (.inl hi)).1.1
theorem fixedReg (hi:protectedReg i):fixed i:=(preservedRegs (.inl hi)).1.2.1
theorem installedReg (h:Spare.Installed M N c d n) (hi:protectedReg i∨Control.holds i) :
    rd N i=rd M i:=by
  obtain ⟨⟨hs,_,hl⟩,hx,hy⟩:=preservedRegs hi
  exact h.keep _ hs.1.1.1 hs.1.1.2.2.1 hx hy
    (Nat.ne_of_lt (Nat.lt_of_lt_of_le hl (by unfold Spare.slot;exact Bounds.step (by decide))))
    (Nat.ne_of_lt (Nat.lt_of_lt_of_le hl (by unfold Scan.cell matrixBase;exact Bounds.offset (by decide))))
theorem Pilot.copy (h:Pilot M c) (hv:Ready N)
    (hf : ∀ i,protectedReg i→ rd N i=rd M i):Pilot N c:=by
  refine ⟨hv,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals try intro i hi
  all_goals rw [hf _ (by unfold protectedReg;first | decide | omega)]
  · exact h.on
  · exact h.off
  · exact h.constants _ hi
  · exact h.col
  · exact h.base
  · exact h.ids
  · exact h.diag.diag
  · exact h.diag.sh
  · exact h.diag.short
  · exact h.diag.column
  · exact h.diag.height
  · exact h.diag.stride
  · exact h.n
  · exact h.real
  · exact h.dummies
  · exact h.half
theorem Pilot.call (h:Pilot M c) (hj:rd M 6049=toWord j):Call M c j :=
  ⟨h.ready,h.on,h.off,h.constants,h.col,hj,h.base,h.ids,h.diag⟩
theorem Pilot.scanned (h:Pilot M c) (hv:Ready N) (hf:Scan.Same M N):Pilot N c :=
  h.copy hv (fun i hi => hf _ (stableReg hi).2.2)
def decideIR:=Op.block [.op .xor 6049 5121 3015,.op .eq 6018 6049 6001]
theorem select_branch (I:Array Word) (h:Pilot s.M c) :
    let t:=semXIR I decideIR.ir s
    Pilot t.M c∧rd t.M 6049=rd s.M 5121∧Scan.Same s.M t.M ∧
      semXIR I Solve.z84.ir s =
        if rd s.M 5121=Scan.NoneID then semXIR I Solve.z82.ir t else semXIR I Solve.z83.ir t:=by
  let t:=semXIR I decideIR.ir s
  have hs:=h.ready.size
  have hr:Ready t.M:=by
    unfold t;rw [decideIR,Op.ir,semXIR]
    exact h.ready.block (by simp +decide [Tiny.frozen,Prim.dst])
  have hf:Scan.Same s.M t.M:=by
    intro i hi
    simp (disch:=unfold Scan.Safe Scan.Free at hi;omega) only
      [t,decideIR,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hx:rd t.M 6018=(if rd s.M 5121=Scan.NoneID then 1 else 0):=by
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [t,decideIR,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.ready.zero,
        h.n,XOp.eval,Scan.word_xor,Scan.NoneID]
    rfl
  refine ⟨h.scanned hr hf,?_,hf,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [decideIR,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.ready.zero,
        XOp.eval,Scan.word_xor]
  have hg:semXIR I Solve.z84.ir s=semXIR I (.ite 6018 Solve.z82.ir Solve.z83.ir) t:=by
    rw [Solve.z84,Op.ir,semXIR_seq];rfl
  rw [hg,semXIR,hx]
  split <;> simp [t]
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderDecision
section SourceHybridDecoderNoPivot
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
def FirstSpare (M:Mem) (c d:Nat) :=
    c≤d∧d < 68096∧Spare.isSpare M d ∧ ∀ r,c≤r→ r < d → ¬ Spare.isSpare M r
theorem use_spare (hd : ∃ j,c≤j∧j < 68096∧Spare.isSpare M j) :
    ∃ d,FirstSpare M c d:=by
  classical
  have he:=Nat.find_spec hd
  exact ⟨Nat.find hd,he.1,he.2.1,he.2.2,fun r hl hr hu => Nat.find_min hd hr ⟨hl,Nat.lt_trans hr he.2.1,hu⟩⟩
theorem FirstSpare.copy (h:FirstSpare M c d) (hf : ∀ i,65536≤ i→ rd N i=rd M i) :
    FirstSpare N c d:=by
  have he (j:Nat):Spare.isSpare N j↔Spare.isSpare M j:=by
    unfold Spare.isSpare Scan.Index;rw [hf _ (by unfold Scan.idAddr;exact Bounds.step (by decide))]
  exact ⟨h.1,h.2.1,(he _).mpr h.2.2.1,fun r hr hu he' => h.2.2.2 r hr hu ((he r).mp he')⟩
theorem launch (I:Array Word) (h:Pilot s.M c) (hd:FirstSpare s.M c d) :
    let u:=decS 200 (semXIR I Solve.z82.ir s)
    Spare.Cursor u.M c d c∧(∀ i,Spare.out i→i≠5150→ rd u.M i=rd s.M i):=by
  let t:=semXIR I Solve.z82.ir s
  let u:=decS 200 t
  have hs:=h.ready.size
  have hr:Ready t.M:=by
    unfold t;rw [Solve.z82,Op.ir,semXIR]
    exact h.ready.block (by simp +decide [Prim.dst,Tiny.frozen])
  have hu:Ready u.M:=hr.set (by decide) (by unfold Tiny.frozen;decide)
  have hf (i:Nat) (hi:Spare.out i) (h15:i≠5150):rd u.M i=rd s.M i:=by
    simp (disch:=unfold Spare.out Spare.extra at hi;omega) only
      [u,t,rd_decS,Solve.z82,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hp:Pilot u.M c:=h.copy hu (fun i hi => hf i (stableReg hi).1 (stableReg hi).2.1)
  have he:FirstSpare u.M c d:=hd.copy (fun i hi => hf i
    (by unfold Spare.out Spare.extra;lia) (Bounds.above hi))
  have h2:rd u.M 5150=toWord 2:=by
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [u,t,rd_decS,Solve.z82,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
    rfl
  refine ⟨⟨⟨⟨hu,hp.on,hp.off,h2,hp.constants⟩,hp.ids,hp.real,hp.diag.stride,
    he.2.2.2,he.2.2.1⟩,?_,?_,?_,le_rfl,hd.2.1⟩,?_⟩
  · rw [min_eq_right hd.1]
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [rd_decS,Solve.z82,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
        h.ready.zero,h.diag.diag,XOp.eval,Scan.word_xor]
  · rw [min_eq_right hd.1]
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [rd_decS,Solve.z82,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
        h.ready.zero,h.col,XOp.eval,Scan.word_xor]
  · rw [Spare.amt,ite_eq_right (not_lt.mpr hd.1)]
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [rd_decS,Solve.z82,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
        h.ready.zero,h.diag.height,XOp.eval,Scan.word_xor]
  exact hf
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderNoPivot
section SourceHybridDecoderPermutation
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 450000
set_option maxRecDepth 5500
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n:Nat}
theorem prepare_flags (h:Call M c j) (hv:Ready N) (hphase:rd N 5150=toWord 3)
    (hu : ∀ i,i < 65536→untouched i→ rd N i=rd M i):State N 3∧Diag N c:=by
  refine ⟨⟨hv,(hu 6011 (by decide) (by unfold untouched Swap.safe Swap.lowSafe;decide)).trans h.on,
    (hu 6012 (by decide) (by unfold untouched Swap.safe Swap.lowSafe;decide)).trans h.off,hphase,
    fun i hi => (hu (5200+i) (by omega) (by unfold untouched Swap.safe Swap.lowSafe;omega)).trans (h.constants i hi)⟩,
    h.diag.frame (fun i hlo hhi h1 h2 h3 => hu i (Nat.lt_of_le_of_lt hhi (by decide)) (by unfold untouched Swap.safe Swap.lowSafe;omega))
      (hu 5263 (by decide) (by unfold untouched Swap.safe Swap.lowSafe;decide))
      (hu 6033 (by decide) (by unfold untouched Swap.safe Swap.lowSafe;decide))⟩
theorem prepare_pointers (x:St) (h:Call s.M c j) (hi:Inv x.M)
    (hsize:x.M.size=s.M.size)
    (hf : ∀ i,Swap.lowSafe i→i≠6034→i≠6035 →
      rd x.M i=Swap.swapAt s.M (Scan.idAddr c) (Scan.idAddr j) i) :
    Ready x.M∧rd x.M 6000=toWord matrixBase∧rd x.M 6041=toWord c ∧
      rd x.M 6049=toWord j∧rd x.M 6040=toWord 32768:=by
  have hreg (i:Nat) (h0:Swap.lowSafe i) (h1:i≠6034) (h2:i≠6035) (h3:i < 65536) :
      rd x.M i=rd s.M i:=by
    refine (hf i h0 h1 h2).trans ?_
    rw [Swap.swapAt,ite_eq_right (by unfold Scan.idAddr;lia),ite_eq_right (by unfold Scan.idAddr;lia)]
  have hr:Ready x.M:=h.ready.move hi hsize
    (fun i hi => hreg i (by unfold Swap.lowSafe;unfold Tiny.frozen at hi;lia)
      (by unfold Tiny.frozen at hi;lia) (by unfold Tiny.frozen at hi;lia) (by unfold Tiny.frozen at hi;lia))
  have hb:rd x.M 6000=toWord matrixBase :=
    (hreg 6000 (by unfold Swap.lowSafe;decide) (by decide) (by decide) (by decide)).trans h.base
  have h1:rd x.M 6041=toWord c :=
    (hreg 6041 (by unfold Swap.lowSafe;decide) (by decide) (by decide) (by decide)).trans h.col
  have h2:rd x.M 6049=toWord j :=
    (hreg 6049 (by unfold Swap.lowSafe;decide) (by decide) (by decide) (by decide)).trans h.arg
  have h3:rd x.M 6040=toWord 32768 :=
    (hreg 6040 (by unfold Swap.lowSafe;decide) (by decide) (by decide) (by decide)).trans h.diag.stride
  exact ⟨hr,hb,h1,h2,h3⟩
theorem row_frame (M:Mem) (i:Nat) (hi:untouched i) :
    rd (runPrims rowSetup M) i=rd M i :=
  rd_runPrims_of_not_writes (ps:=rowSetup) (i:=i) (by
    unfold untouched Swap.safe Swap.lowSafe at hi;simp [rowSetup,Prim.dst];exact ⟨Ne.symm hi.1.2.1,⟨Ne.symm hi.1.2.2.1,⟨Ne.symm hi.1.2.2.2,Ne.symm hi.2⟩⟩⟩) M
theorem swap_low (M:Mem) (c j i:Nat) (hi:i < 65536) :
    Swap.swapAt M (Scan.idAddr c) (Scan.idAddr j) i=rd M i:=by
  rw [Swap.swapAt,ite_eq_right (by unfold Scan.idAddr;omega),ite_eq_right (by unfold Scan.idAddr;omega)]
theorem setup_call (x:St) (h:Call s.M c j) (hi:Inv x.M)
    (hsize:x.M.size=s.M.size)
    (hf : ∀ i,Swap.lowSafe i→i≠6034→i≠6035 →
      rd x.M i=Swap.swapAt s.M (Scan.idAddr c) (Scan.idAddr j) i) :
    let u:=runPrims rowSetup x.M
    State u 3∧Diag u c ∧
    rd u 6034=toWord (row c)∧rd u 6035=toWord (row j)∧rd u 6056=toWord 32768 ∧
    ∀ i,untouched i→ rd u i=Swap.swapAt s.M (Scan.idAddr c) (Scan.idAddr j) i:=by
  obtain ⟨hr,hb,h1,h2,h3⟩:=prepare_pointers x h hi hsize hf
  have hv:Ready (runPrims rowSetup x.M):=hr.block (by simp +decide [rowSetup,Prim.dst,Tiny.frozen])
  have ht (i:Nat) (hu:untouched i) :=
    (row_frame x.M i hu).trans (hf i hu.1.1 hu.1.2.1 hu.1.2.2.1)
  have hu (i:Nat) (h3:i < 65536) (ha:untouched i) :=
    (ht i ha).trans (swap_low s.M c j i h3)
  have hvv:=setup_ok x hr hb h1 h2 h3
  have hp:=prepare_flags h hv hvv.1 hu
  exact ⟨hp.1,hp.2,hvv.2.1,hvv.2.2.1,hvv.2.2.2,ht⟩
def Swapping (M N:Mem) (c j:Nat):Prop :=
  State N 3∧Diag N c ∧
    rd N 6034=toWord (row c)∧rd N 6035=toWord (row j)∧rd N 6056=toWord 32768 ∧
    ∀ i,untouched i→ rd N i=Swap.swapAt M (Scan.idAddr c) (Scan.idAddr j) i
theorem blk_eq (I:Array Word) (s:St) :
    (semXIR I Solve.z83.ir s).M=runPrims rowSetup (before I s).M:=by
  rw [layout]
  exact (show (semXIR I (.blk rowSetup) (before I s)).M=_ by rw [semXIR])
theorem call_swap (I:Array Word) (h:Call s.M c j) (hc:c < 65536) (hj:j < 68096) :
    Swapping s.M (semXIR I Solve.z83.ir s).M c j:=by
  obtain ⟨hi,hs,hf⟩:=labels I h hc hj
  let x:=before I s
  change 2^34≤x.M.size at hs
  have hsize:x.M.size=s.M.size:=by unfold x before;rw [size_sem,size_sem]
  rw [blk_eq]
  exact setup_call x h hi hsize hf
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderPermutation
section SourceHybridDecoderScale
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Work
set_option maxHeartbeats 1600000
set_option maxRecDepth 6700
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n:Nat}
def starter:List Prim:=[.op .xor 6063 6043 3015,.op .xor 6060 6046 3015,
  .op .xor 6061 6057 3015,.op .xor 6073 6081 3015]
def bump:List Prim:=[.op .shr 6070 6063 5205,.op .add 6060 6060 6070,.op .add 6061 6061 6070,
  .op .xor 6063 6063 3016]
def scale:=Op.seq (.seq (.block starter) headScale) (.seq (.store 6061 6064) (.block bump))
def tail:List Prim:=[.op .add 6057 6057 6040,.op .sub 6048 6048 3006]
def eliminate (k:Nat):=Op.seq scale (.seq (.repeatK 202 6073 k Dual.z8) (.block tail))
theorem scale_eq (I:Array Word) (s:St) :
    semXIR I Solve.z99.ir s=semXIR I (eliminate 31).ir s ∧
    semXIR I Solve.z101.ir s=semXIR I (eliminate 63).ir s:=by
  simp only [Solve.z99,Solve.z101,eliminate,scale,starter,headScale,bump,tail,Op.ir,semXIR_seq]
  exact ⟨rfl,rfl⟩
theorem coefficient (I:Array Word) (h:Ready s.M) (ha:rd s.M 6061=toWord a)
    (hsize:a < 2^34) (hj:rd s.M 6063=Tiny.shift j) :
    rd (semXIR I headScale.ir s).M 6062=mul32 (rd s.M 6072) (read j (rd s.M a)):=by
  have hs:=h.size
  simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
    [headScale,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.r31,h.r33,h.m1,
      h.m2,h.mask,ha,toNat_toWord (by lia:a < 2^64),hj,read_shr]
  rfl
structure Pre (M:Mem) (j a b:Nat):Prop where
  sh:rd M 6043=Tiny.shift j
  pivot:rd M 6046=toWord (b+j/2)
  here:rd M 6057=toWord (a+j/2)
  count:rd M 6081=toWord (63-j%64)
  bounded:(rd M 6072).toNat < 2^32
theorem start_regs (h:Ready M) (hp:Pre M j a b) :
    let N:=runPrims starter M
    Ready N∧rd N 6063=Tiny.shift j∧rd N 6060=toWord (b+j/2) ∧
      rd N 6061=toWord (a+j/2)∧rd N 6073=toWord (63-j%64) ∧
      ∀ i,Tiny.away i→ rd N i=rd M i:=by
  have hs:=h.size
  refine ⟨h.block (by simp +decide [starter,Tiny.frozen,Prim.dst]),?_,?_,?_,?_,?_⟩
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [starter,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,XOp.eval,h.zero,Scan.word_xor,hp.sh]
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [starter,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,XOp.eval,h.zero,Scan.word_xor,hp.pivot]
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [starter,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,XOp.eval,h.zero,Scan.word_xor,hp.here]
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [starter,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,XOp.eval,h.zero,Scan.word_xor,hp.count]
  · intro i hi
    simp (disch:=unfold Tiny.away at hi;omega) only [starter,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem bump_ok (h:Ready M) (ha:rd M 6061=toWord (a+j/2))
    (hb:rd M 6060=toWord (b+j/2)) (hj:rd M 6063=Tiny.shift j) :
    let N:=runPrims bump M
    Ready N∧rd N 6061=toWord (a+(j+1)/2) ∧
      rd N 6060=toWord (b+(j+1)/2)∧rd N 6063=Tiny.shift (j+1) ∧
      ∀ i,Tiny.away i∨i=6062∨i=6073→ rd N i=rd M i:=by
  have hs:=h.size
  refine ⟨h.block (by simp +decide [bump,Tiny.frozen,Prim.dst]),?_,?_,?_,?_⟩
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,ha,hj,h.five]
    exact incr _ _
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hb,hj,h.five]
    exact incr _ _
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hj,h.rot]
    exact shift_next _
  · intro i hi
    simp (disch:=unfold Tiny.away at hi;omega) only [bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderScale
section SourceHybridDecoderEliminate
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Work
set_option maxHeartbeats 430000
set_option maxRecDepth 6700
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n:Nat}
structure Scaled (M N:Mem) (j a b:Nat):Prop where
  ready:Ready N
  first:rd N 6061=toWord (a+(j+1)/2)
  second:rd N 6060=toWord (b+(j+1)/2)
  sh:rd N 6063=Tiny.shift (j+1)
  count:rd N 6073=toWord (63-j%64)
  factor:rd N 6062=mul32 (rd M 6072) (lane M a j)
  scaled:rd N (a+j/2)=adjust false j (rd M 6072) (rd M (a+j/2)) (rd M (a+j/2))
  frame : ∀ i,Tiny.away i→i≠a+j/2→ rd N i=rd M i
theorem scale_ok (I:Array Word) (h:Ready s.M) (hp:Pre s.M j a b)
    (ha:65536≤a) (hu:a+j/2 < 2^34) :
    Scaled s.M (semXIR I scale.ir s).M j a b:=by
  let x:St:=⟨runPrims starter s.M,s.o⟩
  let y:=semXIR I headScale.ir x
  let z:St:=⟨storeM y.M 6061 6064,y.o⟩
  obtain ⟨hx,h3,h0,h1,hn,hf⟩:=start_regs h hp
  change Ready x.M at hx
  change rd x.M 6061=_ at h1
  change rd x.M 6063=_ at h3
  change ∀ i,Tiny.away i→ rd x.M i=rd s.M i at hf
  obtain ⟨hy,hv,hg⟩:=head_scale (I:=I) hx h1 hu h3
  have he:=coefficient I hx h1 hu h3
  obtain ⟨hz,hw,hh⟩:=Tiny.write hy (by decide) (by decide:256≤6064)
    ((hg 6061 (by decide) (by decide)).trans h1) (Bounds.step ha) hu
  have hr (i:Nat) (hi:256≤ i) (hk:i < 6062∨i=6063∨6068 < i) (hl:i≠a+j/2) :
      rd z.M i=rd x.M i:=(hh i hi hl).trans (hg i hi hk)
  change Ready z.M at hz
  obtain ⟨ht,h1',h0',h3',hf'⟩:=bump_ok hz
    ((hr 6061 (by decide) (by decide) (Bounds.apart (Bounds.step ha))).trans h1)
    ((hr 6060 (by decide) (by decide) (Bounds.apart (Bounds.step ha))).trans h0)
    ((hr 6063 (by decide) (by decide) (Bounds.apart (Bounds.step ha))).trans h3)
  have hv1:=hf 6072 (by unfold Tiny.away;decide)
  have hv2:=hf (a+j/2) (by unfold Tiny.away;lia)
  rw [hv1,hv2] at he hv
  have hstep:(semXIR I scale.ir s).M=runPrims bump z.M:=by
    simp only [scale,Op.ir,semXIR_seq,z,x,y,semXIR]
  rw [hstep]
  refine ⟨ht,h1',h0',h3',?_,?_,?_,?_⟩
  · exact (hf' 6073 (Or.inr (Or.inr rfl))).trans ((hr 6073 (by decide) (by decide) (Bounds.apart (Bounds.step ha))).trans hn)
  · exact (hf' 6062 (Or.inr (Or.inl rfl))).trans ((hh 6062 (by decide) (Bounds.apart (Bounds.step ha))).trans he)
  · exact (hf' (a+j/2) (.inl (by unfold Tiny.away;lia))).trans (hw.trans hv)
  · intro i hi hl
    exact (hf' i (.inl hi)).trans ((hr i hi.1 (by unfold Tiny.away at hi;lia) hl).trans (hf i hi))
theorem Scaled.same (h:Scaled M N j a b) (ha:65536≤a) (hu:(rd M 6072).toNat < 2^32)
    (hi:i≠j):lane N a i=lane M a i:=by
  rw [lane_rd,lane_rd]
  by_cases he:i/2=j/2
  · rw [he,h.scaled,adjust_other _ _ _ _ _ _ hu (by lia)]
  rw [h.frame _ (by unfold Tiny.away;lia) (by lia)]
theorem Scaled.value (h:Scaled M N j a b) (hu:(rd M 6072).toNat < 2^32) :
    eval32 (lane N a j)=eval32 (rd M 6072) * eval32 (lane M a j):=by
  rw [lane_rd,lane_rd,h.scaled,adjust_same _ _ _ _ _ hu,ite_eq_right (by decide)]
theorem Scaled.factor_ok (h:Scaled M N j a b) (hu:(rd M 6072).toNat < 2^32) :
    (rd N 6062).toNat < 2^32∧eval32 (rd N 6062)=eval32 (rd M 6072) * eval32 (lane M a j):=by
  rw [h.factor]
  exact mul_correct hu (half_lt _ _)
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderEliminate
section SourceHybridDecoderPanelRow
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Work Quad.Tasks.Inner.Physical
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k:Nat}
def left (j:Nat):=63-j%64
structure Eliminated (M P:Mem) (j a b:Nat):Prop where
  ready:Ready P
  coeff:eval32 (lane P a j)=eval32 (rd M 6072) * eval32 (lane M a j)
  axpy : ∀ i,j < i→i≤j+left j →
    eval32 (lane P a i)=eval32 (lane M a i) + eval32 (lane P a j) * eval32 (lane M b i)
  rest : ∀ i,(i < j∨j+left j < i)→lane P a i=lane M a i
  frame : ∀ i,Tiny.away i→Tiny.outside a j (left j+1) i→ rd P i=rd M i
theorem combine_rows (h:Scaled M N j a b) (hu:(rd M 6072).toNat < 2^32)
    (ha:65536≤a) (hb:65536≤b)
    (hd:a+32768≤b∨b+32768≤a) (hj:j < 65536)
    (hP:Ready P) (ht:Track true N a b (j+1) (rd N 6062) (left j) P) :
    Eliminated M P j a b:=by
  have hx:=ht.same j (.inl (Nat.lt_succ_self _))
  have hy:=(congrArg eval32 hx).trans (h.value hu)
  refine ⟨hP,hy,?_,?_,?_⟩
  · intro i hi hlo
    have hi':i < 65536:=by unfold left at hlo;lia
    have hb':lane N b i=lane M b i:=by
      unfold lane
      rw [h.frame _ (by unfold Tiny.away;lia) (by lia)]
    rw [ht.changed _ hi (by lia),result,ite_eq_left rfl,h.same ha hu (Nat.ne_of_gt hi),hb',hy,
      (h.factor_ok hu).2]
  · intro i hi
    rw [ht.same _ (by lia),h.same ha hu (by lia)]
  · intro i hi ho
    unfold Tiny.outside at ho
    rw [ht.frame i hi (by unfold Tiny.outside;lia),h.frame i hi (by lia)]
def body (k:Nat):=Op.seq scale (.repeatK 202 6073 k Dual.z8)
theorem do_row (I:Array Word) (h:Ready s.M) (hp:Pre s.M j a b)
    (ha:65536≤a) (hb:65536≤b) (hau:a+32768≤2^34) (hbu:b+32768≤2^34)
    (hd:a+32768≤b∨b+32768≤a) (hj:j < 65536)
    (hk:left j≤k) (hku:k < 2^64) :
    Eliminated s.M (semXIR I (body k).ir s).M j a b:=by
  have hv:=scale_ok I h hp ha (by lia)
  have hlen:j+left j < 65536:=by unfold left;lia
  obtain ⟨ht,hh⟩:=Tiny.axpy I hv.ready (by decide:200≤202) (by decide) hk hku hv.count
    ⟨ha,by lia⟩ ⟨hb,by lia⟩ (by unfold Tiny.apart;lia) hv.first hv.second hv.sh
    (hv.factor_ok hp.bounded).1
  rw [body,Op.ir,semXIR_seq]
  exact combine_rows hv hp.bounded ha hb hd hj ht hh
theorem tail_ok (h:Ready M) (ha:rd M 6057=toWord a) (hn:rd M 6048=toWord n)
    (hstr:rd M 6040=toWord 32768) (hl:0 < n) (hu:n < 2^64) :
    let N:=runPrims tail M
    Ready N∧rd N 6057=toWord (a+32768)∧rd N 6048=toWord (n-1) ∧
      ∀ i,i≠6057→i≠6048→ rd N i=rd M i:=by
  have hs:=h.size
  refine ⟨h.block (by simp +decide [tail,Tiny.frozen,Prim.dst]),?_,?_,?_⟩
  · refine Eq.trans ?_ (Scan.readSum ha hstr)
    simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [tail,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [tail,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hn,h.one]
    exact sub_toWord hu hl
  · intro i hi hj
    simp only [tail,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm hi),rd_set_ne (Ne.symm hj)]
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderPanelRow
section SourceHybridDecoderThrough
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Work
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k:Nat}
def outsideRows (j i a:Nat):=a < row (j+1)∨row i≤a
structure Steady (M:Mem) (j i:Nat):Prop where
  ready:Ready M
  pre:Pre M j (row i) (row j)
  stride:rd M 6040=toWord 32768
  count:rd M 6048=toWord (68096-i)
  progress:j < i
  bound:i≤68096
noncomputable def value (M:Mem) (i k:Nat):=eval32 (Scan.scalar M i k)
noncomputable def changed (M:Mem) (j i k:Nat) :=
  let l:=eval32 (rd M 6072) * value M i j
  if k=j then l else if j < k∧k≤j+left j then value M i k + l * value M j k else value M i k
structure Through (M N:Mem) (j i:Nat):Prop where
  state:Steady N j i
  writes : ∀ a,guard a→ outsideRows j i a→ rd N a=rd M a
  done : ∀ r,j < r→ r < i → ∀ k,k < 65536→value N r k=changed M j r k
theorem begin_cycle (h:Steady M j (j+1)):Through M M j (j+1) :=
  ⟨h,fun _ _ _ => rfl,fun r hr hl => by lia⟩
theorem Through.read (h:Through M N j i) (a:Nat) (ha:a≤j∨i≤a) (k:Nat)
    (hk:k < 65536):value N a k=value M a k:=by
  unfold value Scan.scalar lane
  rw [h.writes _ (by unfold guard Tiny.away matrixBase;lia)
    (by unfold outsideRows row;lia)]
theorem Through.extend (h:Through M N j i) (hj:j < 65536) (hi:i < 68096)
    (ht:Eliminated N P j (row i) (row j)) :
    Through M (runPrims tail P) j (i+1):=by
  have hj':=h.state.progress
  have hp:=h.state.pre
  have hr : ∀ a,Tiny.away a→a < 65536→ rd P a=rd N a :=
    fun a ha hb => ht.frame a ha (by unfold Tiny.outside row matrixBase;lia)
  obtain ⟨hs,ha,hb,hf⟩:=tail_ok ht.ready
    ((hr 6057 (by unfold Tiny.away;decide) (by decide)).trans hp.here)
    ((hr 6048 (by unfold Tiny.away;decide) (by decide)).trans h.state.count)
    ((hr 6040 (by unfold Tiny.away;decide) (by decide)).trans h.state.stride)
    (by lia) (Bounds.diff (by decide))
  have hg (a:Nat) (hu:guard a) (hl:a < 65536) :
      rd (runPrims tail P) a=rd N a:=(hf a hu.2.1 hu.2.2.1).trans (hr a hu.1 hl)
  have hv (a k:Nat):value (runPrims tail P) a k=value P a k:=by
    unfold value Scan.scalar lane
    rw [hf _ (by unfold matrixBase;lia) (by unfold matrixBase;lia)]
  refine ⟨⟨hs,⟨(hg 6043 (by unfold guard Tiny.away;decide) (by decide)).trans hp.sh,
      (hg 6046 (by unfold guard Tiny.away;decide) (by decide)).trans hp.pivot,?_,
      (hg 6081 (by unfold guard Tiny.away;decide) (by decide)).trans hp.count,?_⟩,
      (hg 6040 (by unfold guard Tiny.away;decide) (by decide)).trans h.state.stride,
      ?_,Nat.lt_of_lt_of_le hj' (Nat.le_add_right _ _),by lia⟩,?_,?_⟩
  · rw [ha,show row i + j/2 + 32768=row (i+1) + j/2 by unfold row;lia]
  · rw [hg 6072 (by unfold guard Tiny.away;decide) (by decide)]
    exact hp.bounded
  · rw [hb,show 68096-i-1=68096-(i+1) by lia]
  · intro a hg hx
    have hl:j+left j < 65536:=by unfold left;lia
    exact (hf a hg.2.1 hg.2.2.1).trans ((ht.frame a hg.1 (by
      unfold outsideRows row at hx;unfold Tiny.outside row;lia)).trans
        (h.writes a hg (by unfold outsideRows row at *;lia)))
  intro r hr hl k hk
  rw [hv]
  by_cases e:r=i
  · subst r
    have h1:value P i j=eval32 (rd M 6072) * value M i j:=by
      have hw:=ht.coeff
      change value P i j=eval32 (rd N 6072) * value N i j at hw
      rw [h.writes 6072 (by unfold guard Tiny.away;decide)
        (.inl (by unfold row matrixBase;exact Bounds.below (Nat.le_add_right _ _))),h.read i (.inr le_rfl) j hj] at hw
      exact hw
    unfold changed
    dsimp only
    split
    · subst k;exact h1
    split
    · rename_i h2
      have hx:=ht.axpy k h2.1 h2.2
      change value P i k=value N i k + value P i j * value N j k at hx
      rw [h.read i (.inr le_rfl) k hk,h1,h.read j (.inl le_rfl) k hk] at hx
      exact hx
    rw [← h.read i (.inr le_rfl) k hk]
    exact congrArg eval32 (ht.rest k (by lia))
  refine Eq.trans ?_ (h.done r hr (by lia) k hk)
  unfold value Scan.scalar lane
  rw [ht.frame _ (by unfold Tiny.away matrixBase;lia) (by unfold Tiny.outside row;lia)]
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderThrough
section SourceHybridDecoderIterate
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k:Nat}
theorem Through.extra (h:Through M N j i) (hi:Inv P) (hs:P.size=N.size)
    (hf : ∀ a,256≤a→a≠5151→a≠5003→ rd P a=rd N a) :
    Through M P j i:=by
  have hp:=h.state.pre
  refine ⟨⟨h.state.ready.move hi hs (fun i hi => hf i (by unfold Tiny.frozen at hi;lia) (by unfold Tiny.frozen at hi;lia) (by unfold Tiny.frozen at hi;lia)),
    ⟨(hf _ (by decide) (by decide) (by decide)).trans hp.sh,(hf _ (by decide) (by decide) (by decide)).trans hp.pivot,(hf _ (by decide) (by decide) (by decide)).trans hp.here,
      (hf _ (by decide) (by decide) (by decide)).trans hp.count,?_⟩,(hf _ (by decide) (by decide) (by decide)).trans h.state.stride,
    (hf _ (by decide) (by decide) (by decide)).trans h.state.count,h.state.progress,h.state.bound⟩,
    fun a ha hl => (hf a ha.1.1 ha.2.2.2.1 ha.2.2.2.2).trans (h.writes a ha hl),?_⟩
  · rw [hf 6072 (by decide) (by decide) (by decide)];exact hp.bounded
  intro r hr hl k hk
  refine Eq.trans ?_ (h.done r hr hl k hk)
  unfold value Scan.scalar lane
  rw [hf _ (by unfold matrixBase;exact Bounds.offset (by decide)) (by unfold matrixBase;lia) (by unfold matrixBase;lia)]
theorem Through.step (h:Through M s.M j i) (I:Array Word)
    (hj:j < 65536) (hi:i < 68096) (hk:left j≤k) (hu:k < 2^64) :
    Through M (semXIR I (eliminate k).ir s).M j (i+1):=by
  have hji:=h.state.progress
  have hh:=do_row I h.state.ready h.state.pre
    (by unfold row matrixBase;exact Bounds.step (by decide)) (by unfold row matrixBase;exact Bounds.step (by decide))
    (by unfold row matrixBase;lia) (by unfold row matrixBase;lia)
    (by unfold row;lia) hj hk hu
  have ht:=h.extend hj hi hh
  have he:(semXIR I (eliminate k).ir s).M=runPrims tail (semXIR I (body k).ir s).M:=by
    simp only [eliminate,body,Op.ir,semXIR_seq,semXIR]
  rw [he]
  exact ht
theorem Through.batch (h:Through M s.M j i) (I:Array Word) (b:Op) (n:Nat)
    (hj:j < 65536) (hk:left j≤k) (hu:k < 2^64) (hn:n < 2^64)
    (he : ∀ x,semXIR I b.ir x=semXIR I (eliminate k).ir x) :
    Through M (semXIR I (.loopK 201 6048 (toWord n) b.ir) s).M j (i+min (68096-i) n):=by
  apply count_limit I b.ir (fun a t => Through M t.M j (i+a)) s h.state.ready.inv
    (by decide) (by decide) (by decide) (by decide) h.state.count (Bounds.diff (by decide)) hn
  · exact h.extra (inv_entryK h.state.ready.inv (by decide)) (size_entryK ..)
      (fun a ha _ _ => entryK_frame _ (Bounds.apart ha) (by unfold cTmp;exact Bounds.apart ha))
  · intro a t ha ht
    have hh:=ht.step I hj (by lia) hk hu
    rw [← he t] at hh
    exact hh.extra (inv_decS hh.state.ready.inv (by decide)) (size_decS ..)
      (fun a ha _ _ => rd_decS (Bounds.apart ha) _)
def cap (j:Nat):=if left j < 32 then 80 else 40
def front:=Op.seq (.block [.op .ltu 5151 6081 5232]) (.branch 5151 Solve.z100 Solve.z102)
def continueOp:=Op.branch 6048 Solve.z5 Solve.z104
theorem front_eq (I:Array Word) (s:St) :
   semXIR I Solve.z105.ir s=semXIR I continueOp.ir (semXIR I front.ir s):=by
  simp only [Solve.z105,continueOp,front,Op.ir,semXIR_seq]
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderIterate
section SourceHybridDecoderAdvance
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k:Nat}
def jump (I:Array Word) (s:St) :=
  semXIR I (.blk [.op .ltu 5151 6081 5232]) s
theorem choose (I:Array Word) (h:Through M s.M j i) (h32:rd s.M 5232=toWord 32) :
    Through M (jump I s).M j i ∧
      semXIR I front.ir s =
        if left j < 32 then semXIR I Solve.z100.ir (jump I s)
        else semXIR I Solve.z102.ir (jump I s):=by
  have hs:=h.state.ready.size
  constructor
  · refine h.extra (inv_sem I (by simp +decide [WF]) h.state.ready.inv) (size_sem ..) ?_
    intro a ha hl _
    simp only [jump,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm hl)]
  have h1:rd (jump I s).M 5151=if left j < 32 then 1 else 0:=by
    simp (disch:=omega) only [jump,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,XOp.eval,
      h.state.pre.count,h32,toWord_lt_toWord (by omega:63-j%64 < 2^64) (by decide:32 < 2^64)]
    rfl
  have he:semXIR I front.ir s =
      semXIR I (.ite 5151 Solve.z100.ir Solve.z102.ir) (jump I s):=by
    rw [front,Op.ir,semXIR_seq];rfl
  rw [he,semXIR,h1]
  split <;> simp
def stepEnd (j i:Nat):=i+min (68096-i) (cap j)
theorem advance (I:Array Word) (h:Through M s.M j i) (h32:rd s.M 5232=toWord 32)
    (hj:j < 65536) :
    let t:=semXIR I front.ir s
    Through M t.M j (stepEnd j i) ∧
      (if stepEnd j i=68096 then semXIR I Solve.z105.ir s=semXIR I Solve.z104.ir t
       else semXIR I Solve.z105.ir s=t):=by
  obtain ⟨hv,he⟩:=choose I h h32
  have ht:Through M (semXIR I front.ir s).M j (stepEnd j i):=by
    rw [he,stepEnd,cap]
    split
    · exact hv.batch I Solve.z99 80 hj (by lia:left j≤31) (by decide) (by decide)
        (fun x => (scale_eq I x).1)
    · exact hv.batch I Solve.z101 40 hj (by unfold left;lia:left j≤63) (by decide) (by decide)
        (fun x => (scale_eq I x).2)
  refine ⟨ht,?_⟩
  have hx:continueOp.ir = .ite 6048 Solve.z5.ir Solve.z104.ir:=rfl
  rw [front_eq,hx,semXIR,ht.state.count]
  split
  · rename_i he
    rw [he,ite_eq_left (by rfl)]
  · rename_i he
    have hz:toWord (68096-stepEnd j i)≠0:=by
      intro ha
      have h':=congrArg BitVec.toNat ha
      rw [toNat_toWord (Bounds.diff (by decide))] at h'
      change 68096-stepEnd j i=0 at h'
      have:=ht.state.bound
      lia
    rw [ite_eq_right hz,Scan.ok I _ ht.state.ready.zero]
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderAdvance
section SourceHybridDecoderFinishColumn
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k:Nat}
theorem Through.extra_ready (h:Through M N j i) (hi:Ready P)
    (hf : ∀ a,256≤a→a≠5151→a≠5003→ rd P a=rd N a) :
    Through M P j i:=by
  have hp:=h.state.pre
  refine ⟨⟨hi,
    ⟨(hf _ (by decide) (by decide) (by decide)).trans hp.sh,(hf _ (by decide) (by decide) (by decide)).trans hp.pivot,(hf _ (by decide) (by decide) (by decide)).trans hp.here,
      (hf _ (by decide) (by decide) (by decide)).trans hp.count,?_⟩,(hf _ (by decide) (by decide) (by decide)).trans h.state.stride,
    (hf _ (by decide) (by decide) (by decide)).trans h.state.count,h.state.progress,h.state.bound⟩,
    fun a ha hl => (hf a ha.1.1 ha.2.2.2.1 ha.2.2.2.2).trans (h.writes a ha hl),?_⟩
  · rw [hf 6072 (by decide) (by decide) (by decide)];exact hp.bounded
  intro r hr hl k hk
  refine Eq.trans ?_ (h.done r hr hl k hk)
  unfold value Scan.scalar lane
  rw [hf _ (by unfold matrixBase;exact Bounds.offset (by decide)) (by unfold matrixBase;lia) (by unfold matrixBase;lia)]
open Dispatch
theorem outside_small (a j i:Nat) (ha:a < 65536):outsideRows j i a :=
  .inl (lt_of_lt_of_le ha (le_trans (by decide:65536≤matrixBase) (Nat.le_add_right ..)))
theorem Through.flags (h:Through M N j i) (hs:State M 4) (h32:rd M 5232=toWord 32) :
    State N 4∧rd N 5232=toWord 32:=by
  have hf (a:Nat) (hl:guard a) (hu:a < 65536) :=
    h.writes a hl (outside_small a j i hu)
  exact ⟨⟨h.state.ready,(hf 6011 (by unfold guard Tiny.away;decide) (by decide)).trans hs.on,
    (hf 6012 (by unfold guard Tiny.away;decide) (by decide)).trans hs.off,
    (hf 5150 (by unfold guard Tiny.away;decide) (by decide)).trans hs.phase,
    fun a ha => (hf (5200+a) (by unfold guard Tiny.away;omega) (by omega)).trans (hs.constants a ha)⟩,
    (hf 5232 (by unfold guard Tiny.away;decide) (by decide)).trans h32⟩
def cost (j i:Nat):=if left j < 32 then (68096-i+79)/80 else (68096-i+39)/40
theorem finish_column {s:St} {i:Nat} (I:Array Word) (h:Through M s.M j i)
    (hs:State M 4) (h32:rd M 5232=toWord 32) (hj:j < 65536) (hi:i < 68096) :
    ∃ t:St,Through M t.M j 68096 ∧
      Scan.turns I (cost j i) s=decS 200 (semXIR I Solve.z104.ir t):=by
  obtain ⟨x,hx,hf,he⟩:=phase4 I s (h.flags hs h32).1
  have hx':=h.extra_ready hx.ready (fun a _ _ ha => hf a ha)
  let y:=semXIR I front.ir x
  obtain ⟨hy,hu⟩:=advance I hx' ((hf 5232 (by decide)).trans (h.flags hs h32).2) hj
  change Through M y.M j (stepEnd j i) at hy
  by_cases hh:stepEnd j i=68096
  · rw [ite_eq_left hh] at hu
    have h1:cost j i=1:=by unfold cost;unfold stepEnd cap at hh;split <;> split at hh <;> lia
    refine ⟨y,hh ▸ hy,?_⟩
    rw [h1,Scan.turns,iterL,iterL,he,hu]
  have h2:stepEnd j i < 68096:=lt_of_le_of_ne hy.state.bound hh
  have h3:i < stepEnd j i:=by unfold stepEnd cap;split <;> lia
  have h4:cost j i=cost j (stepEnd j i)+1:=by
    unfold cost stepEnd cap at *
    split <;> split_ifs at * <;> lia
  have hz:Through M (decS 200 y).M j (stepEnd j i) :=
    hy.extra (inv_decS hy.state.ready.inv (by decide)) (size_decS ..)
      (fun a ha _ _ => rd_decS (Bounds.apart ha) _)
  obtain ⟨t,ht,he'⟩:=finish_column I hz hs h32 hj h2
  refine ⟨t,ht,?_⟩
  rw [ite_eq_right hh] at hu
  rw [h4,Scan.turns,iterL,he,hu];exact he'
termination_by 68096-i
decreasing_by omega
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderFinishColumn
section SourceHybridDecoderUpdate
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 6100
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
theorem protected_keep (hi:protectedReg i):Keep i:=(fixedReg hi).1
theorem protected_guard (hi:protectedReg i):guard i:=(fixedReg hi).2.1
theorem Pilot.swap (h:Pilot M c) (hs:Swapping M N c j):Pilot N c :=
  h.copy hs.1.ready (fun i hi =>
    (hs.2.2.2.2.2 _ (fixedReg hi).2.2).trans
      (swap_low M c j i hi.2.1))
theorem Pilot.enter (h:Pilot M c) (hs:Running M N c j):Pilot N c :=
  h.copy hs.ready (fun i hi => hs.same i (protected_keep hi)
    (.inl (lt_trans hi.2.1 (by unfold matrixBase;decide))))
theorem Pilot.finish (h:Pilot M c) (hs:Through M N c i):Pilot N c :=
  h.copy hs.state.ready (fun a ha => hs.writes a (protected_guard ha)
    (outside_small _ _ _ ha.2.1))
theorem Pilot.count (h:Pilot M c) (hp:rd M 5150=4):State M 4 :=
  ⟨h.ready,h.on,h.off,hp,h.constants⟩
theorem Running.begin (h:Running M N c j) (hp:Pilot N c) (hc:c < 65536) :
    Through N N c (c+1):=by
  apply begin_cycle
  refine ⟨h.ready,⟨hp.diag.sh,hp.diag.diag,h.next,h.len,?_⟩,hp.diag.stride,?_,Nat.lt_succ_self _,by lia⟩
  · rw [h.inverse]
    exact (inv_correct (half_lt _ _)).1
  rw [h.count,show 68096-(c+1)=68095-c by lia]
def Started (M N:Mem) (c j:Nat):Prop :=
  State N 3∧Diag N c ∧
    rd N 6034=toWord (row c)∧rd N 6035=toWord (row j)∧rd N 6056=toWord 32768 ∧
    ∀ i,256≤ i→untouched i→ rd N i=Swap.swapAt M (Scan.idAddr c) (Scan.idAddr j) i
theorem Started.pilot (h:Started M N c j) (hp:Pilot M c):Pilot N c :=
  hp.copy h.1.ready (fun i hi =>
    (h.2.2.2.2.2 _ hi.1 (fixedReg hi).2.2).trans
      (swap_low M c j i hi.2.1))
theorem Swapping.dec (h:Swapping M s.M c j):Started M (decS 200 s).M c j:=by
  obtain ⟨hs,hd,h1,h2,h3,hf⟩:=h
  refine ⟨⟨hs.ready.set (by decide) (by unfold Tiny.frozen;decide),
    (rd_decS (by decide) _).trans hs.on,(rd_decS (by decide) _).trans hs.off,
    (rd_decS (by decide) _).trans hs.phase,fun i hi => (rd_decS (Bounds.before (by decide)) _).trans (hs.constants i hi)⟩,
    hd.frame (fun i hlo _ _ _ _ => rd_decS (Bounds.apart hlo) _) (rd_decS (by decide) _) (rd_decS (by decide) _),
    (rd_decS (by decide) _).trans h1,(rd_decS (by decide) _).trans h2,(rd_decS (by decide) _).trans h3,?_⟩
  intro i hlo hi
  exact (rd_decS (Bounds.apart hlo) _).trans (hf i hi)
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderUpdate
section SourceHybridDecoderColumn
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
def src (c j i:Nat):=if i=c then j else if i=j then c else i
theorem src_bound (hc:c < 65536) (hj:j < 68096) (hi:i < 68096) :
    src c j i < 68096:=by unfold src;split_ifs <;> omega
theorem Started.rows (h:Started M N c j) (hc:c < 65536) (hj:j < 68096)
    (hi:i < 68096) (hk:k < 65536) :
    Scan.scalar N i k=Scan.scalar M i k:=by
  unfold Scan.scalar lane
  rw [h.2.2.2.2.2 _ (by unfold matrixBase;exact Bounds.offset (by decide))
    (by unfold untouched Swap.safe Swap.lowSafe matrixBase;lia),Swap.swapAt,
    ite_eq_right (by unfold matrixBase Scan.idAddr;lia),
    ite_eq_right (by unfold matrixBase Scan.idAddr;lia)]
theorem Started.labels (h:Started M N c j) (i:Nat) :
    Scan.Index N i=Scan.Index M (src c j i):=by
  unfold Scan.Index
  rw [h.2.2.2.2.2 _ (by unfold Scan.idAddr;exact Bounds.step (by decide))
    (by unfold untouched Swap.safe Swap.lowSafe Scan.idAddr;lia),Swap.swapAt]
  unfold src Scan.idAddr;split_ifs <;> congr 1 <;> lia
theorem switched (h:Started M N c j) (hr:Running N P c j)
    (hc:c < 65536) (hj:j < 68096) (hi:i < 68096) (hk:k < 65536) :
    value P i k=value M (src c j i) k:=by
  unfold value
  rw [hr.rows _ _ hk]
  exact congrArg eval32 (h.rows hc hj (src_bound hc hj hi) hk)
noncomputable def formula (M:Mem) (c j i k:Nat) :=
  let v:=value M (src c j i)
  let l:=(value M j c)⁻¹ * v c
  if i≤c then v k else if k=c then l
  else if c < k∧k≤c+left c then v k + l * value M j k else v k
theorem column_eq (h:Started M N c j) (hr:Running N P c j)
    {Q:Mem} (ht:Through P Q c 68096)
    (hc:c < 65536) (hj:j < 68096) (hi:i < 68096) (hk:k < 65536) :
    value Q i k=formula M c j i k:=by
  have iv:eval32 (rd P 6072)=(value M j c)⁻¹:=by
    rw [hr.inverse,h.rows hc hj hj hc]
    exact (inv_correct (half_lt _ _)).2
  by_cases hl:i≤c
  · rw [ht.read i (.inl hl) k hk,switched h hr hc hj hi hk,formula]
    exact (ite_eq_left hl).symm
  rw [ht.done i (by lia) hi k hk]
  have hx:value P c k=value M j k:=by
    rw [switched h hr hc hj (show c < 68096 by lia) hk,src,ite_eq_left rfl]
  simp only [changed,formula,ite_eq_right hl,iv,switched h hr hc hj hi hc,switched h hr hc hj hi hk,hx]
theorem turns_add (I:Array Word) (s:St) (a b:Nat) :
    Scan.turns I (a+b) s=Scan.turns I b (Scan.turns I a s):=by
  unfold Scan.turns
  induction a generalizing s with
  | zero => rw [zero_add,iterL]
  | succ a ih => rw [Nat.succ_add,iterL];exact ih _
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderColumn
section SourceHybridDecoderApply
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 800000
set_option maxRecDepth 5600
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
def elsewhere (a:Nat) :=
  (a < matrixBase∨matrixBase+32768*68096≤a) ∧
  (a < Scan.idAddr 0∨Scan.idAddr 68096≤a)
structure Applied (M N:Mem) (c j:Nat):Prop where
  pilot:Pilot N c
  labels : ∀ i,Scan.Index N i=Scan.Index M (src c j i)
  rows : ∀ i k,i < 68096→k < 65536→value N i k=formula M c j i k
  frame : ∀ a,fixed a→elsewhere a→ rd N a=rd M a
theorem apply_result (h:Started M N c j) (hr:Running N P c j)
    {Q:Mem} (ht:Through P Q c 68096) (hp:Pilot M c)
    (hc:c < 65536) (hj:j < 68096):Applied M Q c j:=by
  refine ⟨((h.pilot hp).enter hr).finish ht,?_,fun i k hi hk => column_eq h hr ht hc hj hi hk,?_⟩
  · intro i
    have hl:matrixBase+32768*68096≤Scan.idAddr i:=by unfold Scan.idAddr matrixBase;exact Bounds.step (by decide)
    exact (ht.writes _ (by unfold guard Tiny.away Scan.idAddr;lia)
        (.inr hl)).trans ((hr.same _ (by
          unfold Keep Swap.Safe Swap.untouched Swap.safe Swap.lowSafe clean openAfter openCell Power.safe Scan.idAddr
          lia) (.inr hl)).trans (h.labels i))
  intro a ha hb
  have ha':outsideRows c 68096 a:=by
    have:=hb.1;unfold outsideRows row;lia
  refine (ht.writes a ha.2.1 ha').trans ((hr.same a ha.1 hb.1).trans
    ((h.2.2.2.2.2 a ha.2.1.1.1 ha.2.2).trans ?_))
  have:=hb.2
  unfold Scan.idAddr at *
  rw [Swap.swapAt,ite_eq_right (by lia),ite_eq_right (by lia)]
theorem run_update (I:Array Word) (h:Started M s.M c j) (hp:Pilot M c)
    (hc:c < 65536) (hj:j < 68096) :
    ∃ t:St,Applied M t.M c j ∧
      Scan.turns I (8+cost c (c+1)) s=decS 200 (semXIR I Solve.z104.ir t):=by
  have ⟨hs,hd,h1,h2,h3,_⟩:=h
  have hr:=start I hc hj hs h1 h2 h3 hd
  have ht:=(h.pilot hp).enter hr
  obtain ⟨t,hy,he⟩:=finish_column I (hr.begin ht hc) (ht.count hr.phase) ht.half hc (by lia)
  rw [turns_add]
  exact ⟨t,apply_result h hr hy hp hc hj,he⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderApply
section SourceHybridDecoderSelectRow
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 700000
set_option maxRecDepth 5100
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
def Same (M N:Mem) := ∀ i,stable i→ rd N i=rd M i
theorem Same.trans (h:Same M N) (g:Same N P):Same M P :=
  fun _ hi => (g _ hi).trans (h _ hi)
theorem Same.of_scan (h:Scan.Same M N):Same M N:=fun i hi => h i hi.2.2
theorem Same.high (h:Same M N) (a:Nat) (ha:65536≤a):rd N a=rd M a :=
  h a (by unfold stable Spare.out Spare.extra Scan.Safe Scan.Free;omega)
theorem Same.copy (h:Same M N) (hp:Pilot M c) (hv:Ready N):Pilot N c :=
  hp.copy hv (fun a ha => h _ (stableReg ha))
theorem Same.first (h:Same M N) (hd:FirstSpare M c d):FirstSpare N c d:=hd.copy h.high
theorem Same.count (h:Same M N):rd N 6006=rd M 6006 :=
  h _ (by unfold stable Spare.out Spare.extra Scan.Safe Scan.Free;decide)
theorem install_pilot (hi:Spare.Installed M N c d n) (h:Pilot M c):Pilot N c :=
  h.copy hi.ready (fun _ ha => installedReg hi (.inl ha))
theorem call_dummy (I:Array Word) (h:Pilot s.M c) (hd:FirstSpare s.M c d)
    (hc:c < 65536) (hn:rd s.M 6006=toWord n) (hn':n < 6) :
    ∃ x y:St,Same s.M x.M∧Spare.Installed x.M y.M c d n∧Pilot y.M c∧Call y.M c d ∧
      Scan.turns I (Spare.steps c d) (decS 200 (semXIR I Solve.z82.ir s)) =
        decS 200 (semXIR I Solve.z83.ir y):=by
  obtain ⟨hh,hf⟩:=launch I h hd
  obtain ⟨t,ht,he⟩:=Spare.finish I hh hd.1
  have hg:Same s.M t.M :=
    fun i hi => (ht.frame i hi.1).trans (hf i hi.1 hi.2.1)
  have hp:=hg.copy h ht.data.state.ready
  obtain ⟨hr,hw,ha⟩:=Spare.invoke I hd.2.1 ht.idx hp.n hp.ready
  let x:=semXIR I (.blk [.op .eq 6018 6049 6001]) t
  let y:=semXIR I Spare.plant.ir x
  have hv:Same s.M x.M:=hg.trans (fun i hi => hw _ hi.1.1.2.2.2)
  have hp':=hv.copy h hr
  have hx:Spare.Data x.M c d:=ht.data.move hr (fun i hi => hw _ hi.1.2.2.2)
  have hidx:rd x.M 6049=toWord d:=(hw _ (by decide)).trans ht.idx
  have hi:Spare.Installed x.M y.M c d n:=Spare.plant_ok I hx hd.2.1 hc hidx
    (hv.count.trans hn) hp'.dummies hn' ((hw _ (by decide)).trans ht.ptr) hp'.diag.sh
  have hp'':=install_pilot hi hp'
  have hk:rd y.M 6049=toWord d :=
    (hi.keep _ (by decide) (by decide) (by decide) (by decide)
      (by unfold Spare.slot;exact Bounds.before (by decide)) (by unfold Scan.cell matrixBase;lia)).trans hidx
  refine ⟨x,y,hv,hi,hp'',hp''.call hk,?_⟩
  rw [he,ha,Spare.split_plant]
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderSelectRow
section SourceHybridDecoderExecute
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Eliminate
set_option maxHeartbeats 740000
set_option maxRecDepth 5600
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
theorem Same.index (h:Same M N) (i:Nat):Scan.Index N i=Scan.Index M i :=
  h.high _ (by unfold Scan.idAddr;exact Bounds.step (by decide))
theorem Same.scalar (h:Same M N) (i k:Nat):Scan.scalar N i k=Scan.scalar M i k:=by
  unfold Scan.scalar lane
  rw [h.high _ (by unfold matrixBase;exact Bounds.offset (by decide))]
variable {E:Type} [Field E] [DecidableEq E] {r:Fin 68090→Row E (k+1)}
omit [DecidableEq E] in
theorem Same.reflects (h:Same M N) (hg:Scan.Reflects M c r):Scan.Reflects N c r:=by
  refine ⟨?_,?_,?_⟩
  · simpa only [h.index] using hg.bound
  · simpa only [Scan.Hit,h.index,h.scalar] using hg.source
  · simpa only [Scan.Hit,h.index,h.scalar] using hg.coverage
def Pick (M:Mem) (c n:Nat) (r:Fin 68090→Row E (k+1)) (j extra:Nat) (P:Mem):Prop :=
  match mark r with
  | some u => extra=0∧Scan.Hit M c 68096 j∧Scan.Index M j=toWord u.val∧Same M P
  | none => extra=Spare.steps c j∧FirstSpare M c j ∧
     (∀ i,c≤ i→i < 68096→Scan.scalar M i c=0) ∧
      ∃ x:Mem,Same M x∧Spare.Installed x P c j n
def Have (M:Mem) (c n:Nat) (r:Fin 68090→Row E (k+1)):Prop :=
  mark r=none→n < 6 ∧ ∃ j,FirstSpare M c j
set_option linter.constructorNameAsVariable false in
theorem choose_row (I:Array Word) (h:Pilot s.M c) (hc:c < 65536)
    (hv:Same M s.M) (hn:rd M 6006=toWord n)
    (hd:Have M c n r) (hs:Scan.Selected s.M c r) :
    ∃ j extra,c≤j∧j < 68096∧extra≤Scan.steps c ∧
      ∃ y:St,Pilot y.M c∧Pick M c n r j extra y.M ∧
        Started y.M (Scan.turns I extra (decS 200 (semXIR I Solve.z84.ir s))).M c j:=by
  let x:=semXIR I decideIR.ir s
  obtain ⟨hx,hi,hf,he⟩:=select_branch I h
  have hm:=hv.trans (Same.of_scan hf)
  change Same M x.M at hm
  unfold Scan.Selected at hs
  cases hr:mark r with
  | none =>
    rw [hr] at hs
    obtain ⟨hn',j,hj⟩:=hd hr
    obtain ⟨z,y,hz,hy,hp,hc',hw⟩:=call_dummy I hx (hm.first hj) hc (hm.count.trans hn) hn'
    refine ⟨j,Spare.steps c j,hj.1,hj.2.1,Spare.steps_le hj.1 hj.2.1,y,hp,?_,?_⟩
    · unfold Pick; rw [hr]
      exact ⟨rfl,hj,fun i hl hu => (hv.scalar i c).symm.trans (hs.2 i hl hu),z.M,hm.trans hz,hy⟩
    rw [he,ite_eq_left hs.1,hw]
    exact (call_swap I hc' hc hj.2.1).dec
  | some u =>
    rw [hr] at hs
    obtain ⟨j,hj,hg,hu⟩:=hs
    have hbound:=hg.2.1
    have hneq:rd s.M 5121≠Scan.NoneID:=by
      rw [hj,Scan.NoneID]
      intro e
      have ht:=congrArg BitVec.toNat e
      rw [toNat_toWord (Nat.lt_trans hbound (by decide)),toNat_toWord (by decide)] at ht
      lia
    refine ⟨j,0,hg.1,hbound,Nat.zero_le _,x,hx,?_,?_⟩
    · unfold Pick; rw [hr]
      exact ⟨rfl,⟨hg.1,hbound,fun hp => hg.2.2 ((hv.scalar j c).trans hp)⟩,(hv.index j).symm.trans hu,hm⟩
    rw [he,ite_eq_right hneq,Scan.turns,iterL]
    exact (call_swap I (hx.call (hi.trans hj)) hc hbound).dec
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderExecute
section SourceHybridDecoderStage
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Eliminate
set_option maxHeartbeats 850000
set_option maxRecDepth 5900
attribute [local irreducible] semXIR entryK Scan.Selected Quad.Eliminate.mark
variable {M N P:Mem} {s t:St} {I:Array Word} {j c i a b n k d:Nat}
variable {E:Type} [Field E] [DecidableEq E] {r:Fin 68090→Row E (k+1)}
theorem Pilot.ready_copy (h:Pilot M c) (hs:Same M N) (hi:Inv N) (hu:2^34≤N.size) :
    Ready N:=by
  have hg (a:Nat) (ha:Tiny.frozen a) :=
    hs a (by unfold Tiny.frozen at ha;unfold stable Spare.out Spare.extra Scan.Safe Scan.Free;omega)
  refine ⟨hi,hu,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [hg _ (by unfold Tiny.frozen;decide)]
  · exact h.ready.one
  · exact h.ready.r31
  · exact h.ready.r33
  · exact h.ready.m1
  · exact h.ready.m2
  · exact h.ready.zero
  · exact h.ready.rot
  · exact h.ready.mask
  · exact h.ready.five
def columnCost (c:Nat):=Scan.steps c + Scan.steps c + (8 + cost c (c+1))
set_option linter.constructorNameAsVariable false in
theorem stage (I:Array Word) (h:Pilot s.M c) (hc:c < 65536)
    (hs:Scan.Scanning s.M c c) (hr:Scan.Reflects s.M c r)
    (hn:rd s.M 6006=toWord n) (hd:Have s.M c n r) :
    ∃ j extra,c≤j∧j < 68096∧extra≤Scan.steps c ∧
      ∃ (y:Mem) (z:St),Pick s.M c n r j extra y∧Applied y z.M c j ∧
        Scan.turns I ((Scan.steps c + extra)+(8+cost c (c+1))) s =
          decS 200 (semXIR I Solve.z104.ir z):=by
  obtain ⟨t,hf,ht,he⟩:=Scan.complete I hs hc le_rfl (Nat.lt_trans hc (by decide))
  have hg:=Same.of_scan hf
  have hp:=hg.copy h (h.ready_copy hg ht.inv ht.room)
  have hx:Scan.Selected t.M c r := @Scan.select t.M c E _ _ k 68090 r (by decide) ht.best (@Same.reflects s.M t.M c k E _ r hg hr)
  obtain ⟨j,extra,hj,hj',hb,y,hy,hs',hz⟩ := @choose_row s.M t c n k E _ _ r I hp hc hg hn hd hx
  obtain ⟨z,hu,hw⟩:=run_update I hz hy hc hj'
  refine ⟨j,extra,hj,hj',hb,y.M,z,hs',hu,?_⟩
  rw [turns_add,turns_add I s,he]
  exact hw
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderStage
section SourceHybridDecoderLaunch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c:Nat}
def initWords (M:Mem):Static.Sheet:=fun i => some (rd M i)
def prime:List Prim:=[.op .sub 6033 6001 6041,.op .and 6043 6080 3006,.op .shl 6043 6043 5205,
    .op .mul 6046 6041 6040,.op .add 6046 6046 6000,.op .shr 6052 6041 3006,.op .add 6046 6046 6052,
    .op .xor 6049 6041 3015,.op .xor 6047 6046 3015,.op .xor 6048 6033 3015,.const 5150 1,
    .op .xor 5120 6001 3015,.op .xor 5121 6001 3015,.op .add 5122 6004 6041]
def pos (M:Mem) :=
  XOp.add.eval (XOp.add.eval (XOp.mul.eval (rd M 6041) (rd M 6040)) (rd M 6000))
    (XOp.shr.eval (rd M 6041) (rd M 3006))
def free (i:Nat):=256≤ i∧i≠6033∧i≠6043∧i≠6046∧i≠6052∧i≠6049∧i≠6047 ∧
    i≠6048∧i≠5150∧i≠5120∧i≠5121∧i≠5122
structure Raw (M N:Mem):Prop where
  height:rd N 6033=XOp.sub.eval (rd M 6001) (rd M 6041)
  shift:rd N 6043=XOp.shl.eval (XOp.and.eval (rd M 6080) (rd M 3006)) (rd M 5205)
  cell:rd N 6046=pos M
  idx:rd N 6049=XOp.xor.eval (rd M 6041) (rd M 3015)
  here:rd N 6047=XOp.xor.eval (pos M) (rd M 3015)
  count:rd N 6048=XOp.xor.eval (XOp.sub.eval (rd M 6001) (rd M 6041)) (rd M 3015)
  active:rd N 5150=1
  best:rd N 5120=XOp.xor.eval (rd M 6001) (rd M 3015)
  bestj:rd N 5121=XOp.xor.eval (rd M 6001) (rd M 3015)
  atId:rd N 5122=XOp.add.eval (rd M 6004) (rd M 6041)
  keep : ∀ i,free i→ rd N i=rd M i
theorem raw (M:Mem) (h:Ready M):Raw M (runPrims prime M):=by
  have hs:=h.size
  have hm:Static.known M (initWords M):=fun _ _ he => Option.some.inj he
  have hr:=hm.block prime (by
    intro f hf
    have hl:f.dst < 65536 :=
      (show ∀ p∈prime,p.dst < 65536 by decide +kernel) f hf
    lia)
  refine ⟨hr.get rfl,hr.get rfl,hr.get rfl,hr.get rfl,hr.get rfl,hr.get rfl,hr.get rfl,hr.get rfl,
    hr.get rfl,hr.get rfl,?_⟩
  intro i hi
  exact rd_runPrims_of_not_writes (ps:=prime) (i:=i)
    (by unfold free at hi;simp [prime,Prim.dst];lia) M
theorem shift_get (c:Nat) :
    XOp.shl.eval (XOp.and.eval (toWord (c%64)) 1) 5=toWord (Scan.shift c):=by
  have hx : ∀ i:Fin 64,XOp.shl.eval (XOp.and.eval (toWord i.val) 1) 5=toWord (Scan.shift i.val):=by
    decide +kernel
  have hz:=hx ⟨c%64,by lia⟩
  simp only [Scan.shift] at hz ⊢
  rw [show c%64%2=c%2 by lia] at hz
  exact hz
structure Launch (M:Mem) (sp c:Nat):Prop extends Const M where
  on:rd M 6011=1
  active:rd M 6012=0
  stack:rd M 6010=toWord sp
  low:7000≤sp
  high:sp+8≤65536
  column:rd M 6041=toWord c
  number:rd M 6080=toWord (c%64)
  remain:rd M 6085=toWord (64-c%64)
theorem Launch.pos (h:Launch M sp c) (hc:c < 65536):Control.pos M=toWord (Scan.cell c c):=by
  rw [Control.pos,h.base,h.column,h.stride,h.ready.one,Pivot.row_pointer]
  rw [show (1:Word)=toWord 1 by rfl,shr_toWord (Nat.lt_trans hc (by decide)) (by decide)]
  exact toWord_add _ _
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderLaunch
section SourceHybridDecoderPrime
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 720000
set_option maxRecDepth 5600
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c:Nat}
theorem Launch.move (h:Launch M sp c) (hv:Ready N)
    (hf : ∀ i,protectedReg i∨i=6011∨i=6012∨i=6010∨i=6041 ∨
      i=6080∨i=6085→ rd N i=rd M i):Launch N sp c :=
  ⟨h.toConst.move hv (fun i hi => hf _ (.inl hi)),
   (hf _ (.inr (by decide))).trans h.on,(hf _ (.inr (by decide))).trans h.active,
   (hf _ (.inr (by decide))).trans h.stack,h.low,h.high,(hf _ (.inr (by decide))).trans h.column,
   (hf _ (.inr (by decide))).trans h.number,(hf _ (.inr (by decide))).trans h.remain⟩
structure Started (M:Mem) (sp c:Nat):Prop extends Launch M sp c where
  pilot:Pivot.Pilot M c
  scan:Scan.Scanning M c c
theorem Raw.end_points (h:Raw M N) (hv:Ready N) (hp:Launch M sp c) (hc:c < 65536) :
    Started N sp c:=by
  have ht:=hp.move hv (fun i hi => h.keep _ (by unfold free;unfold protectedReg at hi;omega))
  have hh:XOp.sub.eval (rd M 6001) (rd M 6041)=toWord (68096-c):=by
    rw [hp.rows,hp.column,sub_toWord (by decide) (by lia)]
  have hs:rd N 6043=toWord (Scan.shift c):=by
    rw [h.shift,hp.number,hp.ready.one,hp.ready.five,shift_get]
  have hx:rd N 6046=toWord (Scan.cell c c):=h.cell.trans (hp.pos hc)
  have h0:rd N 5120=Scan.NoneID:=by
    rw [h.best,hp.ready.zero,XOp.eval,Scan.word_xor,hp.rows];rfl
  have h1:rd N 5121=Scan.NoneID:=by
    rw [h.bestj,hp.ready.zero,XOp.eval,Scan.word_xor,hp.rows];rfl
  have hm:Pivot.Diag N c:=⟨hx,hs,ht.idx 63 (by decide),ht.number,h.height.trans hh,ht.stride⟩
  have hf:Scan.Flags N:=⟨ht.on,ht.active,h.active,ht.idx 0 (by decide),ht.idx 1 (by decide)⟩
  refine ⟨ht,⟨hv,ht.on,ht.active,fun i hi => ht.idx _ (by lia),ht.column,ht.base,ht.ids,hm,ht.rows,ht.actual,
    ht.spare,ht.idx 32 (by decide)⟩,⟨hv.inv,hv.size,hf,⟨?_,?_,?_,?_,hs,hv.mask,ht.stride,hv.one,hv.zero⟩,?_⟩⟩
  · rw [h.here,hp.ready.zero,XOp.eval,Scan.word_xor,hp.pos hc]
  · rw [h.atId,hp.ids,hp.column]
    exact toWord_add _ _
  · rw [h.idx,hp.ready.zero,XOp.eval,Scan.word_xor,hp.column]
  · rw [h.count,hh,hp.ready.zero,XOp.eval,Scan.word_xor]
  rw [h0,h1]
  exact Scan.begin_best _ _
theorem ready_dec {s:St} (h: Ready s.M):Ready (decS 200 s).M :=
  h.set (by decide) (by unfold Tiny.frozen;decide)
theorem prime_ok (I:Array Word) (h:Launch s.M sp c) (hc:c < 65536) :
    let t:=decS 200 (semXIR I Solve.z47.ir s)
    Started t.M sp c∧Frame s.M t.M:=by
  have he:(semXIR I Solve.z47.ir s).M=runPrims prime s.M:=by
    rw [show Solve.z47=Op.block prime from rfl,Op.ir,semXIR]
  let t:=decS 200 (semXIR I Solve.z47.ir s)
  have hx:Ready t.M:=by
    apply ready_dec
    rw [he]
    exact h.ready.block (by simp +decide [prime,Prim.dst,Tiny.frozen])
  have hr:=raw s.M h.ready
  have hf (i:Nat) (hi:256≤ i):rd t.M i=rd (runPrims prime s.M) i:=by
    unfold t;rw [rd_decS (Bounds.apart hi),he]
  have hg:Raw s.M t.M:=by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try rw [hf _ (by decide)]
    · exact hr.height
    · exact hr.shift
    · exact hr.cell
    · exact hr.idx
    · exact hr.here
    · exact hr.count
    · exact hr.active
    · exact hr.best
    · exact hr.bestj
    · exact hr.atId
    intro i hi
    exact (hf _ (by unfold free at hi;exact hi.1)).trans (hr.keep i hi)
  exact ⟨hg.end_points hx h hc,fun i hi => hg.keep i (by unfold stable at hi;unfold free;omega)⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderPrime
section SourceHybridDecoderIncrement
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 670000
set_option maxRecDepth 5200
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c:Nat}
def bump:=Op.block [.op .add 6041 6041 3006,.op .add 6080 6080 3006,.op .sub 6085 6085 3006]
def afterOp:=Op.branch 6085 Solve.z47 Solve.z103
structure Bumped (M:Mem) (sp c:Nat):Prop extends Const M where
  on:rd M 6011=1
  active:rd M 6012=0
  stack:rd M 6010=toWord sp
  low:7000≤sp
  high:sp+8≤65536
  column:rd M 6041=toWord (c+1)
  number:rd M 6080=toWord (c%64+1)
  remain:rd M 6085=toWord (63-c%64)
theorem increment (I:Array Word) (h:Launch s.M sp c) :
    let t:=semXIR I bump.ir s
    Bumped t.M sp c∧Frame s.M t.M ∧
      semXIR I Solve.z104.ir s=semXIR I afterOp.ir t:=by
  let t:=semXIR I bump.ir s
  have hs:=h.ready.size
  have hv:Ready t.M:=by
    unfold t;rw [bump,Op.ir,semXIR];exact h.ready.block (by simp +decide [Prim.dst,Tiny.frozen])
  have hf (i:Nat) (hi:quiet i):rd t.M i=rd s.M i:=by
    simp (disch:=unfold quiet at hi;omega) only [t,bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have ht:=h.toConst.move hv (fun i hi => hf _ (by unfold protectedReg at hi;unfold quiet;lia))
  refine ⟨⟨ht,(hf _ (by unfold quiet;decide)).trans h.on,(hf _ (by unfold quiet;decide)).trans h.active,
    (hf _ (by unfold quiet;decide)).trans h.stack,h.low,h.high,?_,?_,?_
    ⟩,fun i hi => hf _ (by unfold stable at hi;unfold quiet;lia),?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.column,h.ready.one]
    exact toWord_add c 1
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.number,h.ready.one]
    exact toWord_add (c%64) 1
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.remain,h.ready.one]
    rw [show (1:Word)=toWord 1 by rfl,sub_toWord (Bounds.diff (by decide)) (by lia),
      show 64-c%64-1=63-c%64 by lia]
  rw [Solve.z104,Op.ir,semXIR_seq];rfl
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderIncrement
section SourceHybridDecoderAfter
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 670000
set_option maxRecDepth 5100
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z:Nat}
theorem exit_panel (I:Array Word) (h:Const s.M)
    (ho:rd s.M 6011=1) (ha:rd s.M 6012=0)
    (hp:rd s.M 6010=toWord sp) (hl:7000≤sp) (hu:sp+8≤65536) :
    let t:=semXIR I Solve.z103.ir s
    Popped t.M sp∧Frame s.M t.M:=by
  let x:St:=⟨s.M.setIfInBounds 5150 0,s.o⟩
  have hs:=h.ready.size
  have hf (i:Nat) (hi:i≠5150):rd x.M i=rd s.M i:=rd_set_ne (Ne.symm hi)
  have hx:Run x.M sp:=⟨h.move (h.ready.set (by decide) (by unfold Tiny.frozen;decide))
    (fun i hi => hf _ (by unfold protectedReg at hi;lia)),
    (hf _ (by decide)).trans ho,(hf _ (by decide)).trans ha,rd_set_self (Bounds.below hs),
    (hf _ (by decide)).trans hp,hl,hu⟩
  have hg:Frame s.M x.M:=fun i hi => hf _ (by unfold stable at hi;lia)
  have he:semXIR I Solve.z103.ir s=semXIR I Solve.z55.ir x:=by
    simp only [Solve.z103,Solve.z55,x,Op.ir,semXIR,runPrims_cons,Prim.run]
  rw [he]
  exact ⟨(pop I hx).1,hg.trans (pop I hx).2⟩
theorem exit_last (I:Array Word) (h:Bumped s.M sp a) (hrem:a%64=63) :
    let t:=decS 200 (semXIR I afterOp.ir s)
    Popped t.M sp∧Frame s.M t.M:=by
  have hz:rd s.M 6085=0:=h.remain.trans (by rw [hrem];rfl)
  obtain ⟨ht,hf⟩:=exit_panel I h.toConst h.on h.active h.stack h.low h.high
  rw [afterOp,Op.ir,semXIR,hz,ite_eq_left rfl]
  exact ⟨⟨ht.toConst.move (ht.ready.set (by decide) (by unfold Tiny.frozen;decide))
      (fun i hi => rd_decS (by unfold protectedReg at hi;lia) _),
    (rd_decS (by decide) _).trans ht.on,(rd_decS (by decide) _).trans ht.active,
    (rd_decS (by decide) _).trans ht.mode,(rd_decS (by decide) _).trans ht.stack⟩,
    hf.trans (fun i hi => rd_decS (by unfold stable at hi;lia) _)⟩
theorem next_col (I:Array Word) (h:Bumped s.M sp a) (hrem:a%64 < 63) (ha:a+1 < 65536) :
    let t:=decS 200 (semXIR I afterOp.ir s)
    Started t.M sp (a+1)∧Frame s.M t.M:=by
  have hz:rd s.M 6085≠0:=by
    rw [h.remain]
    intro e
    have he:=congrArg BitVec.toNat e
    rw [toNat_toWord (Bounds.diff (by decide))] at he
    change 63-a%64=0 at he;lia
  have hv:Launch s.M sp (a+1):=by
    refine ⟨h.toConst,h.on,h.active,h.stack,h.low,h.high,h.column,?_,?_⟩
    · rw [h.number,show (a+1)%64=a%64+1 by lia]
    rw [h.remain,show 64-(a+1)%64=63-a%64 by lia]
  rw [afterOp,Op.ir,semXIR,ite_eq_right hz]
  exact prime_ok I hv ha
theorem lu_leaf (I:Array Word) (h:Run s.M sp) (hi:Instr s.M sp 0 a b 64 p x y z)
    (ha:a < 65536) (he:a%64=0) :
    let t:=decS 200 (semXIR I Solve.z116.ir s)
    Started t.M sp a∧Frame s.M t.M:=by
  obtain ⟨t,ht,hl,hf,hw⟩:=fetch I h hi (by decide)
  obtain ⟨hu,hg,hq⟩:=begin_leaf I ht hl.start
  have hv:rd (semXIR I leafStart.ir t).M 6023=toWord 0 :=
    (hg _ (by unfold quiet;decide)).trans hl.kind
  have hs:Frame t.M (semXIR I leafStart.ir t).M :=
    fun i hi => hg _ (by unfold stable at hi;unfold quiet;omega)
  have hj:Launch (semXIR I leafStart.ir t).M sp a :=
    ⟨hu.toConst,hu.on,hu.active,hu.stack,hu.low,hu.high,hu.row,by rw [he];exact hu.left,
      by rw [he];exact hu.width⟩
  rw [hw,ite_eq_left rfl,hq,semXIR,hv,ite_eq_left (by rfl)]
  exact ⟨(prime_ok I hj ha).1,hf.trans (hs.trans (prime_ok I hj ha).2)⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderAfter
section SourceHybridDecoderSingle
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Eliminate
set_option maxHeartbeats 670000
set_option maxRecDepth 5600
attribute [local irreducible] semXIR entryK Scan.Selected Quad.Eliminate.mark
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c:Nat}
variable {E:Type} [Field E] [DecidableEq E] {r:Fin 68090→Row E (k+1)}
theorem preserved {i:Nat} (hi:holds i) :
    Pivot.stable i∧Pivot.fixed i∧i < 65536:=(Pivot.preservedRegs (.inr hi)).1
theorem picked (h:Pivot.Pick M c n r j x N) (i:Nat) (hi:holds i) :
    rd N i=rd M i:=by
  have hl:=(preserved hi).1
  unfold Pivot.Pick at h
  split at h
  · exact h.2.2.2 i hl
  obtain ⟨T,hT,hN⟩:=h.2.2.2
  exact (Pivot.installedReg hN (.inr hi)).trans (hT i hl)
theorem preserved_after (h:Launch M sp c) (hc:Pivot.Pick M c n r j x N)
    (hp:Pivot.Applied N P c j):Launch P sp c:=by
  apply h.move hp.pilot.ready
  intro i hi
  obtain ⟨_,ha,hl⟩:=preserved hi
  have he:Pivot.elsewhere i :=
    ⟨.inl (lt_trans hl (by unfold matrixBase;decide)),.inl (lt_trans hl (by unfold Scan.idAddr;decide))⟩
  exact (hp.frame i ha he).trans (picked hc i hi)
structure Shift (M N:Mem) (c n k:Nat) (r:Fin 68090→Row E (k+1)):Prop where
  step : ∃ j extra P Q,c≤j∧j < 68096∧extra≤Scan.steps c ∧
    Pivot.Pick M c n r j extra P∧Pivot.Applied P Q c j∧Frame Q N
theorem one (I:Array Word) (h:Started s.M sp c) (hc:c < 65536)
    (hr:Scan.Reflects s.M c r) (hn:rd s.M 6006=toWord n) (hd:Pivot.Have s.M c n r) :
    ∃ ticks,ticks≤Pivot.columnCost c ∧
      ∃ t:St,Bumped t.M sp c∧Shift s.M t.M c n k r ∧
      Scan.turns I ticks s=decS 200 (semXIR I afterOp.ir t):=by
  obtain ⟨j,u,hj,hj',hu,y,z,hp,ha,he⟩:=Pivot.stage I h.pilot hc h.scan hr hn hd
  obtain ⟨ht,hf,hw⟩:=increment I (preserved_after h.toLaunch hp ha)
  refine ⟨((Scan.steps c + u)+(8+Pivot.cost c (c+1))),?_,semXIR I bump.ir z,ht,⟨j,u,y,z.M,hj,hj',hu,hp,ha,hf⟩,?_⟩
  · unfold Pivot.columnCost
    exact Nat.add_le_add_right (Nat.add_le_add_left hu _) _
  rw [he,hw]
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderSingle
section SourceHybridDecoderLeaf
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Eliminate
set_option maxHeartbeats 820000
set_option maxRecDepth 5600
attribute [local irreducible] semXIR entryK Scan.Selected Quad.Eliminate.mark
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c:Nat}
variable {E:Type} [Field E] [DecidableEq E]
structure Progress (E:Type) [Field E] [DecidableEq E] (a:Nat) (G:Nat→Mem→Prop):Prop where
  move : ∀ c M N,a≤c→c≤a+64→G c M→Frame M N→G c N
  step : ∀ c M,a≤c→c < a+64→G c M →
    ∃ k n,∃ r:Fin 68090→Row E (k+1),Scan.Reflects M c r ∧
      rd M 6006=toWord n∧Pivot.Have M c n r ∧
      ∀ N,Shift M N c n k r→G (c+1) N
def quota (a i:Nat):=i*(8+2*((68096-a+4095)/4096)) +
  min i 32 * ((68096-a+39)/40) + (i-32)*((68096-a+79)/80)
theorem quota_mono {a b:Nat} (h:a≤b) (d e:Nat) :
    (68096-b+d)/e≤(68096-a+d)/e :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.sub_le_sub_left h _) d)
theorem within {i:Nat} (hi:i < 64) (ha:a%64=0) :
    quota a i + Pivot.columnCost (a+i)≤quota a (i+1):=by
  have he:(a+i)%64=i:=by rw [Nat.add_mod,ha,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hi]
  have hu:=quota_mono (Nat.le_add_right a i) 4095 4096
  have hv:=quota_mono (Bounds.step (Nat.le_add_right a i) (b:=1)) 39 40
  have hw:=quota_mono (Bounds.step (Nat.le_add_right a i) (b:=1)) 79 80
  unfold quota Pivot.columnCost Scan.steps Pivot.cost Pivot.left
  rw [he,Nat.add_mul,one_mul]
  by_cases hh:i < 32
  · rw [ite_eq_right (by clear * - hh;lia),min_eq_left hh.le,min_eq_left hh,
      Nat.sub_eq_zero_of_le hh.le,Nat.sub_eq_zero_of_le hh,zero_mul,Nat.add_mul,one_mul]
    clear * - hu hv;lia
  have h32:=Nat.le_of_not_lt hh
  rw [ite_eq_left (by clear * - h32;lia),min_eq_right h32,min_eq_right (Bounds.step h32),
      show i+1-32=i-32+1 by clear * - h32;lia,Nat.add_mul,one_mul]
  clear * - hu hw;lia
variable {G:Nat→Mem→Prop}
theorem leaf_prefix (I:Array Word) (g:Progress E a G) (ha:a%64=0) (hu:a+64≤65536)
    (h:Started s.M sp a) (hg:G a s.M) (i:Nat) (hi:i < 64) :
    ∃ ticks≤quota a i,Started (Scan.turns I ticks s).M sp (a+i) ∧
      G (a+i) (Scan.turns I ticks s).M:=by
  induction i with
  | zero => exact ⟨0,Nat.zero_le _,h,hg⟩
  | succ i ih =>
    obtain ⟨m,hm,hs,hv⟩:=ih (by lia)
    obtain ⟨k,n,r,hr,hn,hd,hp⟩:=g.step _ _ (Nat.le_add_right _ _) (by lia) hv
    obtain ⟨v,hw,t,hb,hq,he⟩:=one I hs (by lia) hr hn hd
    obtain ⟨ht,hf⟩:=next_col I hb (by lia) (by lia)
    refine ⟨m+v,(Nat.add_le_add hm hw).trans (within (by lia) ha),?_⟩
    rw [Pivot.turns_add,he]
    exact ⟨ht,g.move _ _ _ (Nat.le_add_right _ _) (by lia) (hp _ hq) hf⟩
theorem panel_run (I:Array Word) (g:Progress E a G) (ha:a%64=0) (hu:a+64≤65536)
    (h:Run s.M sp) (hi:Instr s.M sp 0 a b 64 p x y z) (hg:G a s.M) :
    ∃ ticks≤Cycles.panel (68096-a),Popped (Scan.turns I ticks s).M sp ∧
      G (a+64) (Scan.turns I ticks s).M:=by
  obtain ⟨hs,hf⟩:=lu_leaf I h hi (by lia) ha
  obtain ⟨m,hm,ht,hv⟩:=leaf_prefix I g ha hu hs (g.move _ _ _ (Nat.le_refl _) (Nat.le_add_right _ _) hg hf) 63 (by decide)
  obtain ⟨k,n,r,hr,hn,hd,hp⟩:=g.step _ _ (Nat.le_add_right _ _) (by lia) hv
  obtain ⟨v,hw,t,hb,hq,he⟩:=one I ht (by lia) hr hn hd
  obtain ⟨ht',hf'⟩:=exit_last I hb (by lia)
  have hu':m+v≤quota a 64:=(Nat.add_le_add hm hw).trans (within (by decide) ha)
  refine ⟨1+(m+v),?_,?_⟩
  · unfold Cycles.panel
    unfold quota at hu'
    simp only [show min 64 32=32 by decide,show 64-32=32 by decide] at hu'
    lia
  rw [Pivot.turns_add,Pivot.turns_add]
  change Popped (Scan.turns I v (Scan.turns I m (decS 200 (semXIR I Solve.z116.ir s)))).M sp∧_
  rw [he]
  refine ⟨ht',?_⟩
  change G (a+64) (Scan.turns I v (Scan.turns I m (decS 200 (semXIR I Solve.z116.ir s)))).M
  rw [he]
  exact g.move _ _ _ (Nat.le_add_right _ _) (Nat.le_refl _) (hp _ hq) hf'
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderLeaf
section SourceSeparateTriAdvanceFrame
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {ty x y:Nat}
structure Pushed (M N:Mem) (sp ty a b n p x y z ty' a' b':Nat):Prop where
  run:Control.Run N (sp+8)
  parent:Control.Instr N sp ty a b n (p+1) x y z
  child:Control.Instr N (sp+8) ty' a' b' (n/2) 0 0 0 0
  frame : ∀ v,Control.stable v→(v<sp∨sp+16≤v)→ rd N v=rd M v
def mark:Op := .seq (.block [.op .add 6027 6010 5204,.op .add 6019 6019 3006]) (.store 6027 6019)
def moveStack:XIR := .blk [.op .add 6010 6010 5208,.op .xor 6027 6010 3015]
def saved (v:Nat):=256≤v∧v≠6019∧v≠6027
structure Marked (M N:Mem) (sp p:Nat):Prop where
  run:Control.Run N sp
  value:rd N (sp+4)=toWord (p+1)
  keep : ∀ v,saved v→v≠sp+4→ rd N v=rd M v
theorem Marked.parent (h:Marked M N sp p)
    (hs:Control.Instr M sp ty a b n p x y z) :
    Control.Instr N sp ty a b n (p+1) x y z:=by
  have hl:=h.run.low
  refine ⟨?_,?_,?_,?_,h.value,?_,?_,?_⟩
  all_goals rw [h.keep _ (by unfold saved;lia) (by lia)]
  · exact hs.kind
  · exact hs.start
  · exact hs.target
  · exact hs.width
  · exact hs.ix
  · exact hs.iy
  · exact hs.iz
attribute [local irreducible] semXIR
theorem mark_raw (I:Array Word) (h:Control.Run s.M sp)
    (hp:rd s.M 6019=toWord p) :
    let t:=semXIR I mark.ir s
    Inv t.M∧t.M.size=s.M.size∧rd t.M (sp+4)=toWord (p+1) ∧
      ∀ v,saved v→v≠sp+4→ rd t.M v=rd s.M v:=by
  let ps:List Prim:=[.op .add 6027 6010 5204,.op .add 6019 6019 3006]
  let u:=semXIR I (.blk ps) s
  have hh:=h.ready.size
  have ha:rd u.M 6027=toWord (sp+4):=by
    unfold u;rw [semXIR]
    have h':rd s.M 5204=toWord 4:=h.idx 4 (by decide)
    simp (disch:= first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hh;decide))) only
      [ps,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.stack,h']
    exact toWord_add _ _
  have hb:rd u.M 6019=toWord (p+1):=by
    simp (disch:= first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hh;decide))) only
      [u,ps,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hp,h.ready.one]
    exact toWord_add _ 1
  have hs:Tiny.Ready u.M:=by
    unfold u;rw [semXIR];exact h.ready.block (by simp +decide [ps,Tiny.frozen,Prim.dst])
  have hl:=h.low
  have hu:=h.high
  have hm:=hs.size
  obtain ⟨hw,hk,hi⟩:=store_sem I u hs.inv (p:=6027) (v:=6019) (by decide) (by decide)
    ha (by unfold regs;exact Nat.le_trans (by decide) (Bounds.step hl)) (by lia) (by lia)
  have he:semXIR I mark.ir s=semXIR I (.store 6027 6019) u:=by
    rw [mark,Op.ir,semXIR_seq];rfl
  refine ⟨inv_sem I (P:=mark.ir) (by simp [mark,Op.ir,WF,Prim.dst,cTmp]) h.ready.inv,size_sem I _ _,?_,?_⟩
  · rw [he];exact hw.trans hb
  intro v hv hx
  rw [he]
  unfold saved at hv
  refine (hk v hx (by unfold cTmp;exact Bounds.above hv.1)).trans ?_
  simp (disch:=omega) only [u,ps,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem mark_ok (I:Array Word) (h:Control.Run s.M sp)
    (hp:rd s.M 6019=toWord p):Marked s.M (semXIR I mark.ir s).M sp p:=by
  obtain ⟨hi,hs,hv,hf⟩:=mark_raw I h hp
  have hl:=h.low
  have hr:=h.ready.move hi hs (fun v hv => hf v
    (by unfold saved;unfold Tiny.frozen at hv;lia) (by unfold Tiny.frozen at hv;lia))
  have hu:=h.toConst.move hr (fun v hv => hf v
    (by unfold saved;unfold Control.protectedReg at hv;lia)
    (by unfold Control.protectedReg at hv;lia))
  exact ⟨⟨hu,(hf _ (by unfold saved;decide) (Bounds.apart (Bounds.step hl))).trans h.on,
    (hf _ (by unfold saved;decide) (Bounds.apart (Bounds.step hl))).trans h.active,
    (hf _ (by unfold saved;decide) (Bounds.apart (Bounds.step hl))).trans h.mode,
    (hf _ (by unfold saved;decide) (Bounds.apart (Bounds.step hl))).trans h.stack,h.low,h.high⟩,hv,hf⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriAdvanceFrame
section SourceSeparateTriPush
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {ty x y ty' a' b' f g h:Nat}
def fixed (i:Nat):=Control.protectedReg i∨i=6011∨i=6012∨i=5150∨i=6010
def selectReg (z:Nat):=2560≤z∧z≤6399∧z≠6027∧z≠6010∧z≠6019
theorem run_copy (hr:Control.Run M sp) (hv:Tiny.Ready N)
    (hf : ∀ z,fixed z→ rd N z=rd M z):Control.Run N sp :=
  ⟨hr.toConst.move hv (fun z hz => hf z (Or.inl hz)),
    (hf _ (.inr (by decide))).trans hr.on,(hf _ (.inr (by decide))).trans hr.active,
    (hf _ (.inr (by decide))).trans hr.mode,(hf _ (.inr (by decide))).trans hr.stack,hr.low,hr.high⟩
theorem instr_copy (hr:Control.Instr M sp ty a b n p x y z)
    (hf : ∀ v,sp≤v→v<sp+8→ rd N v=rd M v):Control.Instr N sp ty a b n p x y z:=by
  constructor
  all_goals rw [hf _ (by lia) (by lia)]
  · exact hr.kind
  · exact hr.start
  · exact hr.target
  · exact hr.width
  · exact hr.phase
  · exact hr.ix
  · exact hr.iy
  · exact hr.iz
structure Pushing (M N:Mem) (sp:Nat):Prop where
  run:Control.Run N (sp+8)
  dest:Writer.Ptr N (sp+8)
  keep : ∀ z,z≠6010→z≠6027→ rd N z=rd M z
attribute [local irreducible] semXIR
theorem push_setup (I:Array Word) (h:Control.Run s.M sp) (hh:sp+16≤65536) :
    Pushing s.M (semXIR I moveStack s).M sp:=by
  let t:=semXIR I moveStack s
  have hs:=h.ready.size
  have hl:=h.low
  have h8:rd s.M 5208=toWord 8:=h.idx 8 (by decide)
  have hf (z:Nat) (ha:z≠6010) (hb:z≠6027):rd t.M z=rd s.M z:=by
    simp only [t,moveStack,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne ha.symm,
      rd_set_ne hb.symm]
  have hv:Tiny.Ready t.M:=by
    unfold t;rw [moveStack,semXIR];exact h.ready.block (by simp +decide [Prim.dst,Tiny.frozen])
  have hc:=h.toConst.move hv (fun z hz =>
    hf z (by unfold Control.protectedReg at hz;lia) (by unfold Control.protectedReg at hz;lia))
  have hw:rd t.M 6010=toWord (sp+8)∧rd t.M 6027=toWord (sp+8):=by
    simp (disch:= first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [t,moveStack,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
        h.stack,h8,h.ready.zero,XOp.eval,toWord_add,word_xor_zero,and_self]
  exact ⟨⟨hc,(hf _ (by decide) (by decide)).trans h.on,(hf _ (by decide) (by decide)).trans h.active,
    (hf _ (by decide) (by decide)).trans h.mode,hw.1,Bounds.step hl,by lia⟩,
    ⟨hv.inv,by change 65536≤t.M.size;have:=hv.size;exact Nat.le_trans (by decide) this,hv.one,hw.2,Nat.le_trans (by decide) (Bounds.step hl)⟩,hf⟩
def fields (f g h:Nat):=[f,g,h,6038,3015,3015,3015,3015]
def push (I:Array Word) (f g h:Nat) (s:St) :=
  Writer.save I (fields f g h) (semXIR I moveStack (semXIR I mark.ir s))
structure Pending (M N:Mem) (sp ty a b n p x y z:Nat):Prop where
  run:Control.Run N (sp+8)
  parent:Control.Instr N sp ty a b n (p+1) x y z
  dest:Writer.Ptr N (sp+8)
  keep : ∀ v,saved v→v≠6010→v≠sp+4→ rd N v=rd M v
theorem pending (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp ty a b n p x y z)
    (hp:rd s.M 6019=toWord p) (hh:sp+16≤65536) :
    Pending s.M (semXIR I moveStack (semXIR I mark.ir s)).M sp ty a b n p x y z:=by
  have hm:=mark_ok I h hp
  have ht:=push_setup (s:=semXIR I mark.ir s) I hm.run hh
  have hl:=h.low
  exact ⟨ht.run,instr_copy (hm.parent hs) (fun v hv _ => ht.keep _ (by lia) (by lia)),
    ht.dest,fun v hv hn he => (ht.keep v hn hv.2.2).trans (hm.keep v hv he)⟩
theorem send (h₁:selectReg f) (h₂:selectReg g) (h₃:selectReg h) :
    ∀ v∈fields f g h,Writer.Sender v:=by
  unfold selectReg at *
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false]
  intro v hv
  unfold Writer.Sender;lia
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriPush
section SourceHybridDecoderShrink
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
def fit (m b:Nat):Nat→Nat
  | 0 => b
  | j+1 => if m < fit m b j then fit m b j / 2 else fit m b j
theorem fit_le (m b j:Nat):fit m b j≤b:=by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [fit];split <;> lia
def spared (i:Nat):=256≤ i∧i≠6018∧i≠6028∧i≠6032∧i≠6017∧i≠5157
structure Cut (M N:Mem) (m b j:Nat):Prop where
  room:rd N 6032=toWord m
  width:rd N 6028=toWord (fit m b j)
  more:rd N 6018=if m < fit m b j then 1 else 0
  keep : ∀ i,spared i→ rd N i=rd M i
theorem Cut.pres (h:Cut M N m b j) (hp:Tiny.Pres N P):Cut M P m b j :=
 ⟨(hp _ (by decide)).trans h.room,(hp _ (by decide)).trans h.width,(hp _ (by decide)).trans h.more,
  fun i hi => (hp i hi.1).trans (h.keep i hi)⟩
theorem halve (I:Array Word) (h:Ready s.M) (g:Cut M s.M m b j)
    (hm:m < 2^64) (hb:b < 2^64) :
    let t:=semXIR I Solve.z66.ir s
    Ready t.M∧Cut M t.M m b (j+1):=by
  have hs:=h.size
  have hu:=(fit_le m b j).trans_lt hb
  have hv:fit m b j/2 < 2^64:=by lia
  have hx:=g.more
  by_cases he:m < fit m b j
  · rw [ite_eq_left he] at hx
    rw [Solve.z66,Op.ir,semXIR,hx,ite_eq_right (by decide),Solve.z65,Op.ir,semXIR]
    refine ⟨h.block (by simp +decide [Prim.dst,Tiny.frozen]),?_,?_,?_,?_⟩
    · exact (rd_runPrims_of_not_writes (by simp +decide [Prim.dst]) _).trans g.room
    · rw [fit,ite_eq_left he]
      have ht:XOp.shr.eval (rd s.M 6028) (rd s.M 3006)=toWord (fit m b j/2):=by
        rw [g.width,h.one];exact shr_toWord hu (by decide:1 < 64)
      exact (rd_set_ne (by decide:6018≠6028)).trans ((rd_set_self (Bounds.below hs)).trans ht)
    · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
        [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,g.width,h.one,
          g.room,fit,ite_eq_left he]
      change XOp.ltu.eval (toWord m) (XOp.shr.eval _ _)=_
      rw [show XOp.shr.eval (toWord (fit m b j)) 1=toWord (fit m b j/2)
        from shr_toWord hu (by decide:1 < 64)]
      simp only [XOp.eval,toWord_lt_toWord hm hv]
    intro i hi
    exact (rd_runPrims_of_not_writes (by unfold spared at hi;simp [Prim.dst];exact ⟨Ne.symm hi.2.2.1,Ne.symm hi.2.1⟩) _).trans (g.keep i hi)
  rw [ite_eq_right he] at hx
  rw [Solve.z66,Op.ir,semXIR,hx,ite_eq_left rfl,Solve.z5,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,Tiny.frozen]),?_,?_,?_,?_⟩
  · exact (rd_set_ne (by decide:6017≠6032)).trans g.room
  · rw [fit,ite_eq_right he];exact (rd_set_ne (by decide:6017≠6028)).trans g.width
  · rw [fit,ite_eq_right he];exact (rd_set_ne (by decide:6017≠6018)).trans g.more
  exact fun i hi => (rd_set_ne (Ne.symm hi.2.2.2.2.1)).trans (g.keep i hi)
def first:List Prim:=[.op .sub 6032 6001 6029,.op .xor 6028 6038 3015,.op .ltu 6018 6032 6028,.const 5157 9]
def clip:Op := .seq (.block first) (.repeatK 201 5157 9 Solve.z66)
theorem clipped (I:Array Word) (h:Run s.M sp) (hl:Loaded s.M 0 a u (2*b) 3 x y z)
    (hx:x≤68096) (hb:b < 2^64) :
    let t:=semXIR I clip.ir s
    Ready t.M∧Cut s.M t.M (68096-x) b 9:=by
  let t:=semXIR I (.blk first) s
  have hs:=h.ready.size
  have ht:Ready t.M:=by
    unfold t;rw [semXIR];exact h.ready.block (by simp +decide [first,Prim.dst,Tiny.frozen])
  have hf:rd t.M 5157=toWord 9:=by
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only [t,first,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self];rfl
  have he:Cut s.M t.M (68096-x) b 0:=by
    have hh:rd s.M 6038=toWord b:=hl.half.trans (congrArg toWord (by lia))
    have hm:rd s.M 6001 - rd s.M 6029=toWord (68096-x):=by
      rw [h.rows,hl.ix];exact sub_toWord (by decide) hx
    refine ⟨?_,?_,?_,?_⟩
    case refine_4 =>
      intro i hi;unfold t;rw [semXIR];exact rd_runPrims_of_not_writes (by unfold spared at hi;simp [first,Prim.dst];exact ⟨Ne.symm hi.2.2.2.1,⟨Ne.symm hi.2.2.1,⟨Ne.symm hi.2.1,Ne.symm hi.2.2.2.2.2⟩⟩⟩) _
    all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [t,first,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,XOp.eval,
       fit,hh,h.ready.zero,Scan.word_xor,hm,toWord_lt_toWord (by lia:68096-x<2^64) hb]
    rfl
  rw [clip,Op.ir,semXIR_seq]
  exact run_loop I Solve.z66 (fun j N => Cut s.M N (68096-x) b j) ht
    (by decide:200≤201) (by decide) (by decide:256≤5157) (by decide:9≤9)
    (by decide) hf he (fun _ _ _ hj hp => hj.pres hp)
    (fun _ _ _ hh hg => halve I hh hg (Bounds.diff (by decide)) hb)
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderShrink
section SourceSeparateTriPushEnd
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {ty x y ty' a' b' f g h:Nat}
theorem push_saved (hr:Pending M N sp ty a b n p x y z)
    (hs:Writer.SavedList N P (sp+8) (fields f g h))
    (h₁:selectReg f) (h₂:selectReg g) (h₃:selectReg h)
    (ht:rd M f=toWord ty') (ha:rd M g=toWord a') (hb:rd M h=toWord b')
    (hw:rd M 6038=toWord (n/2)) (hl:7000≤sp) :
    Pushed M P sp ty a b n p x y z ty' a' b':=by
  have hf (v:Nat) (hv:selectReg v):rd N v=rd M v:=by
    unfold selectReg at hv
    exact hr.keep v (by unfold saved;exact ⟨Nat.le_trans (by decide) hv.1,⟨hv.2.2.2.2,hv.2.2.1⟩⟩) (hv.2.2.2.1) (by lia)
  have he (v:Nat) (hv:v≠4) (hw:v≠6027) (ho:v<sp+8∨sp+16≤v):rd P v=rd N v :=
    hs.keep v hv hw ho
  have hv:=hr.run.ready.move hs.ptr.inv hs.size (fun v hv =>
    he _ (by unfold Tiny.frozen at hv;lia) (by unfold Tiny.frozen at hv;lia)
      (by unfold Tiny.frozen at hv;lia))
  have hu:=run_copy hr.run hv (fun v hv => by
    unfold fixed Control.protectedReg at hv
    exact he v (by lia) (by lia) (by lia))
  refine ⟨hu,instr_copy hr.parent (fun v hv hw => he v (by lia) (by lia) (.inl hw)),?_,?_⟩
  · exact ⟨(hs.values 0 (by simp [fields])).trans ((hf f h₁).trans ht),
      (hs.values 1 (by simp [fields])).trans ((hf g h₂).trans ha),
      (hs.values 2 (by simp [fields])).trans ((hf h h₃).trans hb),
      (hs.values 3 (by simp [fields])).trans ((hf 6038 (by unfold selectReg;decide)).trans hw),
      (hs.values 4 (by simp [fields])).trans hr.run.ready.zero,
      (hs.values 5 (by simp [fields])).trans hr.run.ready.zero,
      (hs.values 6 (by simp [fields])).trans hr.run.ready.zero,
      (hs.values 7 (by simp [fields])).trans hr.run.ready.zero⟩
  intro v hv hz
  unfold Control.stable at hv
  exact (he _ (by lia) (by lia) (by lia)).trans
    (hr.keep _ (by unfold saved;lia) (by lia) (by lia))
theorem run_dec (h:Control.Run s.M sp):Control.Run (decS 200 s).M sp :=
  run_copy h (h.ready.set (by decide) (by unfold Tiny.frozen;decide))
    (fun z hz => rd_decS (by unfold fixed Control.protectedReg at hz;lia) _)
theorem Pushed.dec (h:Pushed M s.M sp ty a b n p x y z ty' a' b') :
    Pushed M (decS 200 s).M sp ty a b n p x y z ty' a' b':=by
  have hl:=h.run.low
  exact ⟨run_dec h.run,instr_copy h.parent (fun v hv _ => rd_decS (by lia) _),
    instr_copy h.child (fun v hv _ => rd_decS (by lia) _),
    fun v hv ho => (rd_decS (by unfold Control.stable at hv;lia) _).trans (h.frame v hv ho)⟩
attribute [local irreducible] semXIR turn turns
theorem push_ok (I:Array Word) (hr:Control.Run s.M sp)
    (hs:Control.Instr s.M sp ty a b n p x y z)
    (hp:rd s.M 6019=toWord p) (hh:sp+16≤65536)
    (h₁:selectReg f) (h₂:selectReg g) (h₃:selectReg h)
    (ht:rd s.M f=toWord ty') (ha:rd s.M g=toWord a') (hb:rd s.M h=toWord b')
    (hw:rd s.M 6038=toWord (n/2)) :
    Pushed s.M (decS 200 (push I f g h s)).M sp ty a b n p x y z ty' a' b':=by
  have hc:=pending I hr hs hp hh
  let u:=semXIR I moveStack (semXIR I mark.ir s)
  have hv:=Writer.save_ok (s:=u) I hc.dest (xs:=fields f g h)
    (by simp only [fields,List.length_cons,List.length_nil];omega) (send h₁ h₂ h₃)
  exact (push_saved hc hv h₁ h₂ h₃ ht ha hb hw hr.low).dec
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriPushEnd
section SourceSeparateTriMatrices
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {l:Nat}
structure Call (M:Mem) (sp a b r c n:Nat):Prop extends Control.Const M where
  on:rd M 6011=1
  active:rd M 6012=1
  mode:rd M 5150=0
  stack:rd M 6010=toWord sp
  low:7000≤sp
  high:sp+8≤65536
  args:Args M 6400 (atRow a b) 32768 (atRow r c) 32768 (atRow a c) 32768
  dim:rd M 6406=toWord n
  scratch:rd M 6407=toWord 9680453632
  phase:rd M 6408=0
structure Updated (M N:Mem) (sp a b r c n:Nat):Prop where
  run:Control.Run N sp
  keep : ∀ z,guard 65536 z→beyond a c n z→ rd N z=rd M z
  eqn : ∀ i<n,∀ j<n,side N (a+i) c j =
    side M (a+i) c j + ∑ u∈Finset.range n,side M (a+i) b u * side M (r+u) c j
theorem Call.launch (h:Call M sp a b r c n):Xor.Launch M 6400:=by
  exact ⟨⟨h.ready.inv,by have:=h.ready.size;exact Nat.le_trans (by decide) this,h.ready.one,h.ready.zero,
    h.idx 64 (by decide),h.idx 9 (by decide),h.active,h.grid,by decide,by decide⟩,
    by rw [h.on];decide,h.phase,fun z hz => h.idx z (by lia),h.idx 7 (by decide),
    h.idx 8 (by decide),h.idx 12 (by decide),h.idx 32 (by decide)⟩
theorem Call.finished (h:Call M sp a b r c n) (ht:Xor.Finished M N 6400) :
    Control.Run N sp:=by
  have hv:=h.ready.move ht.inv ht.size (fun i hi =>
    ht.keep _ (by unfold Tiny.frozen at hi;unfold Xor.Guard;omega))
  have hu:=h.toConst.move hv (fun i hi =>
    ht.keep _ (by unfold Control.protectedReg at hi;unfold Xor.Guard;omega))
  exact ⟨hu,(ht.keep 6011 (by unfold Xor.Guard;decide)).trans h.on,ht.done,
    (ht.keep 5150 (by unfold Xor.Guard;decide)).trans h.mode,
    (ht.keep 6010 (by unfold Xor.Guard;decide)).trans h.stack,h.low,h.high⟩
theorem same_cycles (l:Nat):Xor.effort l=Cycles.matrix l:=by
  induction l with
  | zero => rfl
  | succ l ih => rw [Xor.effort,Cycles.matrix,ih,← mul_pow,show (2:Nat)*2=4 from rfl,add_comm]
def box (a c:Nat):=Box.mk (atRow a c) 32768
theorem box_word (a c i k:Nat):(box a c).atWord i k=atRow (a+i) c + k:=by
  simp only [box,Box.atWord,atRow]
  lia
theorem box_get (a c i j:Nat) (M:Mem):(box a c).get M i j=side M (a+i) c j:=by
  change eval32 (lane M (atRow a c+i*32768) j)=_
  rw [show atRow a c+i*32768=atRow (a+i) c by unfold atRow;lia]
  rfl
theorem box_range (ha:a+2*k≤68096) (hc:c+k≤32768) (hs:2^34≤n) :
    (box a c).Range (2*k) k n:=by
  refine ⟨by unfold box atRow matrixBase;simp;exact Bounds.offset (by decide),by change k≤32768;lia,?_,?_⟩
  all_goals intro i hi;rw [box_word];unfold atRow matrixBase;lia
theorem box_safe (ha:a+2*k≤68096) (hc:c+k≤32768) (n:Nat) :
    Xor.Avoids (box a c) k 9680453632 n:=by
  intro z hz _ he
  obtain ⟨i,hi,j,hj,he⟩:=he
  rw [box_word] at he
  unfold atRow matrixBase at he
  lia
theorem box_room (ha:a+2*k≤68096) (hb:b+k≤c) (hr:r+2*k≤a) (hc:c+k≤32768)
    (he:9680453632+u≤2^34) (hs:2^34≤n) :
    Xor.Room (box a b) (box r c) (box a c) k 9680453632 n u:=by
  refine ⟨box_range ha (by lia) hs,box_range (by lia) hc hs,box_range ha hc hs,
    ?_,?_,by decide,Nat.le_trans he (by decide),Nat.le_trans he hs,box_safe ha (by lia) _,box_safe (by lia) hc _,
    box_safe ha hc _⟩
  · intro i hi j hj
    simp only [box_word,atRow]
    by_cases hi':i≤j <;> lia
  · intro i hi j hj
    simp only [box_word,atRow]
    lia
theorem bound (hl:l≤9):9680453632+Xor.scratch l≤2^34:=by
  have h : ∀ i:Fin 10,9680453632+Xor.scratch i.val≤2^34:=by decide +kernel
  exact h ⟨l,Nat.lt_of_le_of_lt hl (by decide)⟩
theorem updated (h:Call M sp a b r c (2*k)) (hf:Xor.Finished M N 6400)
    (hp:Xor.Product M N (box a b) (box r c) (box a c) k 9680453632 u)
    (he:9680453632+u≤2^34):Updated M N sp a b r c (2*k):=by
  refine ⟨h.finished hf,?_,?_⟩
  · intro z hz ho
    unfold guard at hz
    by_cases hs:z<65536
    · exact hf.keep z (by unfold Xor.Guard;omega)
    apply hp.keep _ (by omega)
    refine ⟨?_,by omega⟩
    rintro ⟨i,hi,j,hj,hd⟩
    rw [box_word] at hd
    have:=ho i hi
    omega
  · intro i hi j hj
    have hh:=hp.out i hi j hj
    simp only [mul,box_get] at hh
    rw [← Fin.sum_univ_eq_sum_range]
    exact hh
theorem width_eq (l:Nat):Cycles.width l=2*(32*2^l):=by unfold Cycles.width;lia
attribute [local irreducible] semXIR turns turn
theorem multiply (I:Array Word) (h:Call s.M sp a b r c n)
    (hl:l≤9) (hn:n=Cycles.width l) (ha:a+n≤68096)
    (hb:2*b+n≤2*c) (hr:r+n≤a) (hc:2*c+n≤65536) :
    Updated s.M (turns I (Cycles.matrix l) s).M sp a b r c n:=by
  rw [width_eq] at hn
  subst n
  rw [← same_cycles]
  have hs:=box_room (b:=b) (r:=r) (c:=c) ha (by lia) hr (by lia) (bound hl) h.ready.size
  obtain ⟨hf,hp⟩:=Xor.launched I h.launch
    (A:=box a b) (B:=box r c) (C:=box a c) h.args h.dim h.scratch hs (by lia) (by lia)
  exact updated h hf hp (bound hl)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriMatrices
section SourceSeparateTriCall
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
def callOps (k:Nat):=[6034,6035,6036,6040,6040,6040,k,6008,3015]
def issued (I:Array Word) (k:Nat) (s:St) :=
  semXIR I (.blk [.const 6012 1]) (Writer.save I (callOps k) s)
theorem Call.move (h:Call M sp a b r c n) (hv:Tiny.Ready N)
    (hf : ∀ i,fixed i∨6400≤ i∧i≤6408→ rd N i=rd M i) :
    Call N sp a b r c n:=by
  refine ⟨h.toConst.move hv (fun i hi => hf _ (Or.inl (Or.inl hi))),
    (hf _ (.inl (.inr (by decide)))).trans h.on,
    (hf _ (.inl (.inr (by decide)))).trans h.active,
    (hf _ (.inl (.inr (by decide)))).trans h.mode,
    (hf _ (.inl (.inr (by decide)))).trans h.stack,h.low,h.high,⟨?_,?_,?_,?_,?_,?_⟩,
    (hf _ (.inr (by decide))).trans h.dim,(hf _ (.inr (by decide))).trans h.scratch,
    (hf _ (.inr (by decide))).trans h.phase⟩
  all_goals rw [hf _ (.inr (by decide))]
  · exact h.args.regA
  · exact h.args.regB
  · exact h.args.regC
  · exact h.args.regD
  · exact h.args.regH
  · exact h.args.regG
theorem issue_aux (h:Control.Run M sp)
    (ha:rd M 6034=toWord (atRow a b)) (hb:rd M 6035=toWord (atRow r c))
    (hc:rd M 6036=toWord (atRow a c)) (hn:rd M k=toWord n)
    (hs:Writer.SavedList M N 6400 (callOps k)) :
    let P:=N.setIfInBounds 6012 (1:Word)
    Call P sp a b r c n ∧ ∀ i,256≤ i→i≠6027→i≠6012→(i<6400∨6409≤ i) →
      rd P i=rd M i:=by
  let P:=N.setIfInBounds 6012 (1:Word)
  have hf (i:Nat) (hi:256≤ i) (ha:i≠6027) (hb:i≠6012) (hc:i<6400∨6409≤ i) :
      rd P i=rd M i :=
    (rd_set_ne hb.symm).trans (hs.keep i (Bounds.above hi) ha hc)
  have he:Tiny.Ready P:=by
    have hr:=h.ready.move hs.ptr.inv hs.size (fun i hi => by
      unfold Tiny.frozen at hi
      refine hs.keep _ (by lia) (by lia) ?_
      simp only [callOps,List.length_cons,List.length_nil];lia)
    exact hr.set (by decide) (by unfold Tiny.frozen;decide)
  have hv:=h.toConst.move he (fun i hi => by
    unfold Control.protectedReg at hi
    exact hf i (by lia) (by lia) (by lia) (by lia))
  have hx (j:Nat) (hj:j<(callOps k).length) :
      rd P (6400+j)=rd M (callOps k)[j] :=
    (rd_set_ne (Bounds.before (by decide):6012≠6400+j)).trans (hs.values j hj)
  refine ⟨⟨hv,(hf _ (by decide) (by decide) (by decide) (by decide)).trans h.on,
    rd_set_self (by have:=hs.ptr.room;exact Bounds.below this),
    (hf _ (by decide) (by decide) (by decide) (by decide)).trans h.mode,
    (hf _ (by decide) (by decide) (by decide) (by decide)).trans h.stack,h.low,h.high,
    ⟨(hx 0 (by simp [callOps])).trans ha,(hx 1 (by simp [callOps])).trans hb,
      (hx 2 (by simp [callOps])).trans hc,(hx 3 (by simp [callOps])).trans h.stride,
      (hx 4 (by simp [callOps])).trans h.stride,(hx 5 (by simp [callOps])).trans h.stride⟩,
    (hx 6 (by simp [callOps])).trans hn,(hx 7 (by simp [callOps])).trans h.work,
    (hx 8 (by simp [callOps])).trans h.ready.zero⟩,hf⟩
attribute [local irreducible] Writer.save
theorem call_saved (I:Array Word) (h:Control.Run s.M sp)
    (hp:rd s.M 6027=toWord 6400)
    (ha:rd s.M 6034=toWord (atRow a b)) (hb:rd s.M 6035=toWord (atRow r c))
    (hc:rd s.M 6036=toWord (atRow a c)) (hk:Writer.Sender k) (hn:rd s.M k=toWord n) :
    let t:=issued I k s
    Call t.M sp a b r c n ∧ ∀ i,256≤ i→i≠6027→i≠6012→(i<6400∨6409≤ i) →
      rd t.M i=rd s.M i:=by
  have hs:=Writer.save_ok (s:=s) I (p:=6400) (xs:=callOps k)
    ⟨h.ready.inv,by have:=h.ready.size;exact Nat.le_trans (by decide) this,h.ready.one,hp,le_rfl⟩
    (by simp [callOps]) (by
      unfold Writer.Sender at hk
      simp only [callOps,List.mem_cons,List.not_mem_nil,or_false]
      intro v hv;unfold Writer.Sender;omega)
  dsimp only [issued,semXIR,runPrims_cons,runPrims_nil,Prim.run]
  exact issue_aux (N:=(Writer.save I (callOps k) s).M) h ha hb hc hn hs
theorem issued_eq (I:Array Word) (k:Nat) (s:St) (ps:List Prim) :
    semXIR I (.blk (.op .add 6027 6027 3006 :: .const 6012 1 :: ps))
      (Writer.write I (Writer.save I [6034,6035,6036,6040,6040,6040,k,6008] s) 3015) =
    semXIR I (.blk ps) (issued I k s):=by
  simp only [issued,callOps,Writer.save,Writer.advWrite,Writer.write,Writer.adv,
    semXIR,runPrims_cons,runPrims_nil]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriCall
section SourceHybridDecoderRectAddr
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
def setup:List Prim :=
 [.op .add 6013 6020 6030,.op .add 6014 6015 6031,
  .op .mul 6034 6029 6040,.op .add 6034 6034 6000,.op .shr 6052 6013 3006,.op .add 6034 6034 6052,
  .op .mul 6035 6013 6040,.op .add 6035 6035 6000,.op .shr 6052 6014 3006,.op .add 6035 6035 6052,
  .op .mul 6036 6029 6040,.op .add 6036 6036 6000,.op .shr 6052 6014 3006,.op .add 6036 6036 6052,
  .op .xor 6027 5001 3015]
def untouched (i:Nat):=i≠6013∧i≠6014∧i≠6034∧i≠6035∧i≠6036 ∧
  i≠6052∧i≠6027
theorem unchanged (M:Mem) (i:Nat) (hi:untouched i):rd (runPrims setup M) i=rd M i :=
  rd_runPrims_of_not_writes (by unfold untouched at hi;simp [setup,Prim.dst];lia) M
def addr (M:Mem) (u v:Word):=XOp.add.eval
  (XOp.add.eval (XOp.mul.eval u (rd M 6040)) (rd M 6000)) (XOp.shr.eval v (rd M 3006))
def innerW (M:Mem):=XOp.add.eval (rd M 6020) (rd M 6030)
def rightW (M:Mem):=XOp.add.eval (rd M 6015) (rd M 6031)
theorem addr_eq (h:Const M) (i j:Nat) (hj:j < 2^64) :
    addr M (toWord i) (toWord j)=toWord (Tri.atRow i (j/2)):=by
  rw [addr,h.stride,h.base,Pivot.row_pointer,h.ready.one,
    show XOp.shr.eval (toWord j) 1=toWord (j/2) from shr_toWord hj (by decide:1 < 64)]
  exact toWord_add _ _
theorem raw (M:Mem) (hs:2^34≤M.size) :
    let N:=runPrims setup M
    rd N 6034=addr M (rd M 6029) (innerW M) ∧
    rd N 6035=addr M (innerW M) (rightW M) ∧
    rd N 6036=addr M (rd M 6029) (rightW M) ∧
    rd N 6027=XOp.xor.eval (rd M 5001) (rd M 3015):=by
  have h:Static.known M (fun i => some (rd M i)):=fun i _ he => Option.some.inj he
  have h1:=h.block setup (by
    intro p hp
    have hle:p.dst < 65536 :=
      (show ∀ p∈setup,p.dst < 65536 by decide +kernel) p hp
    lia)
  exact ⟨h1.get rfl,h1.get rfl,h1.get rfl,h1.get rfl⟩
theorem after (g:Run M sp):Run (runPrims setup M) sp:=by
  exact Tri.run_copy g (g.ready.block (ps:=setup) (by simp +decide [setup,Prim.dst,Tiny.frozen]))
    (fun i hi => unchanged _ _ (by unfold Tri.fixed protectedReg at hi;unfold untouched;omega))
attribute [local irreducible] setup runPrims
def start (I:Array Word) (s:St) :=
  Tri.issued I 6028 (semXIR I (.blk setup) (semXIR I clip.ir s))
structure Loop (M:Mem) (a b x y z d:Nat):Prop where
  half:rd M 6038=toWord b
  width:rd M 6028=toWord d
  phase:rd M 6019=toWord 3
  ix:rd M 6029=toWord x
  iy:rd M 6030=toWord y
  iz:rd M 6031=toWord z
def job (M:Mem) (sp a b x y z d:Nat):=Tri.Call M sp x ((a+y)/2) (a+y) ((a+b+z)/2) d
theorem start_ok (I:Array Word) (h:Run s.M sp) (hl:Loaded s.M 0 a u (2*b) 3 x y z)
    (hx:x≤68096) (hb:a+2*b≤65536) (hy:y≤b) (hz:z≤b)
    (hd:fit (68096-x) b 9=d) :
    let t:=start I s
    job t.M sp a b x y z d∧Loop t.M a b x y z d∧Frame s.M t.M:=by
  let t:=semXIR I clip.ir s
  obtain ⟨ht,hc⟩:=clipped I h hl hx (by lia)
  have g:Run t.M sp:=Tri.run_copy h ht (fun i hi => hc.keep _ (by
    unfold Tri.fixed protectedReg at hi;unfold spared;omega))
  let w:=semXIR I (.blk setup) t
  have he:w.M=runPrims setup t.M:=by unfold w;rw [semXIR]
  have hw:Run w.M sp:=he.symm ▸ after g
  have hu (i:Nat) (hi:untouched i):rd w.M i=rd t.M i:=by
    unfold w;rw [semXIR];exact unchanged _ _ hi
  have hin:innerW t.M=toWord (a+y):=by
    rw [innerW,hc.keep _ (by unfold spared;decide),hc.keep _ (by unfold spared;decide),
      hl.start,hl.iy];exact toWord_add _ _
  have hx':rd t.M 6029=toWord x:=(hc.keep _ (by unfold spared;decide)).trans hl.ix
  have hr:rightW t.M=toWord (a+b+z):=by
    rw [rightW,hc.keep _ (by unfold spared;decide),hc.keep _ (by unfold spared;decide),
      hl.south,hl.iz,show 2*b/2=b by lia];exact toWord_add _ _
  obtain ⟨ha,hb',hc',hp⟩:=raw t.M g.ready.size
  rw [hx',hin,addr_eq g.toConst _ _ (by lia)] at ha
  rw [hin,hr,addr_eq g.toConst _ _ (by lia)] at hb'
  rw [hx',hr,addr_eq g.toConst _ _ (by lia)] at hc'
  rw [g.grid,g.ready.zero,XOp.eval,Scan.word_xor] at hp
  rw [← he] at ha hb' hc' hp
  have hd':rd w.M 6028=toWord d :=
    (hu _ (by unfold untouched;decide)).trans (hc.width.trans (congrArg toWord hd))
  obtain ⟨hj,hf⟩:=Tri.call_saved I hw hp ha hb' hc' (by unfold Tri.Writer.Sender;decide) hd'
  have hv (i:Nat) (hi:stable i∨i=6038∨i=6019∨i=6029∨i=6030∨i=6031) :
      rd (start I s).M i=rd s.M i:=by
    unfold stable at hi
    exact (hf _ (by lia) (by lia) (by lia) (by lia)).trans
      ((hu _ (by unfold untouched;omega)).trans (hc.keep _ (by unfold spared;omega)))
  exact ⟨hj,⟨(hv _ (Or.inr (by decide))).trans (hl.half.trans (congrArg toWord (by lia))),
    (hf _ (by decide) (by decide) (by decide) (by decide)).trans hd',
    (hv _ (Or.inr (by decide))).trans hl.phase,(hv _ (Or.inr (by decide))).trans hl.ix,
    (hv _ (Or.inr (by decide))).trans hl.iy,(hv _ (Or.inr (by decide))).trans hl.iz⟩,
    fun i hi => hv _ (.inl hi)⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderRectAddr
section SourceHybridDecoderRectTick
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
structure Step where
  phase:Nat
  ix:Nat
  iy:Nat
  iz:Nat
structure Clock (M:Mem) (b d:Nat) (q:Step):Prop where
  half:rd M 6038=toWord b
  width:rd M 6028=toWord d
  phase:rd M 6019=toWord q.phase
  ix:rd M 6029=toWord q.ix
  iy:rd M 6030=toWord q.iy
  iz:rd M 6031=toWord q.iz
variable {q:Step}
def clean (i:Nat):=i≠6017∧i≠6018∧i≠6019∧i≠6029∧i≠6030∧i≠6031
structure Moved (M N:Mem) (b d:Nat) (r:Step):Prop where
  ready:Ready N
  clk:Clock N b d r
  keep : ∀ i,clean i→ rd N i=rd M i
theorem Moved.chain {r:Step} (h:Moved M N b d q) (g:Moved N P b d r):Moved M P b d r :=
  ⟨g.ready,g.clk,fun i hi => (g.keep _ hi).trans (h.keep _ hi)⟩
theorem cmp (i j:Nat) (hi:i < 2^64) (hj:j < 2^64) :
    XOp.eq.eval (toWord i) (toWord j)=if i=j then 1 else 0:=by
  have eq:toWord i=toWord j↔i=j:=by
    constructor
    · intro he
      have ht:=congrArg BitVec.toNat he
      rwa [toNat_toWord hi,toNat_toWord hj] at ht
    exact fun e => congrArg toWord e
  simp only [XOp.eval,eq]
theorem noop (I:Array Word) (h:Ready s.M) (hl:Clock s.M b d q) :
    Moved s.M (semXIR I Solve.z5.ir s).M b d q:=by
  rw [Solve.z5,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,Tiny.frozen]),⟨?_,?_,?_,?_,?_,?_⟩,fun i hi => rd_set_ne (Ne.symm hi.1)⟩
  all_goals simp (disch:=decide) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,hl.half,hl.width,
    hl.phase,hl.ix,hl.iy,hl.iz]
theorem last (I:Array Word) (h:Ready s.M) (hl:Clock s.M b d q) :
    Moved s.M (semXIR I Solve.z67.ir s).M b d {q with phase:=q.phase+1}:=by
  rw [Solve.z67,Op.ir,semXIR]
  have hs:=h.size
  refine ⟨h.block (by simp +decide [Prim.dst,Tiny.frozen]),⟨?_,?_,?_,?_,?_,?_⟩,fun i hi => rd_set_ne (Ne.symm hi.2.2.1)⟩
  all_goals simp (disch:=first | decide | (refine Nat.lt_of_lt_of_le ?_ hs;decide)) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hl.half,
    hl.width,hl.phase,hl.ix,hl.iy,hl.iz,h.one]
  exact toWord_add _ 1
def rowOp:List Prim:=[.const 6030 0,.op .add 6029 6029 6028,.op .eq 6018 6029 6001]
def colOp:List Prim:=[.const 6031 0,.op .add 6030 6030 6028,.op .eq 6018 6030 6038]
def endOp:List Prim:=[.op .add 6031 6031 6028,.op .eq 6018 6031 6038]
theorem row_step (h:Ready M) (hl:Clock M b d q)
    (ha:q.ix+d < 2^64) (hr:rd M 6001=toWord 68096) :
    Moved M (runPrims rowOp M) b d {q with ix:=q.ix+d,iy:=0} ∧
    rd (runPrims rowOp M) 6018=if q.ix+d=68096 then 1 else 0:=by
  have hs:=h.size
  refine ⟨⟨h.block (by simp +decide [rowOp,Prim.dst,Tiny.frozen]),⟨?_,?_,?_,?_,?_,?_⟩,
    fun i hi => rd_runPrims_of_not_writes (by unfold clean at hi;simp [rowOp,Prim.dst];exact ⟨Ne.symm hi.2.2.2.2.1,⟨Ne.symm hi.2.2.2.1,Ne.symm hi.2.1⟩⟩) M⟩,?_⟩
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only [rowOp,
    runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hl.half,
    hl.width,hl.phase,hl.ix,hl.iy,hl.iz,hr]
  all_goals first
    | exact toWord_add _ _
    | rfl
    | rw [show XOp.add.eval (toWord q.ix) (toWord d)=toWord (q.ix+d) from toWord_add _ _,
        cmp _ _ ha (by decide)]
theorem col_step (h:Ready M) (hl:Clock M b d q)
    (ha:q.iy+d < 2^64) (hb:b < 2^64) :
    Moved M (runPrims colOp M) b d {q with iy:=q.iy+d,iz:=0} ∧
    rd (runPrims colOp M) 6018=if q.iy+d=b then 1 else 0:=by
  have hs:=h.size
  refine ⟨⟨h.block (by simp +decide [colOp,Prim.dst,Tiny.frozen]),⟨?_,?_,?_,?_,?_,?_⟩,
    fun i hi => rd_runPrims_of_not_writes (by unfold clean at hi;simp [colOp,Prim.dst];exact ⟨Ne.symm hi.2.2.2.2.2,⟨Ne.symm hi.2.2.2.2.1,Ne.symm hi.2.1⟩⟩) M⟩,?_⟩
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only [colOp,
    runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hl.half,
    hl.width,hl.phase,hl.ix,hl.iy,hl.iz]
  all_goals first
    | exact toWord_add _ _
    | rfl
    | rw [show XOp.add.eval (toWord q.iy) (toWord d)=toWord (q.iy+d) from toWord_add _ _,
        cmp _ _ ha hb]
theorem end_step (h:Ready M) (hl:Clock M b d q)
    (ha:q.iz+d < 2^64) (hb:b < 2^64) :
    Moved M (runPrims endOp M) b d {q with iz:=q.iz+d} ∧
    rd (runPrims endOp M) 6018=if q.iz+d=b then 1 else 0:=by
  have hs:=h.size
  refine ⟨⟨h.block (by simp +decide [endOp,Prim.dst,Tiny.frozen]),⟨?_,?_,?_,?_,?_,?_⟩,
    fun i hi => rd_runPrims_of_not_writes (by unfold clean at hi;simp [endOp,Prim.dst];exact ⟨Ne.symm hi.2.2.2.2.2,Ne.symm hi.2.1⟩) M⟩,?_⟩
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only [endOp,
    runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hl.half,
    hl.width,hl.phase,hl.ix,hl.iy,hl.iz]
  all_goals first
    | exact toWord_add _ _
    | rfl
    | rw [show XOp.add.eval (toWord q.iz) (toWord d)=toWord (q.iz+d) from toWord_add _ _,
        cmp _ _ ha hb]
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderRectTick
section SourceHybridDecoderRectAdvance
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
def rowStep (x d:Nat):Step:=if x+d=68096 then ⟨4,x+d,0,0⟩ else ⟨3,x+d,0,0⟩
def colStep (x y b d:Nat):Step:=if y+d=b then rowStep x d else ⟨3,x,y+d,0⟩
def next (x y z b d:Nat):Step:=if z+d=b then colStep x y b d else ⟨3,x,y,z+d⟩
def switch (I:Array Word) (ps:List Prim) (o:Op) (s:St) :=
  semXIR I (.ite 6018 o.ir Solve.z5.ir) (semXIR I (.blk ps) s)
theorem branch (I:Array Word) (ps:List Prim) (o:Op) (s:St) (q:Prop) [Decidable q]
    (he:rd (runPrims ps s.M) 6018=if q then 1 else 0) :
    switch I ps o s=if q then semXIR I o.ir (semXIR I (.blk ps) s)
      else semXIR I Solve.z5.ir (semXIR I (.blk ps) s):=by
  have hh:rd (semXIR I (.blk ps) s).M 6018=if q then 1 else 0:=by
    rw [semXIR];exact he
  unfold switch;generalize semXIR I (.blk ps) s=u at hh ⊢
  rw [semXIR,hh]
  split <;> simp
theorem row_done (I:Array Word) (h:Ready s.M) (hl:Clock s.M b d ⟨3,x,y,0⟩)
    (hx:x+d≤68096) (hr:rd s.M 6001=toWord 68096) :
    Moved s.M (semXIR I Solve.z68.ir s).M b d (rowStep x d):=by
  obtain ⟨ht,he⟩:=row_step h hl (by dsimp;exact Nat.lt_of_le_of_lt hx (by decide)) hr
  have hg:Moved s.M (semXIR I (.blk rowOp) s).M b d ⟨3,x+d,0,0⟩:=by rw [semXIR];exact ht
  have hv:semXIR I Solve.z68.ir s=switch I rowOp Solve.z67 s:=by
    rw [Solve.z68,Op.ir,semXIR_seq];rfl
  rw [hv,branch I _ _ _ (x+d=68096) he,rowStep]
  split
  · exact hg.chain (last I hg.ready hg.clk)
  exact hg.chain (noop I hg.ready hg.clk)
theorem col_done (I:Array Word) (h:Ready s.M) (hl:Clock s.M b d ⟨3,x,y,z⟩)
    (hx:x+d≤68096) (hy:y+d≤b) (hb:b < 2^64) (hr:rd s.M 6001=toWord 68096) :
    Moved s.M (semXIR I Solve.z69.ir s).M b d (colStep x y b d):=by
  obtain ⟨ht,he⟩:=col_step h hl (by dsimp;lia) hb
  have hg:Moved s.M (semXIR I (.blk colOp) s).M b d ⟨3,x,y+d,0⟩:=by rw [semXIR];exact ht
  have hv:semXIR I Solve.z69.ir s=switch I colOp Solve.z68 s:=by
    rw [Solve.z69,Op.ir,semXIR_seq];rfl
  rw [hv,branch I _ _ _ (y+d=b) he,colStep]
  split
  · exact hg.chain (row_done I hg.ready hg.clk hx ((hg.keep _ (by unfold clean;decide)).trans hr))
  exact hg.chain (noop I hg.ready hg.clk)
theorem advanced (I:Array Word) (h:Ready s.M) (hl:Loop s.M a b x y z d)
    (hx:x+d≤68096) (hy:y+d≤b) (hz:z+d≤b) (hb:b < 2^64)
    (hr:rd s.M 6001=toWord 68096) :
    Moved s.M (switch I endOp Solve.z69 s).M b d (next x y z b d):=by
  have hs:Clock s.M b d ⟨3,x,y,z⟩:=⟨hl.half,hl.width,hl.phase,hl.ix,hl.iy,hl.iz⟩
  obtain ⟨ht,he⟩:=end_step h hs (by dsimp;lia) hb
  have hg:Moved s.M (semXIR I (.blk endOp) s).M b d ⟨3,x,y,z+d⟩:=by rw [semXIR];exact ht
  rw [branch I _ _ _ (z+d=b) he,next]
  split
  · exact hg.chain (col_done I hg.ready hg.clk hx hy hb ((hg.keep _ (by unfold clean;decide)).trans hr))
  exact hg.chain (noop I hg.ready hg.clk)
theorem job.move (h:job M sp a b x y z d) {q:Step} (hm:Moved M N b d q) :
    job N sp a b x y z d∧Frame M N:=by
  unfold job at *
  exact ⟨h.move hm.ready (fun i hi => hm.keep _ (by unfold Tri.fixed protectedReg at hi;unfold clean;omega)),
    fun i hi => hm.keep _ (by unfold stable at hi;unfold clean;lia)⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderRectAdvance
section SourceHybridDecoderRectCommit
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
def ret:List Prim:=[.op .add 6027 6010 5204,.op .xor 6027 6027 3015]
def writes:=[6019,6029,6030,6031]
def commit (I:Array Word) (s:St):=Tri.Writer.save I writes (semXIR I (.blk ret) s)
variable {q:Step}
def holds (M:Mem) (sp a u b:Nat) (q:Step) :=
  Instr M sp 0 a u (2*b) q.phase q.ix q.iy q.iz
def unchangedAt (sp i:Nat):=stable i∧(i < sp+4∨sp+8≤ i)
structure Commit (M N:Mem) (sp a u b x y z d:Nat) (q:Step):Prop where
  task:job N sp a b x y z d
  written:holds N sp a u b q
  keep : ∀ i,unchangedAt sp i→ rd N i=rd M i
theorem Commit.dec (hc:Commit M t.M sp a u b x y z d q) :
    Commit M (decS 200 t).M sp a u b x y z d q:=by
  have h:Tri.Call t.M sp x ((a+y)/2) (a+y) ((a+b+z)/2) d:=hc.task
  have hl:=h.low
  exact ⟨h.move (h.ready.set (by decide) (by unfold Tiny.frozen;decide))
    (fun i hi => rd_decS (by unfold Tri.fixed protectedReg at hi;omega) _),
    Tri.instr_copy hc.written (fun i hi _ => rd_decS (by lia) _),
    fun i hi => (rd_decS (by unfold unchangedAt stable at hi;lia) _).trans (hc.keep _ hi)⟩
theorem commit_ok (I:Array Word) (h:job s.M sp a b x y z d)
    (hs:Instr s.M sp 0 a u (2*b) 3 x y z) (hc:Clock s.M b d q) :
    Commit s.M (commit I s).M sp a u b x y z d q:=by
  unfold job at h
  have hl:=h.low
  have hh:=h.high
  have hm:=h.ready.size
  let t:=semXIR I (.blk ret) s
  have hr:Ready t.M:=by
    unfold t;rw [semXIR];exact h.ready.block (ps:=ret) (by simp +decide [ret,Prim.dst,Tiny.frozen])
  have hf (i:Nat) (hi:i≠6027):rd t.M i=rd s.M i:=by
    unfold t;rw [semXIR]
    exact rd_runPrims_of_not_writes (ps:=ret) (by simp [ret,Prim.dst];exact Ne.symm hi) s.M
  have hz:rd t.M 6027=toWord (sp+4):=by
    have h4:rd s.M 5204=toWord 4:=h.idx 4 (by decide)
    simp (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hm;decide))) only [t,ret,semXIR,runPrims_cons,runPrims_nil,
      Prim.run,rd_set_self,rd_set_ne,h.stack,h4,h.ready.zero,XOp.eval,Scan.word_xor]
    exact toWord_add _ _
  have hv:=Tri.Writer.save_ok (s:=t) (p:=sp+4) (xs:=writes) I
    ⟨hr.inv,by have:=hr.size;exact Nat.le_trans (by decide) this,hr.one,hz,Nat.le_trans (by decide) (Bounds.step hl)⟩
    (by simp only [writes,List.length_cons,List.length_nil];lia)
    (by simp +decide [writes,Tri.Writer.Sender])
  have hk (i:Nat) (hi:256≤ i) (ha:i≠6027) (hb:i < sp+4∨sp+8≤ i) :
      rd (commit I s).M i=rd s.M i :=
    (hv.keep _ (Bounds.above hi) ha (by simpa only [writes,List.length_cons,List.length_nil,Nat.add_assoc] using hb)).trans (hf _ ha)
  have hw:=hr.move hv.ptr.inv hv.size (fun i hi => hv.keep _ (by unfold Tiny.frozen at hi;lia)
    (by unfold Tiny.frozen at hi;lia) (Or.inl (by unfold Tiny.frozen at hi;lia)))
  refine ⟨h.move hw (fun i hi => by
      unfold Tri.fixed protectedReg at hi;exact hk _ (by omega) (by omega) (by omega)),
    ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,
    fun i hi => hk _ (by unfold unchangedAt stable at hi;lia)
      (by unfold unchangedAt stable at hi;lia) hi.2⟩
  · exact (hk _ (Nat.le_trans (by decide) hl) (Bounds.above hl) (by lia)).trans hs.kind
  · exact (hk _ (Nat.le_trans (by decide) (Bounds.step hl)) (Bounds.above (Bounds.step hl)) (by lia)).trans hs.start
  · exact (hk _ (Nat.le_trans (by decide) (Bounds.step hl)) (Bounds.above (Bounds.step hl)) (by lia)).trans hs.target
  · exact (hk _ (Nat.le_trans (by decide) (Bounds.step hl)) (Bounds.above (Bounds.step hl)) (by lia)).trans hs.width
  · exact (hv.values 0 (by decide)).trans ((hf 6019 (by decide)).trans hc.phase)
  · exact (hv.values 1 (by decide)).trans ((hf 6029 (by decide)).trans hc.ix)
  · exact (hv.values 2 (by decide)).trans ((hf 6030 (by decide)).trans hc.iy)
  exact (hv.values 3 (by decide)).trans ((hf 6031 (by decide)).trans hc.iz)
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderRectCommit
section SourceSeparateTriPushArms
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {x y:Nat}
attribute [local irreducible] semXIR
theorem z62_ok (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp 0 a b n 0 x y z) (hl:Control.Loaded s.M 0 a b n 0 x y z)
    (hh:sp+16≤65536) :
    Pushed s.M (decS 200 (semXIR I Solve.z62.ir s)).M sp 0 a b n 0 x y z 0 a 0:=by
  have he:semXIR I Solve.z62.ir s=push I 3015 6020 3015 s:=by
    simp only [Solve.z62,push,fields,mark,moveStack,Op.ir,semXIR_seq,
      Writer.save,Writer.advWrite,Writer.write,Writer.adv]
  rw [he]
  exact push_ok (f:=3015) (g:=6020) (h:=3015) I h hs hl.phase hh
    (by unfold selectReg;decide) (by unfold selectReg;decide) (by unfold selectReg;decide)
    h.ready.zero hl.start h.ready.zero hl.half
theorem z63_ok (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp 0 a b n 1 x y z) (hl:Control.Loaded s.M 0 a b n 1 x y z)
    (hh:sp+16≤65536) :
    Pushed s.M (decS 200 (semXIR I Solve.z63.ir s)).M sp 0 a b n 1 x y z 1 a (a+n/2):=by
  have he:semXIR I Solve.z63.ir s=push I 3006 6020 6015 s:=by
    simp only [Solve.z63,push,fields,mark,moveStack,Op.ir,semXIR_seq,
      Writer.save,Writer.advWrite,Writer.write,Writer.adv]
  rw [he]
  exact push_ok (f:=3006) (g:=6020) (h:=6015) I h hs hl.phase hh
    (by unfold selectReg;decide) (by unfold selectReg;decide) (by unfold selectReg;decide)
    h.ready.one hl.start hl.south hl.half
theorem z71_ok (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp 0 a b n 4 x y z) (hl:Control.Loaded s.M 0 a b n 4 x y z)
    (hh:sp+16≤65536) :
    Pushed s.M (decS 200 (semXIR I Solve.z71.ir s)).M sp 0 a b n 4 x y z 0 (a+n/2) 0:=by
  have he:semXIR I Solve.z71.ir s=push I 3015 6015 3015 s:=by
    simp only [Solve.z71,push,fields,mark,moveStack,Op.ir,semXIR_seq,
      Writer.save,Writer.advWrite,Writer.write,Writer.adv]
  rw [he]
  exact push_ok (f:=3015) (g:=6015) (h:=3015) I h hs hl.phase hh
    (by unfold selectReg;decide) (by unfold selectReg;decide) (by unfold selectReg;decide)
    h.ready.zero hl.south h.ready.zero hl.half
theorem z49_ok (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp 1 a b n 0 x y z) (hl:Control.Loaded s.M 1 a b n 0 x y z)
    (hh:sp+16≤65536) :
    Pushed s.M (decS 200 (semXIR I Solve.z49.ir s)).M sp 1 a b n 0 x y z 1 a b:=by
  have he:semXIR I Solve.z49.ir s=push I 3006 6020 6021 s:=by
    simp only [Solve.z49,push,fields,mark,moveStack,Op.ir,semXIR_seq,
      Writer.save,Writer.advWrite,Writer.write,Writer.adv]
  rw [he]
  exact push_ok (f:=3006) (g:=6020) (h:=6021) I h hs hl.phase hh
    (by unfold selectReg;decide) (by unfold selectReg;decide) (by unfold selectReg;decide)
    h.ready.one hl.start hl.target hl.half
theorem z51_ok (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp 1 a b n 2 x y z) (hl:Control.Loaded s.M 1 a b n 2 x y z)
    (hh:sp+16≤65536) :
    Pushed s.M (decS 200 (semXIR I Solve.z51.ir s)).M sp 1 a b n 2 x y z 1 (a+n/2) b:=by
  have he:semXIR I Solve.z51.ir s=push I 3006 6015 6021 s:=by
    simp only [Solve.z51,push,fields,mark,moveStack,Op.ir,semXIR_seq,
      Writer.save,Writer.advWrite,Writer.write,Writer.adv]
  rw [he]
  exact push_ok (f:=3006) (g:=6015) (h:=6021) I h hs hl.phase hh
    (by unfold selectReg;decide) (by unfold selectReg;decide) (by unfold selectReg;decide)
    h.ready.one hl.south hl.target hl.half
theorem z52_ok (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp 1 a b n 3 x y z) (hl:Control.Loaded s.M 1 a b n 3 x y z)
    (hh:sp+16≤65536) :
    Pushed s.M (decS 200 (semXIR I Solve.z52.ir s)).M sp 1 a b n 3 x y z 1 a (b+n/2):=by
  have he:semXIR I Solve.z52.ir s=push I 3006 6020 6016 s:=by
    simp only [Solve.z52,push,fields,mark,moveStack,Op.ir,semXIR_seq,
      Writer.save,Writer.advWrite,Writer.write,Writer.adv]
  rw [he]
  exact push_ok (f:=3006) (g:=6020) (h:=6016) I h hs hl.phase hh
    (by unfold selectReg;decide) (by unfold selectReg;decide) (by unfold selectReg;decide)
    h.ready.one hl.start hl.east hl.half
theorem z54_ok (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp 1 a b n 5 x y z) (hl:Control.Loaded s.M 1 a b n 5 x y z)
    (hh:sp+16≤65536) :
    Pushed s.M (decS 200 (semXIR I Solve.z54.ir s)).M sp 1 a b n 5 x y z 1 (a+n/2) (b+n/2):=by
  have he:semXIR I Solve.z54.ir s=push I 3006 6015 6016 s:=by
    simp only [Solve.z54,push,fields,mark,moveStack,Op.ir,semXIR_seq,
      Writer.save,Writer.advWrite,Writer.write,Writer.adv]
  rw [he]
  exact push_ok (f:=3006) (g:=6015) (h:=6016) I h hs hl.phase hh
    (by unfold selectReg;decide) (by unfold selectReg;decide) (by unfold selectReg;decide)
    h.ready.one hl.south hl.east hl.half
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriPushArms
section SourceSeparateTriRoute
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
variable {x y ty:Nat}
def check (i:Nat) (p q:Op):=Op.seq (.block [.op .eq 6018 6019 (5200+i)]) (.branch 6018 p q)
inductive Route (p:Nat):Op→Op→Prop
  | last (b:Op):Route p b b
  | take (b q:Op):Route p (check p b q) b
  | skip {i:Nat} (hi:i < p) (b:Op) {q r:Op} (more:Route p q r) :
      Route p (check i b q) r
attribute [local irreducible] semXIR turn turns
theorem loaded_copy (h:Control.Loaded M ty a b n p x y z)
    (hf : ∀ i,i≠6018→ rd N i=rd M i):Control.Loaded N ty a b n p x y z:=by
  constructor
  all_goals rw [hf _ (by decide)]
  · exact h.kind
  · exact h.start
  · exact h.target
  · exact h.width
  · exact h.phase
  · exact h.ix
  · exact h.iy
  · exact h.iz
  · exact h.half
  · exact h.south
  · exact h.east
theorem compare (I:Array Word) (h:Control.Run s.M sp)
    (hl:Control.Loaded s.M ty a b n p x y z) (hp:p≤6) (hi:i≤p) (q r:Op) :
    ∃ t:St,Control.Run t.M sp∧Control.Loaded t.M ty a b n p x y z∧Control.Frame s.M t.M ∧
      semXIR I (check i q r).ir s=semXIR I (if i=p then q else r).ir t:=by
  let t:=semXIR I (.blk [.op .eq 6018 6019 (5200+i)]) s
  have hv:Tiny.Ready t.M:=by
    unfold t;rw [semXIR];exact h.ready.block (by simp +decide [Prim.dst,Tiny.frozen])
  have hf (j:Nat) (hj:j≠6018):rd t.M j=rd s.M j:=by
    unfold t;rw [semXIR];exact rd_set_ne hj.symm
  have hu:=run_copy h hv (fun j hj => hf j (by unfold fixed Control.protectedReg at hj;lia))
  have hs:=h.ready.size
  have hc:rd t.M 6018=XOp.eq.eval (toWord p) (toWord i):=by
    unfold t;rw [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (Bounds.below hs),
      hl.phase,h.idx i (by lia)]
  refine ⟨t,hu,loaded_copy hl hf,fun j hj => hf j (by unfold Control.stable at hj;lia),?_⟩
  rw [check,Op.ir,semXIR_seq]
  change semXIR I (.ite 6018 q.ir r.ir) t=_
  rw [semXIR,hc]
  by_cases he:i=p
  · subst i
    simp [XOp.eval]
  · have hn:toWord p≠toWord i:=by
      intro hw
      have:=congrArg BitVec.toNat hw
      rw [toNat_toWord (Nat.lt_of_le_of_lt hp (by decide)),toNat_toWord (by lia)] at this
      exact he this.symm
    simp only [ite_eq_right he,XOp.eval,ite_eq_right hn,ite_true]
theorem route_ok {q r:Op} (I:Array Word) (h:Control.Run s.M sp)
    (hl:Control.Loaded s.M ty a b n p x y z) (hp:p≤6) (hr:Route p q r) :
    ∃ t:St,Control.Run t.M sp∧Control.Loaded t.M ty a b n p x y z∧Control.Frame s.M t.M ∧
      semXIR I q.ir s=semXIR I r.ir t:=by
  induction hr generalizing s with
  | last => exact ⟨s,h,hl,fun _ _ => rfl,rfl⟩
  | take b q =>
    have hh:=compare I h hl hp le_rfl b q
    rw [ite_eq_left rfl] at hh
    exact hh
  | @skip i hi b q r _ ih =>
    obtain ⟨t,ht,hg,hf,he⟩:=compare I h hl hp hi.le b q
    rw [ite_eq_right hi.ne] at he
    obtain ⟨u,hu,hg',hf',he'⟩:=ih ht hg
    exact ⟨u,hu,hg',hf.trans hf',he.trans he'⟩
theorem route61_0:Route 0 Solve.z61 Solve.z49 :=
  .take Solve.z49 Solve.z60
theorem route61_1:Route 1 Solve.z61 Solve.z50 :=
  .skip (i:=0) (q:=Solve.z60) (by decide) Solve.z49 (
    .take Solve.z50 Solve.z59)
theorem route61_2:Route 2 Solve.z61 Solve.z51 :=
  .skip (i:=0) (q:=Solve.z60) (by decide) Solve.z49 (
    .skip (i:=1) (q:=Solve.z59) (by decide) Solve.z50 (
    .take Solve.z51 Solve.z58))
theorem route61_3:Route 3 Solve.z61 Solve.z52 :=
  .skip (i:=0) (q:=Solve.z60) (by decide) Solve.z49 (
    .skip (i:=1) (q:=Solve.z59) (by decide) Solve.z50 (
    .skip (i:=2) (q:=Solve.z58) (by decide) Solve.z51 (
    .take Solve.z52 Solve.z57)))
theorem route61_4:Route 4 Solve.z61 Solve.z53 :=
  .skip (i:=0) (q:=Solve.z60) (by decide) Solve.z49 (
    .skip (i:=1) (q:=Solve.z59) (by decide) Solve.z50 (
    .skip (i:=2) (q:=Solve.z58) (by decide) Solve.z51 (
    .skip (i:=3) (q:=Solve.z57) (by decide) Solve.z52 (
    .take Solve.z53 Solve.z56))))
theorem route61_5:Route 5 Solve.z61 Solve.z54 :=
  .skip (i:=0) (q:=Solve.z60) (by decide) Solve.z49 (
    .skip (i:=1) (q:=Solve.z59) (by decide) Solve.z50 (
    .skip (i:=2) (q:=Solve.z58) (by decide) Solve.z51 (
    .skip (i:=3) (q:=Solve.z57) (by decide) Solve.z52 (
    .skip (i:=4) (q:=Solve.z56) (by decide) Solve.z53 (
    .take Solve.z54 Solve.z55)))))
theorem route61_6:Route 6 Solve.z61 Solve.z55 :=
  .skip (i:=0) (q:=Solve.z60) (by decide) Solve.z49 (
    .skip (i:=1) (q:=Solve.z59) (by decide) Solve.z50 (
    .skip (i:=2) (q:=Solve.z58) (by decide) Solve.z51 (
    .skip (i:=3) (q:=Solve.z57) (by decide) Solve.z52 (
    .skip (i:=4) (q:=Solve.z56) (by decide) Solve.z53 (
    .skip (i:=5) (q:=Solve.z55) (by decide) Solve.z54 (
    .last Solve.z55))))))
theorem route76_0:Route 0 Solve.z76 Solve.z62 :=
  .take Solve.z62 Solve.z75
theorem route76_1:Route 1 Solve.z76 Solve.z63 :=
  .skip (i:=0) (q:=Solve.z75) (by decide) Solve.z62 (
    .take Solve.z63 Solve.z74)
theorem route76_2:Route 2 Solve.z76 Solve.z64 :=
  .skip (i:=0) (q:=Solve.z75) (by decide) Solve.z62 (
    .skip (i:=1) (q:=Solve.z74) (by decide) Solve.z63 (
    .take Solve.z64 Solve.z73))
theorem route76_3:Route 3 Solve.z76 Solve.z70 :=
  .skip (i:=0) (q:=Solve.z75) (by decide) Solve.z62 (
    .skip (i:=1) (q:=Solve.z74) (by decide) Solve.z63 (
    .skip (i:=2) (q:=Solve.z73) (by decide) Solve.z64 (
    .take Solve.z70 Solve.z72)))
theorem route76_4:Route 4 Solve.z76 Solve.z71 :=
  .skip (i:=0) (q:=Solve.z75) (by decide) Solve.z62 (
    .skip (i:=1) (q:=Solve.z74) (by decide) Solve.z63 (
    .skip (i:=2) (q:=Solve.z73) (by decide) Solve.z64 (
    .skip (i:=3) (q:=Solve.z72) (by decide) Solve.z70 (
    .take Solve.z71 Solve.z55))))
theorem route76_5:Route 5 Solve.z76 Solve.z55 :=
  .skip (i:=0) (q:=Solve.z75) (by decide) Solve.z62 (
    .skip (i:=1) (q:=Solve.z74) (by decide) Solve.z63 (
    .skip (i:=2) (q:=Solve.z73) (by decide) Solve.z64 (
    .skip (i:=3) (q:=Solve.z72) (by decide) Solve.z70 (
    .skip (i:=4) (q:=Solve.z55) (by decide) Solve.z71 (
    .last Solve.z55)))))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriRoute
section SourceHybridDecoderRectIssue
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
theorem fused (I:Array Word) (s:St) :
    semXIR I (.blk [.op .add 6027 6027 3006,.const 6012 1,.op .add 6031 6031 6028,
      .op .eq 6018 6031 6038]) s =
    semXIR I (.blk endOp) (semXIR I (.blk [.const 6012 1]) (semXIR I Tri.Writer.adv s)):=by
  simp only [semXIR,Tri.Writer.adv,endOp,runPrims_cons,runPrims_nil]
def issue (I:Array Word) (s:St):=commit I (switch I endOp Solve.z69 (start I s))
attribute [local irreducible] runPrims
theorem as_issue (I:Array Word) (s:St) :
    semXIR I Solve.z70.ir s=issue I s:=by
  simp only [Solve.z70,issue,commit,switch,start,clip,Tri.issued,Tri.callOps,Tri.Writer.save,
    Tri.Writer.advWrite,Tri.Writer.adv,Tri.Writer.write,Op.ir,semXIR_seq,fused]
  rfl
theorem launch (I:Array Word) (h:Run s.M sp) (hl:Loaded s.M 0 a u (2*b) 3 x y z)
    (hs:Instr s.M sp 0 a u (2*b) 3 x y z) (hx:x+d≤68096) (hb:a+2*b≤65536)
    (hy:y+d≤b) (hz:z+d≤b) (hd:fit (68096-x) b 9=d) :
    Commit s.M (decS 200 (semXIR I Solve.z70.ir s)).M sp a u b x y z d (next x y z b d):=by
  obtain ⟨hj,hc,hf⟩:=start_ok I h hl (by lia) hb (by lia) (by lia) hd
  have ht:Tri.Call (start I s).M sp x ((a+y)/2) (a+y) ((a+b+z)/2) d:=hj
  have hg:=advanced I ht.ready hc hx hy hz (by lia) ht.rows
  obtain ⟨hw,hk⟩:=job.move hj hg
  have hp:=hf.trans hk
  have h₀:=h.low
  have hr:=commit_ok I hw
    (Tri.instr_copy hs (fun i hi _ => hp.external _ (Nat.le_trans h₀ hi))) hg.clk
  rw [as_issue]
  exact ⟨hr.dec.task,hr.dec.written,fun i hi => (hr.dec.keep _ hi).trans (hp _ hi.1)⟩
theorem issue_step (I:Array Word) (h:Run s.M sp)
    (hs:Instr s.M sp 0 a u (2*b) 3 x y z) (hx:x+d≤68096) (hb:a+2*b≤65536)
    (hy:y+d≤b) (hz:z+d≤b) (hd:fit (68096-x) b 9=d) (hl:64≤b) :
    Commit s.M (decS 200 (semXIR I Solve.z116.ir s)).M sp a u b x y z d (next x y z b d):=by
  obtain ⟨t,ht,hg,hf,he⟩:=lu_large I h hs (by lia) (by lia)
  obtain ⟨v,hv,hw,hk,hj⟩:=Tri.route_ok I ht hg (by decide) Tri.route76_3
  have hp:=hf.trans hk
  have h₀:=h.low
  have hr:=launch I hv hw (Tri.instr_copy hs (fun i hi _ => hp.external _ (Nat.le_trans h₀ hi)))
    hx hb hy hz hd
  rw [he,hj]
  exact ⟨hr.task,hr.written,fun i hi => (hr.keep _ hi).trans (hp _ hi.1)⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderRectIssue
section SourceHybridDecoderRectBlock
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
variable {r i l v:Nat}
def remote (sp t:Nat):=Tri.guard sp t∧(t < matrixBase∨matrixBase+68096*32768≤t)
def inside (x z r c i k:Nat):=x≤ i∧i < x+r∧z≤k∧k < z+c
noncomputable def total (M:Mem) (i k y d:Nat) :=
  ∑ u∈Finset.range d,Tri.cell M i (y+u) * Tri.cell M (y+u) k
structure Block (M N:Mem) (sp x y z r d c:Nat):Prop where
  keep : ∀ t,remote sp t→ rd N t=rd M t
  same : ∀ i k,i < 68096→k < 65536 → ¬inside x z r c i k→Tri.cell N i k=Tri.cell M i k
  eqn : ∀ i k,inside x z r c i k→Tri.cell N i k=Tri.cell M i k + total M i k y d
theorem Block.nil (M:Mem) (sp x y z r d c:Nat) (h:r=0∨d=0∨c=0) :
    Block M M sp x y z r d c :=
  ⟨fun _ _ => rfl,fun _ _ _ _ _ => rfl,fun i k hk => by
    have hz:d=0:=by unfold inside at hk;lia
    simp [hz,total]⟩
theorem Block.read (h:Block M N sp x y z r d c)
    (hi:i < 68096) (hk:k < 65536) (hy:j+l≤x) (hz:j+l≤z) (hu:z≤65536) :
    total N i k j l=total M i k j l:=by
  unfold total
  apply Finset.sum_congr rfl
  intro t ht
  have hm:=Finset.mem_range.mp ht
  rw [h.same _ _ hi (by lia) (by unfold inside;lia),
      h.same _ _ (by lia) hk (by unfold inside;lia)]
theorem Block.across (h:Block M N sp x y z r d c)
    (g:Block N P sp x y (z+c) r d v) (hx:x+r≤68096) (hz:z+c+v≤65536)
    (hy:y+d≤x) (hw:y+d≤z):Block M P sp x y z r d (c+v):=by
  refine ⟨fun t ht => (g.keep _ ht).trans (h.keep _ ht),?_,?_⟩
  · intro i k hi hk hn
    unfold inside at hn
    exact (g.same _ _ hi hk (by unfold inside;omega)).trans
      (h.same _ _ hi hk (by unfold inside;omega))
  intro i k hn
  unfold inside at hn
  by_cases hl:k < z+c
  · exact (g.same _ _ (Nat.lt_of_lt_of_le hn.2.1 hx) (by omega) (by unfold inside;omega)).trans
      (h.eqn _ _ (by unfold inside;exact ⟨hn.1,⟨hn.2.1,⟨hn.2.2.1,hl⟩⟩⟩))
  rw [g.eqn _ _ (by unfold inside;omega),h.same _ _ (Nat.lt_of_lt_of_le hn.2.1 hx) (by omega) (by unfold inside;omega),
    h.read (Nat.lt_of_lt_of_le hn.2.1 hx) (by omega) hy hw (by omega)]
theorem Block.down (h:Block M N sp x y z r d c)
    (g:Block N P sp (x+r) y z v d c) (hx:x+r+v≤68096) (hz:z+c≤65536)
    (hy:y+d≤x) (hw:y+d≤z):Block M P sp x y z (r+v) d c:=by
  refine ⟨fun t ht => (g.keep _ ht).trans (h.keep _ ht),?_,?_⟩
  · intro i k hi hk hn
    unfold inside at hn
    exact (g.same _ _ hi hk (by unfold inside;omega)).trans
      (h.same _ _ hi hk (by unfold inside;omega))
  intro i k hn
  unfold inside at hn
  by_cases hl:i < x+r
  · exact (g.same _ _ (by omega) (Nat.lt_of_lt_of_le hn.2.2.2 hz) (by unfold inside;omega)).trans
      (h.eqn _ _ (by unfold inside;exact ⟨hn.1,⟨hl,hn.2.2⟩⟩))
  rw [g.eqn _ _ (by unfold inside;omega),h.same _ _ (by omega) (Nat.lt_of_lt_of_le hn.2.2.2 hz) (by unfold inside;omega),
    h.read (by omega) (Nat.lt_of_lt_of_le hn.2.2.2 hz) hy hw (by omega)]
theorem Block.inner (h:Block M N sp x y z r d c)
    (g:Block N P sp x (y+d) z r v c) (hx:x+r≤68096) (hz:z+c≤65536)
    (hy:y+d+v≤x) (hw:y+d+v≤z):Block M P sp x y z r (d+v) c:=by
  refine ⟨fun t ht => (g.keep _ ht).trans (h.keep _ ht),?_,?_⟩
  · intro i k hi hk hn
    exact (g.same _ _ hi hk hn).trans (h.same _ _ hi hk hn)
  intro i k hn
  have ht:=hn
  unfold inside at ht
  rw [g.eqn _ _ hn,h.eqn _ _ hn,h.read (Nat.lt_of_lt_of_le ht.2.1 hx) (Nat.lt_of_lt_of_le ht.2.2.2 hz) hy hw (by lia),add_assoc]
  unfold total
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderRectBlock
section SourceHybridDecoderRectMatrix
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
variable {i r:Nat}
theorem upper (hx:x+d≤68096) (hz:z+d≤65536)
    {v:Nat} (hv:v < matrixBase∨matrixBase+68096*32768≤v):Tri.beyond x (z/2) d v:=by
  intro j hj
  unfold Tri.atRow
  lia
theorem scalar_guard (hi:i < 68096) (hk:k < 65536) :
    Tri.guard 65536 (Tri.atRow i 0 + k/2):=by
  unfold Tri.guard Tri.atRow matrixBase
  omega
theorem unaffected (hi:i < 68096) (hk:k < 65536) (hx:x+d≤68096)
    (hz:z+d≤65536) (he:z%2=0) (ho : ¬inside x z d d i k) :
    Tri.beyond x (z/2) d (Tri.atRow i 0 + k/2):=by
  intro j hj
  unfold Tri.atRow
  unfold inside at ho
  by_cases hr:x+j=i
  · rw [hr];lia
  lia
theorem block_of_update (h:Tri.Updated M N sp x (y/2) y (z/2) d)
    (hx:x+d≤68096) (hz:z+d≤65536) (hy:y%2=0) (he:z%2=0) :
    Block M N sp x y z d d d:=by
  have hs:=h.run.high
  refine ⟨fun v hv => h.keep _ (by unfold remote Tri.guard at hv;unfold Tri.guard;lia)
    (upper hx hz hv.2),?_,?_⟩
  · intro i k hi hk ho
    unfold Tri.cell lane
    rw [h.keep _ (scalar_guard hi hk) (unaffected hi hk hx hz he ho)]
  intro i k hin
  unfold inside at hin
  have hg:=h.eqn (i-x) (by lia) (k-z) (by lia)
  simp only [Tri.side_cell,show x+(i-x)=i by lia,show 2*(z/2)=z by lia,
    show 2*(y/2)=y by lia,show z+(k-z)=k by lia] at hg
  exact hg
theorem Commit.frame {q:Step} (h:Commit M N sp a u b x y z d q)
    (hs:sp+8≤65536) (i k:Nat):Tri.cell N i k=Tri.cell M i k:=by
  unfold Tri.cell lane
  rw [h.keep _ (by unfold unchangedAt stable Tri.atRow matrixBase;lia)]
theorem Commit.before {q:Step} (h:Commit M N sp a u b x y z d q)
    (hs:sp+8≤65536) (hl:7000≤sp)
    (hg:Block N P sp x (a+y) (a+b+z) d d d) :
    Block M P sp x (a+y) (a+b+z) d d d:=by
  refine ⟨fun t ht => (hg.keep _ ht).trans (h.keep _
    (by unfold remote Tri.guard at ht;unfold unchangedAt stable;lia)),
    fun i k hi hk ho => (hg.same _ _ hi hk ho).trans (h.frame hs i k),?_⟩
  intro i k hi
  rw [hg.eqn _ _ hi,h.frame hs]
  simp only [total,h.frame hs]
theorem issue_product (I:Array Word) (h:Run s.M sp)
    (hs:Instr s.M sp 0 a u (2*b) 3 x y z) (hx:x+d≤68096) (hb:a+2*b≤65536)
    (hy:y+d≤b) (hz:z+d≤b) (hd:fit (68096-x) b 9=d) (hl:64≤b)
    (hr:a+b≤x) (he:(a+y)%2=0) (hf:(a+b+z)%2=0)
    (hj:j≤9) (hn:d=Cycles.width j) :
    let t:=Scan.turns I (1+Cycles.matrix j) s
    Run t.M sp∧holds t.M sp a u b (next x y z b d) ∧
      Block s.M t.M sp x (a+y) (a+b+z) d d d:=by
  have ht:=issue_step I h hs hx hb hy hz hd hl
  have hh:=h.high
  have hg:=h.low
  have hv:=Tri.multiply (s:=decS 200 (semXIR I Solve.z116.ir s)) I ht.task hj hn hx
    (by lia) (by lia) (by lia)
  have hp:=block_of_update hv hx (by lia) he hf
  have hc:=Tri.instr_copy ht.written
    (fun v hv' hv'' => hv.keep _ (by unfold Tri.guard;exact .inr (.inr (.inr (.inl ⟨Nat.le_trans hg hv',Nat.lt_of_lt_of_le hv'' hh⟩))))
      (upper hx (by lia:a+b+z+d≤65536) (v:=v) (.inl (by unfold matrixBase;lia))))
  rw [Pivot.turns_add]
  exact ⟨hv.run,hc,ht.before hh hg hp⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderRectMatrix
section SourceHybridDecoderRectBand
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
variable {i l:Nat}
structure Job (a b x d j:Nat):Prop where
  full:a+2*b≤65536
  large:64≤b
  low:a+b≤x
  high:x+d≤68096
  columns:a%2=0
  even:b%2=0
  narrow:fit (68096-x) b 9=d
  depth:j≤9
  exactDim:d=Cycles.width j
theorem Job.pos (h:Job a b x d j):d > 0:=by
  rw [h.exactDim,Cycles.width];positivity
theorem Job.evenDim (h:Job a b x d j):d%2=0:=by
  rw [h.exactDim,Cycles.width];omega
def toCol (x y l b d:Nat):Step:=if l=b then colStep x y b d else ⟨3,x,y,l⟩
def toRow (x l b d:Nat):Step:=if l=b then rowStep x d else ⟨3,x,l,0⟩
theorem stripe (I:Array Word) (g:Job a b x d j) (h:Run s.M sp)
    (hs:Instr s.M sp 0 a u (2*b) 3 x y 0) (hy:y+d≤b) (he:y%2=0)
    (i:Nat) (hi:i*d≤b) :
    let t:=Scan.turns I (i*(1+Cycles.matrix j)) s
    Run t.M sp∧holds t.M sp a u b (toCol x y (i*d) b d) ∧
      Block s.M t.M sp x (a+y) (a+b) d d (i*d):=by
  have hp:=g.pos
  have hf:=g.full
  have hl:=g.low
  have hv:=g.columns
  have hb:=g.even
  induction i with
  | zero =>
    rw [zero_mul,zero_mul,toCol,ite_eq_right (by lia)]
    exact ⟨h,hs,Block.nil _ _ _ _ _ _ _ _ (.inr (.inr rfl))⟩
  | succ i ih =>
    rw [Nat.succ_mul] at hi
    obtain ⟨hr,hc,ht⟩:=ih (by lia)
    rw [toCol,ite_eq_right (by lia)] at hc
    have hz:i*d%2=0:=by rw [Nat.mul_mod,g.evenDim,mul_zero];decide
    have hw:Instr (Scan.turns I (i*(1+Cycles.matrix j)) s).M sp 0 a u (2*b) 3 x y (i*d):=hc
    obtain ⟨hn,hn',hf'⟩:=issue_product I hr hw g.high hf hy hi g.narrow g.large hl
      (by lia) (by lia) g.depth g.exactDim
    rw [Nat.succ_mul,Nat.succ_mul,Pivot.turns_add]
    exact ⟨hn,hn',ht.across hf' g.high (by lia) (by lia) (by lia)⟩
theorem slab (I:Array Word) (g:Job a b x d j) (h:Run s.M sp)
    (hs:Instr s.M sp 0 a u (2*b) 3 x 0 0) (hm:m*d=b)
    (i:Nat) (hi:i*d≤b) :
    let t:=Scan.turns I (i*(m*(1+Cycles.matrix j))) s
    Run t.M sp∧holds t.M sp a u b (toRow x (i*d) b d) ∧
      Block s.M t.M sp x a (a+b) d (i*d) b:=by
  have hp:=g.pos
  have hf:=g.full
  have hl:=g.low
  have hb:=g.large
  induction i with
  | zero =>
    rw [zero_mul,zero_mul,toRow,ite_eq_right (Bounds.apart hb)]
    exact ⟨h,hs,Block.nil _ _ _ _ _ _ _ _ (.inr (.inl rfl))⟩
  | succ i ih =>
    rw [Nat.succ_mul] at hi
    obtain ⟨hr,hc,ht⟩:=ih (by omega)
    rw [toRow,ite_eq_right (by omega)] at hc
    have hz:i*d%2=0:=by rw [Nat.mul_mod,g.evenDim,mul_zero];decide
    have hw:Instr (Scan.turns I (i*(m*(1+Cycles.matrix j))) s).M sp 0 a u (2*b) 3 x (i*d) 0:=hc
    obtain ⟨hn,hn',hf'⟩:=stripe I g hr hw hi hz m hm.le
    rw [hm,toCol,ite_eq_left rfl] at hn'
    rw [hm] at hf'
    rw [Nat.succ_mul,Nat.succ_mul,Pivot.turns_add]
    exact ⟨hn,hn',ht.inner hf' g.high (by omega) (by omega) (by omega)⟩
def slabTime (j m:Nat):=m^2 * (Cycles.matrix j + 1)
theorem band (I:Array Word) (g:Job a b x d j) (h:Run s.M sp)
    (hs:Instr s.M sp 0 a u (2*b) 3 x 0 0) (hm:m*d=b) :
    let t:=Scan.turns I (slabTime j m) s
    Run t.M sp∧holds t.M sp a u b (rowStep x d) ∧
      Block s.M t.M sp x a (a+b) d b b:=by
  obtain ⟨hr,hc,ht⟩:=slab I g h hs hm m hm.le
  rw [hm,toRow,ite_eq_left rfl] at hc
  rw [hm] at ht
  rw [show slabTime j m=m*(m*(1+Cycles.matrix j)) by unfold slabTime;ring]
  exact ⟨hr,hc,ht⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderRectBand
section SourceHybridDecoderRectBatch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
variable {i l r:Nat}
open Cycles
def cursor (x:Nat):Step:=if x=68096 then ⟨4,x,0,0⟩ else ⟨3,x,0,0⟩
structure Batch (M N:Mem) (sp a u b x r:Nat):Prop where
  run:Run N sp
  done:holds N sp a u b (cursor (x+r))
  board:Block M N sp x a (a+b) r b b
theorem Batch.start (h:Run M sp) (hs:Instr M sp 0 a u (2*b) 3 x 0 0)
    (hx:x < 68096):Batch M M sp a u b x 0:=by
  exact ⟨h,by rw [cursor,ite_eq_right (by omega)];exact hs,Block.nil _ _ _ _ _ _ _ _ (.inl rfl)⟩
theorem Batch.current (h:Batch M N sp a u b x r) (hx:x+r < 68096) :
    Instr N sp 0 a u (2*b) 3 (x+r) 0 0:=by
  have he:=h.done
  rw [cursor,ite_eq_right (Nat.ne_of_lt hx)] at he
  exact he
theorem Batch.append (I:Array Word) (h:Batch M s.M sp a u b x r)
    (hl:a+b≤x) (g:Job a b (x+r) d j) (hm:m*d=b) :
    Batch M (Scan.turns I (slabTime j m) s).M sp a u b x (r+d):=by
  have hp:=g.pos
  have hh:=g.high
  have hu:=g.full
  obtain ⟨hr,hc,ht⟩:=band I g h.run (h.current (by lia)) hm
  refine ⟨hr,?_,h.board.down ht hh (by lia) hl le_rfl⟩
  rw [← Nat.add_assoc]
  exact hc
structure Layout (a b j:Nat):Prop where
  full:a+2*b≤65536
  columns:a%2=0
  level:j≤9
  dim:b=width j
theorem Layout.even (h:Layout a b j):b%2=0:=by rw [h.dim,width];omega
theorem Layout.large (h:Layout a b j):64≤b:=by
  rw [h.dim,width];have:0 < (2:Nat)^j:=by positivity
  lia
theorem fit_full (g:b≤m) (j:Nat):fit m b j=b:=by
  induction j with
  | zero => rfl
  | succ j ih => rw [fit,ih,ite_eq_right (by lia)]
theorem rows (I:Array Word) (h:Run s.M sp) (g:Layout a b j)
    (hs:Instr s.M sp 0 a u (2*b) 3 (a+b) 0 0) (i:Nat)
    (hi:a+b+i*b≤68096) :
    Batch s.M (Scan.turns I (i*(matrix j+1)) s).M sp a u b (a+b) (i*b):=by
  have hu:=g.full
  induction i with
  | zero =>
    rw [zero_mul,zero_mul]
    exact Batch.start h hs (by lia)
  | succ i ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at hi
    have hg:Job a b (a+b+i*b) b j:=⟨hu,g.large,Nat.le_add_right _ _,hi,g.columns,g.even,
      fit_full (by lia) _,g.level,g.dim⟩
    have hr:=(ih (by lia)).append I le_rfl hg (one_mul b)
    rw [show slabTime j 1=matrix j+1 by unfold slabTime;ring] at hr
    rw [Nat.succ_mul,Nat.succ_mul,Pivot.turns_add]
    exact hr
theorem short (h:Layout a b j) (hj:4≤j) :
    fit 512 b 9=512∧b/512*512=b:=by
  rw [h.dim]
  have hs : ∀ j:Fin 10,4≤j.val →
      fit 512 (width j.val) 9=512∧width j.val/512*512=width j.val:=by decide +kernel
  exact hs ⟨j,Nat.lt_succ_of_le h.level⟩ hj
theorem medium (h:Layout a b j) (hj:6≤j) :
    fit 2560 b 9=2048∧b/2048*2048=b:=by
  rw [h.dim]
  have hs : ∀ j:Fin 10,6≤j.val →
      fit 2560 (width j.val) 9=2048∧width j.val/2048*2048=width j.val:=by decide +kernel
  exact hs ⟨j,Nat.lt_succ_of_le h.level⟩ hj
theorem short_append (I:Array Word) (g:Layout a b j) (hj:4≤j)
    (h:Batch M s.M sp a u b (a+b) r) (hr:a+b+r+512=68096) :
    Batch M (Scan.turns I (slabTime 3 (b/512)) s).M sp a u b (a+b) (r+512):=by
  obtain ⟨hf,hd⟩:=short g hj
  exact h.append I le_rfl ⟨g.full,g.large,Nat.le_add_right _ _,hr.le,g.columns,g.even,
    by rw [show 68096-(a+b+r)=512 by omega];exact hf,
    by decide,by decide⟩ hd
theorem medium_append (I:Array Word) (g:Layout a b j) (hj:6≤j)
    (h:Batch M s.M sp a u b (a+b) r) (hr:a+b+r+2560=68096) :
    Batch M (Scan.turns I (slabTime 5 (b/2048)) s).M sp a u b (a+b) (r+2048):=by
  obtain ⟨hf,hd⟩:=medium g hj
  exact h.append I le_rfl ⟨g.full,g.large,Nat.le_add_right _ _,by omega,g.columns,g.even,
    by rw [show 68096-(a+b+r)=2560 by omega];exact hf,by decide,by decide⟩ hd
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderRectBatch
section SourceHybridDecoderRectComplete
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Work
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k c m u d:Nat}
variable {i l r:Nat}
open Cycles
def expense (b j i:Nat) :=
  (2*i+1 + 2560/b)*(matrix j+1) +
    (if 6≤j then slabTime 5 (b/2048) else 0) +
    (if 4≤j then slabTime 3 (b/512) else 0)
theorem complete (I:Array Word) (h:Run s.M sp) (g:Layout a b j)
    (hs:Instr s.M sp 0 a u (2*b) 3 (a+b) 0 0)
    (ha:a + 2*b*(i+1)=65536) :
    Batch s.M (Scan.turns I (expense b j i) s).M sp a u b (a+b) (68096-(a+b)):=by
  have hx:a+b+(2*i+1 + 2560/b)*b+tailRows j=68096:=by
    have he:(2*i+1 + 2560/b)*b+tailRows j=b*(2*i+1)+2560:=by
      rw [mul_comm,g.dim];exact partition_one _ _ (by have:=g.level;exact Nat.lt_of_le_of_lt this (by decide))
    rw [Nat.add_assoc,he]
    calc
      _=a + 2*b*(i+1) + 2560:=by ring
      _=_:=by rw [ha]
  have hf:=rows I h g hs (2*i+1 + 2560/b) (by lia)
  unfold expense
  unfold tailRows at hx
  by_cases hj:6≤j
  · have h4:4≤j:=Nat.le_trans (by decide) hj
    rw [ite_eq_left h4,ite_eq_left hj] at hx
    rw [ite_eq_left hj,ite_eq_left h4,Pivot.turns_add,Pivot.turns_add]
    have hh:=medium_append I g hj hf (by lia)
    have ht:=short_append I g h4 hh (by lia)
    rw [show (2*i+1 + 2560/b)*b+2048+512=68096-(a+b) by lia] at ht
    exact ht
  rw [ite_eq_right hj] at hx
  rw [ite_eq_right hj,add_zero]
  by_cases h4:4≤j
  · rw [ite_eq_left h4] at hx
    rw [ite_eq_left h4,Pivot.turns_add]
    have ht:=short_append I g h4 hf (by lia)
    rw [show (2*i+1 + 2560/b)*b+512=68096-(a+b) by lia] at ht
    exact ht
  rw [ite_eq_right h4] at hx
  rw [ite_eq_right h4,add_zero,← show (2*i+1+2560/b)*b=68096-(a+b) by lia]
  exact hf
theorem end_phase (g:Layout a b j)
    (h:Batch M N sp a u b (a+b) (68096-(a+b))) :
    Instr N sp 0 a u (2*b) 4 68096 0 0:=by
  have hf:=g.full
  have he:=h.done
  rw [show a+b+(68096-(a+b))=68096 by lia,cursor,ite_eq_left rfl] at he
  exact he
def budget:Nat→Nat→Nat
  | 0,i => panel (2560 + 64*(i+1))
  | j+1,i => budget j (2*i+1) + budget j (2*i) + triangular j + 5 + expense (width j) j i
set_option maxHeartbeats 2500000 in
theorem consumes:budget 10 0≤1850000000:=by decide +kernel
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.Rect
end SourceHybridDecoderRectComplete
