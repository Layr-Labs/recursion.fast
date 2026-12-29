import PackedV15RestorePackPrepared
section SourceOrdinaryKSDualSyn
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
def synBody:=synFirst ++ [.repeatK 202 6001 68096 Dual.z32] ++ synSecond ++
    [.repeatK 202 6309 16096 Dual.z32]
def sv (M:Mem) (j:Nat) (k:Axis):H :=
   dot M rhsBase ds 48 j 68096 k + dot M Copies.backup (ds+12*68096) 48 j 16096 k
theorem synBody_spec (h:Regs s.M) (he:rd s.M 5303=toWord j) (hj:j < 75)
    (hw:span s.M ds 84192) :
    let u:=run I synBody s
    Shift s.M u.M dry∧Acc u.M (sv s.M j):=by
  obtain ⟨h1,hm,hv,hg,hj',hc⟩:=synFirst_spec (I:=I) h he hj
  have h1':=dry_regs h h1
  have hw':=span_shift (r:=0) (m:=68096) hw (by decide) h1.frame dry_small (by unfold ds;decide)
  obtain ⟨h2,hv',hc'⟩:=dot_loop (I:=I) h1' Dual.z32 head_32 (a:=6116) (c:=48)
    (by decide) (by unfold PW sites;decide) h1'.stride h1'.goals (le_refl 68096) (by decide)
    (by decide) (by intro _ _;unfold rhsBase;lia) hm hj' hv
    (by unfold ds;decide) (by unfold ds;decide) hw' hc
  have h12:=h1.merge h2 (Y:=dry) (fun _ h => h.elim id Or.inl)
  obtain ⟨h3,hm'⟩:=synSecond_spec (I:=I) h2.ok
    ((h2.frame 5311 (by decide) (by unfold PW sites;lia)).trans hg)
  have h13:=h12.merge h3 (Y:=dry) (by unfold dry PW;tauto)
  have h3':=dry_regs h h13
  have hw'':=span_shift (r:=68096) (m:=16096) hw (by decide) h13.frame dry_small (by unfold ds;decide)
  have hs':=(h3.frame 5314 (by decide) (by lia)).trans
    ((h2.frame 5314 (by decide) (by unfold PW sites;lia)).trans hj')
  have hc'':=acc_keep hc' (N:=_) (fun _ _ _ => h3.frame _ (by lia) (by lia))
  obtain ⟨h4,_,hu⟩:=dot_loop (I:=I) h3' Dual.z32 head_32 (a:=6116) (c:=48)
    (by decide) (by unfold PW sites;decide) h3'.stride h3'.held (le_refl 16096) (by decide)
    (by decide) (by intro _ _;unfold Copies.backup;lia) hm' hs'
    ((h3.frame 5309 (by decide) (by lia)).trans hv') (by unfold ds;decide)
    (by unfold ds;decide) hw'' hc''
  have ht1:=dot_high (a:=rhsBase) (b:=ds) (c:=48) (j:=j) (n:=68096) h1.frame dry_small
    (by unfold rhsBase;decide) (by unfold ds;decide)
  have ht2:=dot_high (a:=Copies.backup) (b:=ds+12*68096) (c:=48) (j:=j) (n:=16096)
    h13.frame dry_small (by unfold Copies.backup;decide) (by unfold ds;decide)
  rw [synBody,append,append,append,step_single,step_single]
  refine ⟨h13.merge h4 (fun _ h => h.elim id Or.inl),?_⟩
  unfold sv
  simpa only [ht1,ht2,Pi.zero_apply,zero_add] using hu
theorem head_33:flat Dual.z33=synBody ++ many (emit false) 12 ++ [inc 5303]:=by rfl
theorem syn_step (h:Regs s.M) (he:rd s.M 5303=toWord j) (hj:j<75)
    (hw:span s.M ds 84192) (ht:rd s.M 5313=toWord (synd+12*j)) :
    let u:=step I Dual.z33 s
    Shift s.M u.M (frame (synd+12*j) 1)∧rd u.M 5303=toWord (j+1) ∧
      rd u.M 5313=toWord (synd+12*(j+1))∧Row u.M (synd+12*j) (sv s.M j):=by
  obtain ⟨h1,hc⟩:=synBody_spec (I:=I) h he hj hw
  obtain ⟨h2,hp,hr⟩:=emit_all (I:=I) (f:=false) (x:=1) h1.ok hc rfl
    (by unfold synd;lia) (by unfold synd;lia)
    ((h1.frame 5313 (by decide) (by unfold dry PW sites BV;lia)).trans ht)
  obtain ⟨h3,hj⟩:=inc_spec (I:=I) (d:=5303) h2.ok (by unfold tmp;decide)
    ((h2.frame 5303 (by decide) (by unfold outputs synd;lia)).trans
      ((h1.frame 5303 (by decide) (by unfold dry PW BV sites;lia)).trans he))
  have h23:=h2.merge h3 (Y:=frame (synd+12*j) 1)
    (by unfold frame small outputs;intro;lia)
  rw [step_run,head_33,append,append]
  refine ⟨h1.merge h23 (fun k hw => hw.elim (fun h => .inl (dry_small _ h)) id),hj,?_,?_⟩
  · rw [h3.frame 5313 (by decide) (by lia),hp,show synd+12*(j+1)=synd+12*j+12 by lia]
  simp only [mul_one] at hr
  exact hr.move (fun _ hk _ => h3.frame _ (by unfold synd at hk;lia) (by unfold synd at hk;lia))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualSyn
section SourceOrdinaryKSDualSyndrome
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
def syndrome:=[const 5321 75] ++ [const 5303 0] ++ [const 5313 synd] ++ [.repeatK 201 5321 75 Dual.z33]
theorem span_saved (hw:span M ds 84192) (hf:Keep M N (frame synd 75)):span N ds 84192:=by
  apply span_move hw
  intro i hi hu
  exact hf _ (by unfold ds at hi;omega)
    (by unfold frame small synd;unfold ds at hi hu;omega)
theorem sv_saved (hf:Keep M N (frame synd 75)) (hj:j<75):sv N j=sv M j:=by
  have hh (k:Nat) (hl:65536≤k) (hu:k < synd):rd N k=rd M k :=
    hf k (by lia) (by unfold frame small;lia)
  have ha:dot N rhsBase ds 48 j 68096=dot M rhsBase ds 48 j 68096:=by
    apply dot_move
    · intro k hl hu;exact hh _ (by unfold ds at hl;lia) (by unfold ds at hu;unfold synd;lia)
    intro k hk;exact hh _ (by unfold rhsBase;lia) (by unfold rhsBase synd;lia)
  have hb:dot N Copies.backup (ds+12*68096) 48 j 16096 =
      dot M Copies.backup (ds+12*68096) 48 j 16096:=by
    apply dot_move
    · intro k hl hu;exact hh _ (by unfold ds at hl;lia) (by unfold ds at hu;unfold synd;lia)
    intro k hk;exact hh _ (by unfold Copies.backup;lia) (by unfold Copies.backup synd;lia)
  unfold sv
  rw [ha,hb]
theorem syndrome_spec (h:Regs s.M) (hw:span s.M ds 84192) :
    let u:=run I syndrome s
    Shift s.M u.M (frame synd 75) ∧ ∀ j:Lanes,Row u.M (synd+12*j.val) (sv s.M j.val):=by
  obtain ⟨h1,hc⟩:=set_spec (I:=I) (d:=5321) (n:=75) h.toGood (by unfold tmp;decide)
  obtain ⟨h2,hi⟩:=set_spec (I:=I) (d:=5303) (n:=0) h1.ok (by unfold tmp;decide)
  obtain ⟨h3,hp⟩:=set_spec (I:=I) (d:=5313) (n:=synd) h2.ok (by unfold tmp;decide)
  have h23:=h2.merge h3 (Y:=fun k => k=5303∨k=5313) (fun _ h => h)
  have hl:=h1.merge h23 (Y:=frame synd 75) (by unfold frame small;intro;lia)
  have hg:=h.via hl (fun _ w => (frame_safe (by unfold synd;decide) _ w).1)
  let R:=fun n M => rd M 5303=toWord n∧rd M 5313=toWord (synd+12*n) ∧
      ∀ j:Lanes,j.val<n→Row M (synd+12*j.val) (sv s.M j.val)
  have h0:R 0 (run I [const 5313 synd] (run I [const 5303 0] (run I [const 5321 75] s))).M :=
    ⟨(h3.frame _ (by decide) (by lia)).trans hi,hp,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have hmv (j:Nat) (M N:Mem) (hr:R j M) (hf:Tiny.Pres M N):R j N :=
    ⟨(hf _ (by decide)).trans hr.1,(hf _ (by decide)).trans hr.2.1,fun k hk =>
      (hr.2.2 k hk).move (fun _ ha _ => hf _ (by unfold synd at ha;lia))⟩
  have hn:=(h23.frame 5321 (by decide) (by lia)).trans hc
  rw [syndrome,append,append,append,step_single]
  obtain ⟨hh,_,_,hr⟩:=collect (I:=I) (c:=201) hg (by decide) (by decide) (by decide)
    (le_refl 75) (by decide) hn (frame_safe (a:=synd) (n:=75) (by unfold synd;decide)) Dual.z33 R h0 hmv (by
      rintro j u hj hu hf ⟨he,ht,hb⟩
      have hf':=hl.frame.add hf
      obtain ⟨ha,he',ht',hv⟩:=syn_step (I:=I) hu he hj (span_saved hw hf') ht
      rw [sv_saved hf' hj] at hv
      refine ⟨⟨ha.ok,ha.frame.simple (by intro i h;exact h.elim Or.inl (fun ha => Or.inr (by lia)))⟩,he',ht',?_⟩
      intro k hk
      by_cases hv':k.val=j
      · rw [hv'];exact hv
      exact (hb k (by lia)).move (fun _ ha' hb' => ha.frame _ (by unfold synd at ha';lia)
        (by unfold frame small;unfold synd at ha' hb' ⊢;lia)))
  exact ⟨⟨hh.ok,hl.frame.add hh.frame⟩,fun j => hr j j.isLt⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualSyndrome
section SourceOrdinaryKSDualBridge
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
def rhs (M:Mem) (i j:Nat) :=
  if i<68096 then packedRead M (rhsBase+48*i) j
  else packedRead M (Copies.backup+48*(i-68096)) j
def parity (M:Mem) (i:Nat):=reg M (ds+12*i)
def primal (M:Mem) (j:Lanes) (a:Slot):=rhs M (ix a).val j.val
theorem sv_sum (M:Mem) (j:Nat) (r:Axis) :
    sv M j r = ∑ i∈Finset.range 84192,rhs M i j * parity M i r:=by
  let f:=fun i => rhs M i j * parity M i r
  have he : ∑ i∈Finset.range 84192,f i =
      (∑ i∈Finset.range 68096,f i) + ∑ i∈Finset.range 16096,f (68096+i) :=
    Finset.sum_range_add f 68096 16096
  unfold sv dot
  rw [show (∑ i∈Finset.range 84192,rhs M i j * parity M i r) =
      (∑ i∈Finset.range 84192,f i) from rfl,he]
  refine congrArg₂ (fun u v:H => u+v) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i hi
    replace hi:=Finset.mem_range.mp hi
    unfold f rhs parity
    rw [ite_eq_left hi,mul_comm]
  apply Finset.sum_congr rfl
  intro i hi
  unfold f rhs parity
  rw [ite_eq_right (show ¬(68096+i<68096) by lia),
    show 68096+i-68096=i by lia,show ds+12*(68096+i)=ds+12*68096+12*i by lia,mul_comm]
theorem sum_dummy (f:Nat→H) (hz : ∀ i,68090≤ i→i<68096→f i=0) :
    (∑ i∈Finset.range 84192,f i) = ∑ i:Slot,f (ix i).val:=by
  let g:=fun i => f (if i<68090 then i else i+6)
  have h1 : ∑ i∈Finset.range 84192,f i =
      (∑ i∈Finset.range 68096,f i) + ∑ i∈Finset.range 16096,f (68096+i) :=
    Finset.sum_range_add f 68096 16096
  have h2 : ∑ i∈Finset.range 68096,f i =
      (∑ i∈Finset.range 68090,f i) + ∑ i∈Finset.range 6,f (68090+i) :=
    Finset.sum_range_add f 68090 6
  have h3 : ∑ i∈Finset.range 84186,g i =
      (∑ i∈Finset.range 68090,g i) + ∑ i∈Finset.range 16096,g (68090+i) :=
    Finset.sum_range_add g 68090 16096
  have h4 : ∑ i∈Finset.range 6,f (68090+i)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    replace hi:=Finset.mem_range.mp hi
    exact hz _ (by lia) (by lia)
  change _ = ∑ i:Fin 84186,g i.val
  rw [h1,h2,h4,add_zero,Fin.sum_univ_eq_sum_range g,h3]
  refine congrArg₂ (fun u v:H => u+v) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i hi
    unfold g;rw [ite_eq_left (Finset.mem_range.mp hi)]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [ite_eq_right (show ¬(68090+i<68090) by lia),show 68090+i+6=68096+i by lia]
theorem sv_syn {D:Data} (hd : ∀ i:Pos,Row M (ds+12*i.val) (D.D' i)) (j:Lanes) :
    sv M j.val=syn D.D (primal M j):=by
  have he (i:Pos):parity M i.val=D.D' i:=funext fun r => elem_eq (hd i r)
  funext r
  rw [sv_sum,sum_dummy]
  · unfold syn
    apply Finset.sum_congr rfl
    intro i _
    rw [he,D.actual];rfl
  intro i ha hb
  have hz:=he ⟨i,by lia⟩
  rw [D.dummy _ ha hb] at hz
  rw [hz,Pi.zero_apply,mul_zero]
theorem syndrome_table {D:Data} (h:Regs s.M)
    (hd : ∀ i:Pos,Row s.M (ds+12*i.val) (D.D' i))
    (he : ∀ j,syn D.D (primal s.M j)=D.syn j) :
    let u:=run I syndrome s
    Shift s.M u.M (frame synd 75)∧Table D u.M:=by
  have hw:span s.M ds 84192:=by
    intro i hi r
    exact read_elem (hd ⟨i,hi⟩ r).1
  obtain ⟨hs,hr⟩:=syndrome_spec (I:=I) h hw
  refine ⟨hs,?_,?_⟩
  · intro i
    exact (hd i).move (fun k ha hb => hs.frame k (by unfold ds at ha;omega)
      (by unfold frame small synd;unfold ds at ha hb;omega))
  intro j
  rw [← he j,← sv_syn hd]
  exact hr j
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualBridge
section SourceV15RestorePackOrthogonal
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {τ:Perm} {σ:Tiny.Order} {B:Tiny.Block} {z:Probe.Triple F 20}
abbrev Msg:=Fin 65536→H
def upperAct (M:Mem) (x:Msg) (i:Fin 65536) :=
  ∑ j:Fin 65536,Adjoint.upper M i.val j.val * x j
def lowerAct (M:Mem) (y:Msg) (i:Top) :=
  ∑ j:Fin 65536,Adjoint.lower M i.val j.val * y j
def topAct (M:Mem) (x:Msg):=lowerAct M (upperAct M x)
def heldAct (M:Mem) (x:Msg) (i:Tiny.Idx) :=
  ∑ j:Fin 65536,Adjoint.cell M (68096+i.val) j.val * x j
structure Equations (M N O:Mem):Prop where
  upper:Adjoint.Top M N 65536
  lower:Adjoint.Bottom N O 0
  frame:Keep M O live
  diag : ∀ i,i<65536→Adjoint.cell M i i≠0
theorem sum_swap {k n:Nat} (x:Fin k→H) (w:Fin n→H) (a:Fin n→Fin k→H) :
    (∑ i:Fin n,w i * (∑ j:Fin k,a i j * x j)) =
    ∑ j:Fin k,(∑ i:Fin n,w i * a i j) * x j:=by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul,mul_assoc]
theorem Equations.top (h:Equations M N O) (j:Fin 65536) (r:Axis) :
    (∑ i:Fin 65536,trow N i.val r * Adjoint.upper M i.val j.val) =
    ∑ i:Tiny.Idx,weights M i.val r * Adjoint.cell M (68096+i.val) j.val:=by
  rw [Fin.sum_univ_eq_sum_range (fun i => trow N i r * Adjoint.upper M i j.val),
    Fin.sum_univ_eq_sum_range (fun i => weights M i r * Adjoint.cell M (68096+i) j.val)]
  exact h.upper.equation j.isLt (h.diag _ j.isLt) r
theorem Equations.bottom (h:Equations M N O) (j:Fin 65536) (r:Axis) :
    (∑ i:Top,trow O i.val r * Adjoint.lower M i.val j.val)=trow N j.val r:=by
  rw [Fin.sum_univ_eq_sum_range (fun i => trow O i r * Adjoint.lower M i j.val)]
  exact h.lower.equation h.frame j.isLt r
theorem Equations.equal (h:Equations M N O) (x:Msg) (r:Axis) :
    (∑ i:Top,trow O i.val r * topAct M x i) =
      ∑ i:Tiny.Idx,weights M i.val r * heldAct M x i:=by
  unfold topAct lowerAct heldAct
  rw [sum_swap (upperAct M x) (fun i:Top => trow O i.val r)
    (fun i j => Adjoint.lower M i.val j.val)]
  simp only [h.bottom]
  unfold upperAct
  rw [sum_swap x (fun i:Fin 65536 => trow N i.val r) (fun i j => Adjoint.upper M i.val j.val),
    sum_swap x (fun i:Tiny.Idx => weights M i.val r) (fun i j => Adjoint.cell M (68096+i.val) j.val)]
  simp only [h.top]
theorem Prepared.weights (h:Prepared M τ σ c z B) (i:Tiny.Idx) :
    Adjoint.weights M i.val=solved τ σ c z B i :=
  funext fun k => elem_eq (h.tail i k)
theorem Prepared.queue_eq (h:Prepared M τ σ c z B) (hf:Keep M O live) (p:Top)
    (hp:65536≤p.val):trow O p.val=mainTop τ σ c z (τ p):=by
  let i:Fin 2560:=⟨p.val-65536,by omega⟩
  have he:65536+i.val=p.val:=Nat.add_sub_of_le hp
  have hi:lastTop i=p:=Fin.ext he
  have hr:=h.queue i
  rw [hi,he] at hr
  have hu:Row O (base+12*p.val) (mainTop τ σ c z (τ p)):=hr.move fun j hj ht =>
    hf _ (by unfold base at hj;omega) (by unfold live frame small;unfold base at hj ht ⊢;omega)
  exact funext fun j => elem_eq (hu j)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackOrthogonal
section SourceV15RestorePackFactors
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
variable {τ:Perm} {σ:Tiny.Order} {B:Tiny.Block} {z:Probe.Triple F 20}
variable {D:Eliminate.Matrix H 65536 84186} {T:Eliminate.Matrix H 65536 68090}
structure Factors (M:Mem) (D:Eliminate.Matrix H 65536 84186)
    (T:Eliminate.Matrix H 65536 68090) (τ:Perm):Prop where
  diag : ∀ i,i<65536→Adjoint.cell M i i≠0
  top : ∀ x i,D x (topID i)=T x i
  lower : ∀ (x:Msg) (p:Top) (hp:(τ p).val<68090),T x ⟨(τ p).val,hp⟩=topAct M x p
  upper : ∀ x i,D x (bottomID i)=heldAct M x i
def grid (M N:Mem):Prop :=
  ∀ i j,i<84192→j<65536→Adjoint.cell N i j=Adjoint.cell M i j
theorem Factors.move (h:Factors M D T τ) (hg:grid M N):Factors N D T τ:=by
  refine ⟨fun i hi => by rw [hg _ _ (by lia) hi];exact h.diag i hi,h.top,?_,?_⟩
  · intro x p hp
    rw [h.lower x p hp]
    unfold topAct lowerAct upperAct Adjoint.lower Adjoint.upper
    apply Finset.sum_congr rfl
    intro i _
    rw [hg _ _ (by lia) i.isLt]
    apply congrArg _
    apply Finset.sum_congr rfl
    intro j _
    rw [hg _ _ (by lia) j.isLt]
  · intro x i
    rw [h.upper x i]
    unfold heldAct
    apply Finset.sum_congr rfl
    intro j _
    rw [hg _ _ (by lia) j.isLt]
theorem lower_unique (M:Mem) (x y:Msg)
    (he : ∀ i:Fin 65536,lowerAct M x (firstTop i)=lowerAct M y (firstTop i)):x=y:=by
  suffices ∀ n,∀ i:Fin 65536,i.val=n→x i=y i from funext fun i => this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro i rfl
    have hz:=he i
    unfold lowerAct at hz
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _
      (fun j => Adjoint.lower M (firstTop i).val j.val * y j) (Finset.mem_univ i)] at hz
    have hdiag:Adjoint.lower M (firstTop i).val i.val=1:=by
      rw [Adjoint.lower,ite_eq_left (show (firstTop i).val=i.val from rfl)]
    rw [hdiag,one_mul,one_mul] at hz
    refine add_right_cancel (hz.trans ?_)
    apply congrArg _
    apply Finset.sum_congr rfl
    intro j hj
    have hne:=(Finset.mem_erase.mp hj).1
    by_cases hj':j.val < i.val
    · rw [ih _ hj' j rfl]
    · have hv:(firstTop i).val≠j.val:=fun e => hne (Fin.ext e.symm)
      rw [Adjoint.lower,ite_eq_right hv,ite_eq_right (show ¬j.val < (firstTop i).val from hj'),zero_mul,zero_mul]
theorem upper_unique (M:Mem) (hd : ∀ i,i<65536→Adjoint.cell M i i≠0)
    (x y:Msg) (he:upperAct M x=upperAct M y):x=y:=by
  suffices ∀ n,∀ i:Fin 65536,65536-i.val=n→x i=y i from funext fun i => this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro i rfl
    have hz:=congrFun he i
    unfold upperAct at hz
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _
      (fun j => Adjoint.upper M i.val j.val * y j) (Finset.mem_univ i)] at hz
    have hdiag:Adjoint.upper M i.val i.val≠0:=by
      rw [Adjoint.upper,ite_eq_left (le_refl _)];exact hd i.val i.isLt
    apply mul_left_cancel₀ hdiag
    refine add_right_cancel (hz.trans ?_)
    apply congrArg _
    apply Finset.sum_congr rfl
    intro j hj
    have hne:=(Finset.mem_erase.mp hj).1
    by_cases hj':i.val < j.val
    · rw [ih (65536-j.val) (by omega) j rfl]
    · have hv : ¬ i.val≤j.val:=by
        have hx:j.val≠i.val:=fun e => hne (Fin.ext e);omega
      rw [Adjoint.upper,ite_eq_right hv,zero_mul,zero_mul]
theorem all_pivots (M:Mem) (hd : ∀ i,i<65536→Adjoint.cell M i i≠0) (y:Msg) :
    ∃ x,∀ i:Fin 65536,topAct M x (firstTop i)=y i:=by
  let f:Msg→Msg:=fun x i => topAct M x (firstTop i)
  have hin:Function.Injective f:=fun x y he =>
    upper_unique M hd _ _ (lower_unique M _ _ (fun i => congrFun he i))
  obtain ⟨x,hx⟩:=(Finite.surjective_of_injective hin) y
  exact ⟨x,fun i => congrFun hx i⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackFactors
section SourceV15RestorePackVanishing
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
theorem first_sum (he:c≤16096) (f:Tiny.Idx→H) :
    (∑ i:Tiny.Idx,if i.val<c then f i else 0) = ∑ j:Fin c,f (Fin.castLE he j):=by
  rw [← sum_filter]
  symm
  apply sum_bij (fun j _ => Fin.castLE he j)
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _,j.isLt⟩
  · intro x _ y _ he
    exact Fin.ext (congrArg (Fin.val (n:=16096)) he)
  · intro p hp
    exact ⟨⟨p.val,(mem_filter.mp hp).2⟩,mem_univ _,rfl⟩
  · intro j _;rfl
theorem held_split (τ:Perm) (z:Probe.Triple F 20) (he:c≤16096) (σ:Tiny.Order)
    (B:Tiny.Block) (g:Tiny.Idx→H) (r:Axis) :
    (∑ i:Tiny.Idx,solved τ σ c z B i r * g i) =
    ∑ i:Tiny.Idx,if c≤ i.val then raw τ σ c z (σ i) r *
      (g (σ i) + Tiny.inverseRow he B i (Tiny.selected he σ g)) else 0:=by
  let f:=raw τ σ c z
  have hd:(∑ i:Tiny.Idx,solved τ σ c z B i r * g i) =
      (∑ i:Tiny.Idx,if i.val < c then heldValue B σ f c i.val r * g (σ i) else 0) +
      ∑ i:Tiny.Idx,if c≤ i.val then f (σ i) r * g (σ i) else 0:=by
    rw [← Equiv.sum_comp σ (fun i => solved τ σ c z B i r * g i),← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [solved,Equiv.symm_apply_apply]
    by_cases hi:i.val < c
    · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_right (not_le.mpr hi),add_zero]
    · rw [ite_eq_right hi,ite_eq_right hi,ite_eq_left (le_of_not_gt hi),zero_add]
  rw [hd,first_sum he]
  simp only [heldValue,Fin.val_castLE,sum_mul]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi:c≤ i.val
  · simp only [ite_eq_left hi,Tiny.inverseRow,Tiny.selected,mul_add,mul_sum,mul_assoc,f]
    exact add_comm ..
  simp only [ite_eq_right hi,zero_mul,sum_const_zero,add_zero]
theorem held_unit (τ:Perm) (z:Probe.Triple F 20) (hv:Tiny.Valid he W' A c σ B)
    (hc:c≤6) (a:Fin c) (r:Axis) :
    (∑ i:Tiny.Idx,solved τ σ c z B i r * A i (76+a.val))=0:=by
  rw [held_split τ z he σ B (fun i => A i (76+a.val)) r]
  apply sum_eq_zero
  intro i _
  split
  · rename_i hi
    have hu:=hv.residual i (76+a.val) (by lia)
    rw [hv.identity a a.isLt,ite_eq_right (show i.val≠a.val by lia),
      ite_eq_right (not_lt.mpr hi)] at hu
    rw [← hu,mul_zero]
  · rfl
theorem held_zero (τ:Perm) (z:Probe.Triple F 20) (hv:Tiny.Valid he W' A c σ B)
    (hc:c≤6) (hw : ∀ x i,W' x i=Tiny.action A x i)
    (x:Fin c→H) (r:Axis) :
    (∑ i:Tiny.Idx,solved τ σ c z B i r * W' x i)=0:=by
  simp only [hw,Tiny.action]
  rw [sum_swap x (fun i => solved τ σ c z B i r) (fun i a => A i (76+a.val))]
  simp only [held_unit τ z hv hc,zero_mul,sum_const_zero]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackVanishing
section SourceV15RestorePackDummy
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {T:Eliminate.Matrix H 65536 68090}
theorem queue_dummy (h:Prepared M τ σ c z B) (hf:Keep M O live) (p:Top)
    (hp:65536≤p.val) (hd:68090≤(τ p).val):trow O p.val=0:=by
  have hn : ¬ selected τ σ c (τ p).val:=by
    rintro (⟨_,hu⟩|⟨i,_,hi⟩) <;> lia
  rw [h.queue_eq hf p hp,mainTop,initial,atPos,ite_eq_right hn]
theorem old_slot (τ:Perm) (S:Finset (Fin 68090))
    (ht : ∀ i:Top,∀ hi:(τ i).val < 68090,
      (⟨(τ i).val,hi⟩:Fin 68090)∈S↔i.val < 65536)
    (i:Top) (hu:(τ i).val < 68090) (a:Fin 68090)
    (hj:(⟨(τ i).val,hu⟩:Fin 68090)=a) (ha:a∈S):i.val < 65536 :=
  (ht i hu).mp (by rw [hj];exact ha)
attribute [local irreducible] Eliminate.basisSet
theorem kernel_unit (h:Factors M D T τ) (ht:FirstPivots T τ) (p:Top)
    (hd:68090≤(τ p).val) :
    ∃ x,(∀ i:Top,i.val<65536→topAct M x i=if i=p then 1 else 0) ∧
      ∀ a,T x a=0:=by
  obtain ⟨x,hx⟩:=all_pivots M h.diag (fun i => if firstTop i=p then 1 else 0)
  have h0 (i:Top) (hi:i.val < 65536):topAct M x i=if i=p then 1 else 0 :=
    hx ⟨i.val,hi⟩
  refine ⟨x,h0,(Eliminate.basisSet_kernel T x).mpr ?_⟩
  intro a ha
  obtain ⟨i,hi⟩:=τ.surjective ⟨a.val,by lia⟩
  have he:(τ i).val=a.val:=congrArg Fin.val hi
  have hu:(τ i).val < 68090:=by lia
  have hj:(⟨(τ i).val,hu⟩:Fin 68090)=a:=Fin.ext he
  have hi':i≠p:=fun h => (ne_of_lt (hu.trans_le hd)) (congrArg (fun i => (τ i).val) h)
  have hv:=old_slot τ (Eliminate.basisSet T) ht i hu a hj ha
  rw [← hj,h.lower,h0 _ hv,ite_eq_right hi']
theorem Equations.kernel_sum (e:Equations M N O) (h:Prepared M τ σ c z B)
    (f:Factors M D T τ) (hv:Tiny.Valid he W' A c σ B)
    (hc:c≤6) (hw : ∀ x i,W' x i=Tiny.action A x i)
    (V:(Fin c→H)→Msg)
    (hb : ∀ y b,D (V y) (bottomID b)=W' y b)
    (hk : ∀ x,(∀ a,T x a=0) ↔ ∃ y,V y=x)
    (x:Msg) (hx : ∀ a,T x a=0) (r:Axis) :
    (∑ i:Top,trow O i.val r * topAct M x i)=0:=by
  obtain ⟨y,rfl⟩:=(hk x).mp hx
  rw [e.equal]
  refine Eq.trans ?_ (held_zero τ z hv hc hw y r)
  apply sum_congr rfl
  intro i _
  rw [h.weights,← f.upper,hb]
theorem Equations.dummy (e:Equations M N O) (h:Prepared M τ σ c z B)
    (f:Factors M D T τ) (ht:FirstPivots T τ) (hv:Tiny.Valid he W' A c σ B)
    (hc:c≤6) (hw : ∀ x i,W' x i=Tiny.action A x i)
    (V:(Fin c→H)→Msg)
    (hb : ∀ y b,D (V y) (bottomID b)=W' y b)
    (hk : ∀ x,(∀ a,T x a=0) ↔ ∃ y,V y=x) (p:Top)
    (hd:68090≤(τ p).val):trow O p.val=0:=by
  by_cases hp:65536≤p.val
  · exact queue_dummy h e.frame _ hp hd
  have hl:=lt_of_not_ge hp
  obtain ⟨x,hx,hz⟩:=kernel_unit f ht p hd
  funext r
  have heq:=e.kernel_sum h f hv hc hw V hb hk x hz r
  rw [sum_eq_single p,hx p hl,ite_eq_left rfl,mul_one] at heq
  · exact heq
  · intro i _ hn
    by_cases hi:i.val < 65536
    · rw [hx i hi,ite_eq_right hn,mul_zero]
    by_cases hv':(τ i).val < 68090
    · rw [← f.lower x i hv',hz,mul_zero]
    rw [queue_dummy h e.frame i (le_of_not_gt hi) (le_of_not_gt hv'),Pi.zero_apply,zero_mul]
  · simp
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackDummy
section SourceV15RestorePackWire
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
def wire (τ:Perm) (σ:Tiny.Order) (c:Nat) (z:Probe.Triple F 20) (B:Tiny.Block)
    (O:Mem) (i:Nat):Cure.Vec :=
  if hi:i < 68096 then trow O (τ.symm ⟨i,hi⟩).val
  else if h:i-68096 < 16096 then solved τ σ c z B ⟨i-68096,h⟩ else 0
theorem wire_top (p:Top):wire τ σ c z B O (τ p).val=trow O p.val:=by
  rw [wire,dite_eq_left (τ p).isLt,Fin.eta,Equiv.symm_apply_apply]
theorem wire_tail (p:Tiny.Idx):wire τ σ c z B O (68096+p.val)=solved τ σ c z B p:=by
  have hp:68096+p.val-68096 < 16096:=by lia
  rw [wire,dite_eq_right (by lia),dite_eq_left hp,
    show (⟨68096+p.val-68096,hp⟩:Tiny.Idx)=p from Fin.ext (by dsimp;lia)]
theorem wire_dummy (hd : ∀ i:Top,68090≤(τ i).val→trow O i.val=0)
    (ha:68090≤ i) (hb:i < 68096):wire τ σ c z B O i=0:=by
  obtain ⟨p,hp⟩:=τ.surjective ⟨i,hb⟩
  have hi:(τ p).val=i:=congrArg Fin.val hp
  rw [← hi,wire_top,hd _ (by lia)]
theorem wire_selected (h:Prepared M τ σ c z B) (hf:Keep M O live)
    (hs:selected τ σ c i):wire τ σ c z B O i=initial τ σ c z i:=by
  rcases hs with ⟨⟨p,hp,rfl⟩,_⟩ | ⟨p,hp,rfl⟩
  · rw [wire_top,h.queue_eq hf _ hp];rfl
  rw [wire_tail,solved,Equiv.symm_apply_apply,ite_eq_right (not_lt.mpr hp)];rfl
theorem wire_nonbasis (h:Prepared M τ σ c z B) (hf:Keep M O live)
    (hl:Locations D hD (selected τ σ c)) (j:Fin 18650) :
    wire τ σ c z B O (ord D hD j)=Probes.weights z j:=by
  rw [wire_selected h hf ((hl _).mpr ⟨j,rfl⟩)]
  exact at_loc hl j
def code (D:Eliminate.Matrix H 65536 84186) (x:Msg) (i:Nat):H :=
  if hi:i < 68090 then D x (topID ⟨i,hi⟩)
  else if h:i-68096 < 16096 then D x (bottomID ⟨i-68096,h⟩) else 0
theorem code_bottom (x:Msg) (i:Tiny.Idx) :
    code D x (68096+i.val)=D x (bottomID i):=by
  have h:68096+i.val-68096 < 16096:=by lia
  rw [code,dite_eq_right (by lia),dite_eq_left h,
    show (⟨68096+i.val-68096,h⟩:Tiny.Idx)=i from Fin.ext (by dsimp;lia)]
theorem code_physical (x:Msg) (i:Slot):code D x (physical i)=D x i:=by
  rcases all_ids i with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [top_phys,code,dite_eq_left i.isLt]
  rw [bot_phys,code_bottom]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackWire
section SourceV15RestorePackWireProof
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
theorem Equations.zero (e:Equations M N O) (h:Prepared M τ σ c z B)
    (f:Factors M D T τ) (hd : ∀ i:Top,68090≤(τ i).val→trow O i.val=0)
    (x:Msg) :
    syn (fun i:Slot => wire τ σ c z B O (physical i)) (D x)=0:=by
  funext r
  let a:Nat→H:=fun i => code D x i * wire τ σ c z B O i r
  have h0 (i:Nat) (hi:68090≤ i) (hu:i < 68096):a i=0:=by
    unfold a
    rw [wire_dummy hd hi hu,Pi.zero_apply,mul_zero]
  have he:(∑ i∈range 84192,a i) =
      (∑ i∈range 68096,a i) + ∑ i∈range 16096,a (68096+i) :=
    sum_range_add a 68096 16096
  have ht:(∑ i∈range 68096,a i) = ∑ i:Top,trow O i.val r * topAct M x i:=by
    rw [← Fin.sum_univ_eq_sum_range a,← Equiv.sum_comp τ (fun i:Top => a i.val)]
    apply sum_congr rfl
    intro i _
    unfold a
    rw [wire_top,mul_comm]
    by_cases hi:(τ i).val < 68090
    · rw [code,dite_eq_left hi,f.top,f.lower]
    rw [hd i (le_of_not_gt hi),Pi.zero_apply,zero_mul,zero_mul]
  have hb:(∑ i∈range 16096,a (68096+i)) = ∑ i:Tiny.Idx,weights M i.val r * heldAct M x i:=by
    rw [← Fin.sum_univ_eq_sum_range (fun i => a (68096+i))]
    apply sum_congr rfl
    intro i _
    unfold a
    rw [code_bottom,wire_tail,h.weights,mul_comm,f.upper]
  refine Eq.trans ?_ ((sum_dummy a h0).symm.trans ?_)
  · unfold syn
    apply sum_congr rfl
    intro i _
    change D x i * _=code D x (physical i) * _
    rw [code_physical];rfl
  rw [he,ht,hb,e.equal,double];rfl
attribute [local instance] tower
local instance:Module H F:=tower.toModule
theorem Equations.exact (e:Equations M N O) (h:Prepared M τ σ c z B)
    (f:Factors M D T τ) (hd : ∀ i:Top,68090≤(τ i).val→trow O i.val=0)
    (hl:Locations D hD (selected τ σ c)) :
    (fun i:Slot => wire τ σ c z B O (physical i)) =
      Compress.checks split (Parity.columns (Eliminate.plan D hD (by decide:84186-65536≤2^20))) z :=
  Probes.checks_eq D hD z _ (e.zero h f hd) (wire_nonbasis h e.frame hl)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackWireProof
section SourceV15RestorePackEmit
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
theorem emit_far (ha:ds+12*i≤j) (hb:j < ds+12*i+12)
    (hne : ∀ k:Fin 65536,(τ (firstTop k)).val≠i)
    (hf:Keep M O live) (hg:Keep O N (scatterArea τ)):rd N j=rd M j:=by
  have hj:65536≤j:=by unfold ds at ha;lia
  refine (hg _ (by lia) ?_).trans (far hf hj (.inr (by unfold base;unfold ds at ha;lia)))
  rintro (h | h | ⟨p,hu,hv⟩)
  · unfold regsOnly at h;lia
  · unfold stage at h;lia
  exact hne p (by lia)
theorem emit (e:Equations M N s.M) (h:Prepared M τ σ c z B)
    (hg:Regs s.M) (hi:rd s.M 6004=toWord ids) (ha:IDs s.M τ) :
    let u:=step I scatterAll s
    Shift s.M u.M (scatterArea τ) ∧
      ∀ i:Pos,Row u.M (ds+12*i.val) (wire τ σ c z B s.M i.val):=by
  obtain ⟨hf,hs⟩:=scatterAll_spec (I:=I) (Y:=fun i => trow s.M i.val) hg hi ha
    (fun i => e.lower.low i.val (by lia))
  refine ⟨hf,?_⟩
  intro i
  by_cases htop:i.val < 68096
  · obtain ⟨p,hp⟩:=τ.surjective ⟨i.val,htop⟩
    have he:(τ p).val=i.val:=congrArg Fin.val hp
    rw [← he,wire_top]
    by_cases hl:p.val < 65536
    · exact hs ⟨p.val,hl⟩
    rw [h.queue_eq e.frame p (le_of_not_gt hl)]
    apply (h.top (τ p)).move
    intro j hj hk
    apply emit_far hj hk _ e.frame hf.frame
    intro k heq
    have he':k.val=p.val:=congrArg Fin.val (τ.injective (Fin.ext heq))
    lia
  let p:Tiny.Idx:=⟨i.val - 68096,by lia⟩
  have he:68096+p.val=i.val:=Nat.add_sub_of_le (le_of_not_gt htop)
  rw [← he,wire_tail]
  apply (h.tail p).move
  intro j hj hk
  unfold slot at hj hk
  exact emit_far hj hk (fun _ => by lia) e.frame hf.frame
attribute [local instance] tower
local instance:Module H F:=tower.toModule
theorem Equations.expanded (e:Equations M N O) (h:Prepared M τ σ c z B)
    (f:Factors M D T τ) (hd : ∀ i:Top,68090≤(τ i).val→trow O i.val=0)
    (hl:Locations D hD (selected τ σ c)) (R:Data) (hR:R.D=fixedChecks D hD z)
    (i:Pos):wire τ σ c z B O i.val=R.D' i:=by
  have he : ∀ a,wire τ σ c z B O (physical a)=R.D a :=
    fun a => congrFun ((e.exact h f hd hl).trans hR.symm) a
  by_cases hi:i.val < 68090
  · let a:Slot:=⟨i.val,by lia⟩
    have hx:ix a=i:=Fin.ext (by change physical a=i.val;unfold physical;dsimp only [a];rw [ite_eq_left hi])
    rw [← hx,R.actual];exact he a
  by_cases hj:i.val < 68096
  · rw [wire_dummy hd (le_of_not_gt hi) hj,R.dummy i (le_of_not_gt hi) hj]
  let a:Slot:=⟨i.val-6,by lia⟩
  have hx:ix a=i:=Fin.ext (by change physical a=i.val;unfold physical;dsimp only [a];split <;>omega)
  rw [← hx,R.actual];exact he a
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackEmit
section SourceV15RestorePackSchedule
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
def schedule:=prepare ++ transpose ++ [scatterAll] ++ syndrome
theorem schedule_eq (I:Array Word) (s:St) :
    semXIR I Dual.dual.ir s=run I schedule s:=by
  have he:flat Dual.dual=flat beginOp ++ Adjoint.held ++ flat gatherAll ++
      transpose ++ flat scatterAll ++ syndrome:=by rfl
  rw [flat_eq,he,schedule,prepare,link]
  simp only [append,step_single,step,← flat_eq]
theorem prepared_grid (hf:Keep M N prepareArea):grid M N:=by
  intro i j hi hj
  unfold Adjoint.cell packedRead lane
  rw [prepared_high hf]
  all_goals unfold matrixBase
  · lia
  · left;unfold Tiny.origin;lia
  · left;unfold flags;lia
  · left;unfold ds;lia
  · left;unfold Tiny.idbase;lia
  · left;unfold tail base;lia
def affected (i:Nat):Prop :=
  (5120≤ i∧i≤5124)∨(5300≤ i∧i < 5362)∨(6034≤ i∧i≤6073) ∨
  i=6018∨(6313≤ i∧i≤6316) ∨
  (Tiny.origin≤ i∧i < Tiny.finish)∨(Tiny.idbase≤ i∧i < Tiny.idend) ∨
  (flags≤ i∧i < flags + 84192)∨(base≤ i∧i < base+12*68096) ∨
  (ds≤ i∧i < ds+12*84192)∨(synd≤ i∧i < synd+12*75)
theorem prepared_affected (i:Nat) (hi:256≤ i) (h:prepareArea i):affected i:=by
  rcases h with (h | h) | h
  · unfold tinyArea Tiny.safe Tiny.pristine Tiny.stable Tiny.outer Tiny.heldFrame Tiny.clean at h
    unfold affected;omega
  · unfold allArea area regsOnly flagArea tab spreadAll region at h
    unfold affected;omega
  · unfold linkArea frame tail small at h
    unfold affected;omega
theorem live_affected (i:Nat) (h:live i):affected i:=by
  unfold live frame small at h
  unfold affected;omega
theorem scatter_affected (i:Nat) (h:scatterArea τ i):affected i:=by
  unfold affected
  rcases h with h | h | ⟨p,hf,hg⟩
  · unfold regsOnly at h;lia
  · unfold stage at h;lia
  lia
theorem affected_rhs (hf:Keep M N affected) (i:Nat)
    (hi:rhsBase≤ i∧i < rhsBase+48*68096∨Copies.backup≤ i∧i < Copies.backup+48*16096) :
    rd N i=rd M i:=by
  unfold rhsBase Copies.backup at hi
  apply hf _ (by omega)
  unfold affected Tiny.finish Tiny.origin Tiny.idend Tiny.idbase ds flags base synd
  omega
theorem affected_primal (hf:Keep M N affected) (j:Lanes):primal N j=primal M j:=by
  funext a
  unfold primal rhs packedRead lane
  split
  · rw [affected_rhs hf (hi:=.inl (by constructor <;>lia))]
  · rw [affected_rhs hf (hi:=.inr (by constructor <;>lia))]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackSchedule
section SourceV15RestorePackDual
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
theorem transpose_ids (hp:Prelude M τ c) (hf:Keep M N live) :
    rd N 6004=toWord ids∧IDs N τ:=by
  refine ⟨(hf 6004 (by decide) (by unfold live frame small base;lia)).trans hp.idsPtr,?_⟩
  exact hp.idsVal.move fun i hi hj => far hf (by unfold ids at hi;lia)
    (.inl (by unfold base;unfold ids at hj;lia))
theorem emit_regs (h:Regs M) (hf:Shift M N (scatterArea τ)):Regs N:=by
  apply h.via hf
  rintro i (hi|hi)
  · unfold regsOnly at hi;unfold constReg;omega
  exact (scatter_safe _ _ hi).1
theorem finished (h:Prelude s.M τ c) (hc:c≤6)
    (f:Factors s.M D T τ) (ht:FirstPivots T τ)
    (hv:Tiny.Valid he W' A c σ B)
    (hw : ∀ x i,W' x i=Tiny.action A x i)
    (V:(Fin c→H)→Msg)
    (hb : ∀ y b,D (V y) (bottomID b)=W' y b)
    (hk : ∀ x,(∀ a,T x a=0) ↔ ∃ y,V y=x)
    (hl:Locations D hD (selected τ σ c))
    (hy:Prepared s.M τ σ c z B)
    (R:Data) (hR:R.D=fixedChecks D hD z) :
    let u:=step I scatterAll (run I transpose s)
    Shift s.M u.M affected∧Regs u.M ∧ ∀ i:Pos,Row u.M (ds+12*i.val) (R.D' i):=by
  obtain ⟨h1,N,hu,hlow,_⟩:=transpose_spec (I:=I) h.regs hy.toJoined.span hy.span
  have e:Equations s.M N (run I transpose s).M:=⟨hu,hlow,h1.frame,f.diag⟩
  have hd:=e.dummy hy f ht hv hc hw V hb hk
  obtain ⟨hi,ha⟩:=transpose_ids h h1.frame
  have hg:=h.regs.via h1 (fun _ hi => (live_safe _ hi).1)
  obtain ⟨h2,hs⟩:=emit (I:=I) e hy hg hi ha
  refine ⟨h1.merge h2 (fun i hi => hi.elim (live_affected i) (scatter_affected i)),
    emit_regs hg h2,?_⟩
  intro i
  rw [← e.expanded hy f hd hl R hR]
  exact hs i
theorem dual_spec (h:Prelude s.M τ c) (hc:c≤6)
    (ha:Tiny.Stored s.M A) (hw : ∀ x i,W' x i=Tiny.action A x i)
    (hz : ∀ a:Fin c,∀ i,A i (82+a.val)=0)
    (hD:Function.Injective D) (ht:FirstPivots T τ)
    (V:(Fin c→H)→Msg) (hV:Function.Injective V)
    (f:Factors s.M D T τ)
    (bot : ∀ y b,D (V y) (bottomID b)=W' y b)
    (ker : ∀ x,(∀ a,T x a=0) ↔ ∃ y,V y=x)
    (hq : ∀ i,Probes.Results s.M z i)
    (R:Data) (hR:R.D=fixedChecks D hD z)
    (hr : ∀ j,syn R.D (primal s.M j)=R.syn j) :
    let u:=semXIR I Dual.dual.ir s
    Shift s.M u.M affected∧Regs u.M∧Table R u.M:=by
  obtain ⟨h1,hp,B,σ,hv,hl,hy⟩:=prepared_spec (I:=I) h hc (by lia) ha hw hz hD ht V hV f.top bot ker hq
  have f':=f.move (prepared_grid h1.frame)
  obtain ⟨h2,hg,hs⟩:=finished (I:=I) hp hc f' ht hv hw V bot ker hl hy R hR
  have hf:Keep s.M (step I scatterAll (run I transpose (run I prepare s))).M affected :=
    fun i hi hx => (h2.frame _ hi hx).trans (h1.frame _ hi fun h => hx (prepared_affected i hi h))
  obtain ⟨h3,htb⟩:=syndrome_table (I:=I) hg hs
    (fun j => by rw [affected_primal hf];exact hr j)
  rw [schedule_eq,schedule,append,append,append,step_single]
  refine ⟨⟨h3.ok,?_⟩,hg.via h3 (fun i hi => (frame_safe (by unfold synd;decide) i hi).1),htb⟩
  intro i hi hx
  refine (h3.frame _ hi ?_).trans (hf i hi hx)
  unfold frame small;unfold affected at hx;omega
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackDual
section SourceV15RestorePackCopy
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
theorem fetch (h:Good s.M) (hd:d=6118∨d=6120)
    (hh:rd s.M a=toWord b) (hu:b < 2^34) :
    let u:=run I [.load d a] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=rd s.M b:=by
  have hs:=h.room
  constructor
  · apply shifted h
    · have hv:Op.available d=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp [Op.check,hv]
    · intro i hi hn
      simp (disch:=omega) only [run,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=omega) only [run,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,rd_set_self,hh,toNat_toWord]
def nextCell:Op := .block [.op .add 6114 6114 3006,.op .add 6120 6120 3006,.op .sub 6121 6121 3006]
def cellRegs (i:Nat):=i=6114∨i=6120∨i=6121
theorem nextCell_spec (h:Good s.M) (ha:rd s.M 6114=toWord a)
    (hb:rd s.M 6120=toWord b) (hn:rd s.M 6121=toWord n) (hl:1≤n) :
    let u:=run I [nextCell] s
    Shift s.M u.M cellRegs∧rd u.M 6114=toWord (a+1)∧rd u.M 6120=toWord (b+1) ∧
      rd u.M 6121=toWord (n-1):=by
  have hs:=h.room
  refine ⟨?_,?_,?_,?_⟩
  · apply shifted h (by decide)
    · intro i hi hn;unfold cellRegs at hn
      simp (disch:=omega) only [run,nextCell,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg cellRegs;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,nextCell,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
     Prim.run,rd_set_self,rd_set_ne,ha,hb,hn,h.one,XOp.eval]
  · exact toWord_add _ 1
  · exact toWord_add _ 1
  exact Tiny.sub_toWord hl
def copyAt (b i:Nat):=cellRegs i∨i=6118∨i=b
theorem z3_spec (h:Regs s.M) (ha:rd s.M 6114=toWord a)
    (hb:rd s.M 6120=toWord b) (hn:rd s.M 6121=toWord n) (hl:1≤n)
    (hu:a < 2^34) (hb':65536≤b) (hu':b < 2^34) :
    let u:=step I z3 s
    Shift s.M u.M (copyAt b)∧rd u.M 6114=toWord (a+1)∧rd u.M 6120=toWord (b+1) ∧
      rd u.M 6121=toWord (n-1)∧rd u.M b=rd s.M a:=by
  obtain ⟨h1,hy⟩:=fetch (I:=I) (d:=6118) h.toGood (.inl rfl) ha hu
  have hg:=h.via h1 (by unfold constReg;intro;lia)
  obtain ⟨h2,hw⟩:=save (I:=I) hg (by decide) (by decide:256≤6118)
    ((h1.frame _ (by decide) (by decide)).trans hb) hb' hu'
  have h12:=h1.merge h2 (Y:=fun i => i=6118∨i=b) (fun _ h => h)
  obtain ⟨h3,hx,hz,hc⟩:=nextCell_spec (I:=I) h2.ok
    ((h12.frame _ (by decide) (by lia)).trans ha)
    ((h12.frame _ (by decide) (by lia)).trans hb)
    ((h12.frame _ (by decide) (by lia)).trans hn) hl
  have he:step I z3 s=run I ([.load 6118 6114] ++ [.store 6120 6118] ++ [nextCell]) s:=by
    simp only [step,run,List.foldl_cons,List.foldl_nil,List.cons_append,List.nil_append,z3,nextCell,Op.ir,semXIR_seq]
  rw [he,append,append]
  exact ⟨h12.merge h3 (by unfold copyAt;tauto),hx,hz,hc,
    (h3.frame _ (by lia) (by unfold cellRegs;lia)).trans (hw.trans hy)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackCopy
section SourceV15RestorePackCopyAll
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
def copyArea (b i:Nat):=cellRegs i∨i=6118∨b≤ i∧i < b+48
def sweep:=Op.repeatK 202 6121 48 z3
def copies (M N:Mem) (a b j:Nat) :=
  rd N 6114=toWord (a+j)∧rd N 6120=toWord (b+j)∧rd N 6121=toWord (48-j) ∧
    ∀ k,k < j→ rd N (b+k)=rd M (a+k)
theorem sweep_spec (h:Regs s.M) (ha:rd s.M 6114=toWord a)
    (hb:rd s.M 6120=toWord b) (hn:rd s.M 6121=toWord 48)
    (hl:65536≤a) (hu:a+48≤b) (hu':b+48≤2^34) :
    let u:=step I sweep s
    Shift s.M u.M (copyArea b) ∧ ∀ k,k < 48→ rd u.M (b+k)=rd s.M (a+k):=by
  have safe (i:Nat) (hi:copyArea b i) : ¬constReg i ∧ ¬protectedReg i:=by
    unfold copyArea cellRegs at hi;unfold constReg protectedReg;omega
  let R:=fun j N => copies s.M N a b j
  have h0:R 0 s.M:=⟨ha,hb,hn,by intro;lia⟩
  have hm (j) (M N:Mem) (hr:R j M) (hf:Tiny.Pres M N):R j N :=
    ⟨(hf _ (by decide)).trans hr.1,(hf _ (by decide)).trans hr.2.1,
      (hf _ (by decide)).trans hr.2.2.1,fun k hk => (hf _ (by lia)).trans (hr.2.2.2 k hk)⟩
  have go (j:Nat) (u:St) (hj:j < 48) (hg:Regs u.M) (hf:Keep s.M u.M (copyArea b))
      (hr:R j u.M):Shift u.M (step I z3 u).M (copyArea b)∧R (j+1) (step I z3 u).M:=by
    obtain ⟨he,hx,hy,hc,hv⟩:=z3_spec (I:=I) hg hr.1 hr.2.1 hr.2.2.1
      (by lia) (by lia) (by lia) (by lia)
    rw [Nat.add_assoc] at hx hy
    rw [Nat.sub_sub] at hc
    refine ⟨⟨he.ok,he.frame.simple (by unfold copyAt copyArea cellRegs;intro;lia)⟩,hx,hy,hc,?_⟩
    intro k hk
    by_cases heq:k=j
    · subst k;rw [hv,hf _ (by lia) (by unfold copyArea cellRegs;lia)]
    rw [he.frame _ (by lia) (by unfold copyAt cellRegs;lia)]
    exact hr.2.2.2 k (by lia)
  obtain ⟨hf,hc⟩:=collect (I:=I) (c:=202) (k:=48) h (by decide) (by decide) (by decide)
    (by decide) (by decide) hn safe z3 R h0 hm go
  exact ⟨hf,hc.2.2.2⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackCopyAll
section SourceV15RestorePackCount
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
open Finset
def number (τ:Perm) (i:Nat) :=
  if hi:i < 65536 then (τ (firstTop ⟨i,hi⟩)).val else 0
def seen (τ:Perm) (n:Nat) :=
  ((range n).filter (fun i => 68090≤number τ i)).card
theorem number_eq (τ:Perm) (i:Fin 65536) :
    number τ i.val=(τ (firstTop i)).val:=by rw [number,dite_eq_left i.isLt]
theorem number_lt (τ:Perm) (i:Nat):number τ i < 68096:=by
  unfold number;split <;> lia
theorem seen_zero (τ:Perm):seen τ 0=0:=by simp [seen]
theorem seen_step (τ:Perm) (i:Nat) :
    seen τ (i+1)=if 68090≤number τ i then seen τ i + 1 else seen τ i:=by
  unfold seen
  rw [range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  rfl
theorem seen_mono (τ:Perm):Monotone (seen τ):=by
  intro a b h
  exact card_le_card (filter_subset_filter _ (range_mono h))
theorem seen_max (τ:Perm) (n:Nat):seen τ n≤6:=by
  have hx:(Ico (68090:Nat) 68096).card=6:=by rw [Nat.card_Ico]
  rw [← hx]
  apply card_le_card_of_injOn (number τ)
  · intro i hi
    exact mem_Ico.mpr ⟨(mem_filter.mp hi).2,number_lt ..⟩
  intro i hi j hj he
  have hl (a) (h:68090≤number τ a):a < 65536:=by unfold number at h;split at h <;> omega
  have h1:=hl _ (mem_filter.mp hi).2
  have h2:=hl _ (mem_filter.mp hj).2
  rw [number,dite_eq_left h1,number,dite_eq_left h2] at he
  exact congrArg Fin.val (τ.injective (Fin.ext he))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackCount
section SourceV15RestorePackMark
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
def markAddr:Op := .block [.op .shr 6119 6115 3006,.op .add 6119 6119 5238,
  .op .add 6119 6119 6113,.op .and 6043 6115 3006,.op .shl 6043 6043 5205,.op .shl 6118 3006 6043]
def markLoad:Op := .seq (.load 6120 6119) (.block [.op .xor 6120 6120 6118])
def markRegs (i:Nat):=i=6119∨i=6118∨i=6043
theorem markAddr_spec (h:Good s.M) (hj:j < 6) (ha:rd s.M 6113=toWord a)
    (he:rd s.M 6115=toWord j) (hc:rd s.M 5238=toWord 38) :
    let u:=run I [markAddr] s
    Shift s.M u.M markRegs∧rd u.M 6119=toWord (a+38+j/2)∧rd u.M 6118=Tiny.high j 1:=by
  have hs:=h.room
  refine ⟨?_,?_,?_⟩
  · apply shifted h (by decide)
    · intro i hi hn;unfold markRegs at hn
      simp (disch:=omega) only [run,markAddr,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg markRegs;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,markAddr,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
     Prim.run,rd_set_self,rd_set_ne,h.one,h.five,he,ha,hc]
  · rw [Tiny.half_nat (by lia)]
    change (toWord (j/2)+toWord 38)+toWord a=_
    rw [toWord_add,toWord_add,show j/2+38+a=a+38+j/2 by lia]
  interval_cases j <;> decide
theorem markLoad_spec (h:Good s.M) (ha:rd s.M 6119=toWord a) (hu:a<2^34) :
    let u:=run I [markLoad] s
    Shift s.M u.M (fun i => i=6120)∧rd u.M 6120=rd s.M a ^^^ rd s.M 6118:=by
  have hs:=h.room
  constructor
  · apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=omega) only [run,markLoad,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,markLoad,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
     rd_set_self,rd_set_ne,ha,toNat_toWord (by lia:a<2^64)]
  rfl
theorem next_mark (h:Good s.M) (he:rd s.M 6115=toWord j) :
    let u:=run I [inc 6115] s
    Shift s.M u.M (fun i => i=6115)∧rd u.M 6115=toWord (j+1):=by
  have hs:=h.room
  constructor
  · apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=omega) only [run,inc,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=omega) only [run,inc,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
    runPrims_cons,runPrims_nil,Prim.run,rd_set_self,h.one,he]
  exact toWord_add _ 1
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackMark
section SourceV15RestorePackInsert
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
def marked (a i:Nat):=i=6043∨i=6115∨(6118≤ i∧i≤6120)∨(a≤ i∧i < a+48)
theorem z5_spec (h:Regs s.M) (hj:j < 6) (ha:rd s.M 6113=toWord a)
    (he:rd s.M 6115=toWord j) (hc:rd s.M 5238=toWord 38)
    (hl:65536≤a) (hu:a+48≤2^34) :
    let u:=step I z5 s
    Shift s.M u.M (marked a)∧rd u.M 6115=toWord (j+1) ∧
      ∀ k,k < 96→eval32 (lane u.M a k) =
        eval32 (lane s.M a k) + if k=76+j then 1 else 0:=by
  obtain ⟨h1,hx,hy⟩:=markAddr_spec (I:=I) h.toGood hj ha he hc
  obtain ⟨h2,hv⟩:=markLoad_spec (I:=I) h1.ok hx (by lia)
  have h12:=h1.merge h2 (Y:=fun i => markRegs i∨i=6120) (fun _ h => h)
  obtain ⟨h3,hw⟩:=save (I:=I) (h.via h12 (by unfold markRegs constReg;intro;lia))
    (by decide) (by decide:256≤6120) ((h2.frame _ (by decide) (by decide)).trans hx)
    (by lia) (by lia)
  have h13:=h12.merge h3 (Y:=fun i => (markRegs i∨i=6120)∨i=a+38+j/2) (fun _ h => h)
  obtain ⟨h4,hc'⟩:=next_mark (I:=I) h3.ok ((h13.frame _ (by decide) (by unfold markRegs;lia)).trans he)
  have h5:step I z5 s=run I ([markAddr] ++ [markLoad] ++ [.store 6119 6120] ++ [inc 6115]) s:=by
    simp only [step,run,List.foldl_cons,List.foldl_nil,List.cons_append,List.nil_append,
      z5,markAddr,markLoad,inc,plus,op,Op.ir,semXIR_seq]
  rw [h5,append,append,append]
  refine ⟨h13.merge h4 (by unfold markRegs marked;intro;lia),hc',?_⟩
  intro k hk
  rw [Tiny.lane_rd,h4.frame _ (by lia) (by lia)]
  by_cases hz:a+k/2=a+38+j/2
  · rw [hz,hw,hv,h1.frame _ (by lia) (by unfold markRegs;lia),hy,← hz,
      show ∀ x y,Tiny.read k (x ^^^ y)=Tiny.read k x ^^^ Tiny.read k y from fun _ _ => Work.half_xor ..,
      eval32_xor,Tiny.half_high' (by decide),← Tiny.lane_rd]
    split
    · rw [Tiny.one32,ite_eq_left (by lia)]
    · rw [eval32_zero,ite_eq_right (by lia)]
  · rw [h13.frame _ (by lia) (by unfold markRegs;lia),← Tiny.lane_rd,ite_eq_right (by lia),add_zero]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackInsert
section SourceV15RestorePackAddresses
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 190000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
def src (i:Nat):=rhsBase+48*i
def dst (i:Nat):=solutionBase+48*i
theorem src_bounds (hi:i < 68096):65536≤src i∧src i + 48≤dst j:=by
  unfold src dst rhsBase solutionBase;lia
theorem dst_bounds (hi:i < 65536):65536≤dst i∧dst i+48≤2^34:=by
  unfold dst solutionBase;lia
def start:Op := .block [.op .add 6027 6027 3006,.op .ltu 6018 6120 6003,
  .op .mul 6114 6120 6116,.op .add 6114 6114 6100,.const 6121 48,.op .xor 6120 6113 3015]
def startRegs (i:Nat):=i=6027∨i=6018∨i=6114∨i=6120∨i=6121
theorem compare_index (h:j < 68096) :
    XOp.ltu.eval (toWord j) (toWord 68090)=0↔68090≤j:=by
  simp only [XOp.eval,toWord_lt_toWord (show j < 2^64 by lia) (show 68090 < 2^64 by decide)]
  by_cases hi:j < 68090
  · rw [ite_eq_left hi,iff_false_intro (not_le.mpr hi)];decide
  rw [ite_eq_right hi,iff_true_intro (le_of_not_gt hi)];decide
theorem mult_index (j:Nat) :
    XOp.add.eval (XOp.mul.eval (toWord j) 48) (toWord rhsBase)=toWord (src j):=by
  have h1:XOp.mul.eval (toWord j) 48=toWord (j*48):=mul_toWord j 48
  rw [h1]
  exact (toWord_add _ _).trans (congrArg toWord (by unfold src;lia))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackAddresses
section SourceV15RestorePackStarts
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
def chooseA:Op := .block [.op .add 6027 6027 3006,.op .ltu 6018 6120 6003]
def chooseB:Op := .block [.op .mul 6114 6120 6116,.op .add 6114 6114 6100]
def chooseC:Op := .block [.const 6121 48,.op .xor 6120 6113 3015]
theorem chooseA_spec (h:Good s.M) (hj:j < 68096) (ha:rd s.M 6120=toWord j)
    (hc:rd s.M 6003=toWord 68090) (ht:rd s.M 6027=toWord (ids+i)) :
    let u:=run I [chooseA] s
    Shift s.M u.M (fun k => k=6027∨k=6018)∧rd u.M 6027=toWord (ids+(i+1)) ∧
    (rd u.M 6018=0↔68090≤j):=by
  have hs:=h.room
  refine ⟨?_,?_,?_⟩
  · apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=omega) only [run,chooseA,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,chooseA,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
     Prim.run,rd_set_self,rd_set_ne,h.one,ha,hc,ht]
  · exact (toWord_add (ids+i) 1).trans (congrArg toWord (Nat.add_assoc ids i 1))
  · exact compare_index hj
theorem chooseB_spec (h:Good s.M) (ha:rd s.M 6120=toWord j) :
    let u:=run I [chooseB] s
    Shift s.M u.M (fun k => k=6114)∧rd u.M 6114=toWord (src j):=by
  have hs:=h.room
  constructor
  · apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=omega) only [run,chooseB,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,chooseB,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
     Prim.run,rd_set_self,rd_set_ne,h.stride,h.rhs,ha]
  exact mult_index j
theorem chooseC_spec (h:Good s.M) (hd:rd s.M 6113=toWord (dst i)) :
    let u:=run I [chooseC] s
    Shift s.M u.M (fun k => k=6121∨k=6120)∧rd u.M 6121=toWord 48∧rd u.M 6120=toWord (dst i):=by
  have hs:=h.room
  refine ⟨?_,?_,?_⟩
  · apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=omega) only [run,chooseC,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,chooseC,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
     Prim.run,rd_set_self,rd_set_ne,h.zero,hd]
  · rfl
  · exact BitVec.xor_zero
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackStarts
section SourceV15RestorePackHeadRow
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 190000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
theorem choose (h:Good s.M) (hj:j < 68096) (ha:rd s.M 6120=toWord j)
    (hc:rd s.M 6003=toWord 68090) (ht:rd s.M 6027=toWord (ids+i))
    (hd:rd s.M 6113=toWord (dst i)) :
    let u:=run I [start] s
    Shift s.M u.M startRegs∧rd u.M 6027=toWord (ids+(i+1)) ∧
    (rd u.M 6018=0↔68090≤j)∧rd u.M 6114=toWord (src j) ∧
    rd u.M 6121=toWord 48∧rd u.M 6120=toWord (dst i):=by
  obtain ⟨h1,hp,hz⟩:=chooseA_spec (I:=I) h hj ha hc ht
  obtain ⟨h2,hh⟩:=chooseB_spec (I:=I) h1.ok ((h1.frame _ (by decide) (by lia)).trans ha)
  have h12:=h1.merge h2 (Y:=fun k => k=6027∨k=6018∨k=6114) (by intro;lia)
  obtain ⟨h3,hn,hy⟩:=chooseC_spec (I:=I) h2.ok ((h12.frame _ (by decide) (by lia)).trans hd)
  have he:run I [start] s=run I ([chooseA] ++ [chooseB] ++ [chooseC]) s:=by
    simp only [run,List.foldl_cons,List.foldl_nil,List.cons_append,List.nil_append,
      start,chooseA,chooseB,chooseC,Op.ir,semXIR,runPrims_cons,runPrims_nil]
  rw [he,append,append]
  have h23:=h2.merge h3 (Y:=fun k => k=6114∨k=6121∨k=6120) (by intro;lia)
  refine ⟨h12.merge h3 (by unfold startRegs;intro;lia),
    (h23.frame _ (by decide) (by lia)).trans hp,?_,
    (h3.frame _ (by decide) (by lia)).trans hh,hn,hy⟩
  rw [h23.frame _ (by decide) (by lia),hz]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackHeadRow
section SourceV15RestorePackBeginRow
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 190000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
def beginRow:Code:=[.load 6120 6027] ++ [start] ++ [sweep]
def rowArea (i k:Nat):=startRegs k∨copyArea (dst i) k
theorem begin_spec (h:Regs s.M) (hi:i < 65536) (hj:j < 68096)
    (ha:rd s.M (ids+i)=toWord j)
    (hc:rd s.M 6003=toWord 68090) (ht:rd s.M 6027=toWord (ids+i))
    (hd:rd s.M 6113=toWord (dst i)) :
    let u:=run I beginRow s
    Shift s.M u.M (rowArea i)∧rd u.M 6027=toWord (ids+(i+1)) ∧
    (rd u.M 6018=0↔68090≤j) ∧
    ∀ k,k < 48→ rd u.M (dst i+k)=rd s.M (src j+k):=by
  obtain ⟨h1,hy⟩:=fetch (I:=I) (d:=6120) h.toGood (.inr rfl) ht (by unfold ids;lia)
  obtain ⟨h2,hp,hb,hh,hn,hz⟩:=choose (I:=I) h1.ok hj (hy.trans ha)
    ((h1.frame _ (by decide) (by decide)).trans hc)
    ((h1.frame _ (by decide) (by decide)).trans ht)
    ((h1.frame _ (by decide) (by decide)).trans hd)
  have h12:=h1.merge h2 (Y:=startRegs) (by unfold startRegs;intro;lia)
  have hg:=h.via h12 (by unfold startRegs constReg;intro;lia)
  obtain ⟨hl,hu⟩:=src_bounds (j:=i) hj
  obtain ⟨hl',hu'⟩:=dst_bounds hi
  obtain ⟨h3,hw⟩:=sweep_spec (I:=I) hg hh hz hn hl hu hu'
  rw [beginRow,append,append,step_single]
  refine ⟨h12.merge h3 (fun _ h => h),(h3.frame _ (by decide) (by unfold copyArea cellRegs;lia)).trans hp,?_,?_⟩
  · rw [h3.frame _ (by decide) (by unfold copyArea cellRegs;lia),hb]
  intro k hk
  rw [hw k hk,h12.frame _ (by lia) (by unfold startRegs;lia)]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackBeginRow
section SourceV15RestorePackEndRow
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
def flip:=Op.branch 6018 z4 z5
def countNext (c j:Nat):=if 68090≤j then c+1 else c
theorem flip_spec (h:Regs s.M) (_hj:j < 68096) (hi:i < 65536)
    (he:rd s.M 6115=toWord c) (hc:rd s.M 5238=toWord 38)
    (hx:rd s.M 6018=0↔68090≤j)
    (ha:rd s.M 6113=toWord (dst i)) (hu:countNext c j≤6) :
    let u:=run I [flip] s
    Shift s.M u.M (marked (dst i))∧rd u.M 6115=toWord (countNext c j) ∧
      ∀ k,k < 96→RHS.Y u.M i k=RHS.Y s.M i k + if 68090≤j∧k=76+c then 1 else 0:=by
  unfold flip countNext
  by_cases hp:68090≤j
  · rw [branch_zero (hx.mpr hp),ite_eq_left hp]
    have hc':c < 6:=by unfold countNext at hu;rw [ite_eq_left hp] at hu;lia
    obtain ⟨hf,hk,hb⟩:=z5_spec (I:=I) h hc' ha he hc (dst_bounds hi).1 (dst_bounds hi).2
    refine ⟨hf,hk,fun k h => ?_⟩
    simp only [hp,true_and]
    exact hb k h
  rw [branch_set (mt hx.mp hp),ite_eq_right hp,show z4=Repair.z2 from rfl,skip h.toGood]
  exact ⟨⟨h.toGood,fun _ _ _ => rfl⟩,he,fun _ _ => by rw [ite_eq_right (fun h => hp h.1),add_zero]⟩
def advance:Op := .block [.op .add 6113 6113 6116,.op .sub 6123 6123 3006]
def ends (i:Nat):=i=6113∨i=6123
theorem advance_spec (h:Good s.M) (hi:i < 65536) (ha:rd s.M 6113=toWord (dst i))
    (hn:rd s.M 6123=toWord (65536-i)) :
    let u:=run I [advance] s
    Shift s.M u.M ends∧rd u.M 6113=toWord (dst (i+1)) ∧
      rd u.M 6123=toWord (65536-(i+1)):=by
  have hs:=h.room
  refine ⟨?_,?_,?_⟩
  · apply shifted h (by decide)
    · intro i hi hn;unfold ends at hn
      simp (disch:=omega) only [run,advance,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg ends;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,advance,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
     Prim.run,rd_set_self,rd_set_ne,ha,hn,h.one,h.stride,XOp.eval]
  · change toWord (dst i)+toWord 48=_
    rw [toWord_add,show dst i+48=dst (i+1) by unfold dst;lia]
  · rw [← Nat.sub_sub];exact Tiny.sub_toWord (by lia:1≤65536-i)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackEndRow
section SourceV15RestorePackRow
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
def update (i k:Nat):=rowArea i k∨marked (dst i) k∨ends k
theorem z6_exec (I:Array Word) (s:St) :
    step I z6 s=run I (beginRow ++ [flip] ++ [advance]) s:=by
  simp only [step,run,List.foldl_cons,List.foldl_nil,List.cons_append,List.nil_append,
     z6,beginRow,start,sweep,flip,advance,Op.ir,semXIR_seq]
theorem z6_spec (h:Regs s.M) (hi:i < 65536) (hj:j < 68096)
    (ha:rd s.M (ids+i)=toWord j)
    (hc:rd s.M 6003=toWord 68090) (ht:rd s.M 6027=toWord (ids+i))
    (hd:rd s.M 6113=toWord (dst i))
    (he:rd s.M 6115=toWord c) (hx:rd s.M 5238=toWord 38)
    (hn:rd s.M 6123=toWord (65536-i)) (hu:countNext c j≤6) :
    let u:=step I z6 s
    Shift s.M u.M (update i)∧rd u.M 6027=toWord (ids+(i+1)) ∧
    rd u.M 6113=toWord (dst (i+1))∧rd u.M 6115=toWord (countNext c j) ∧
    rd u.M 6123=toWord (65536-(i+1)) ∧
    ∀ k,k < 96→RHS.Y u.M i k =
      eval32 (lane s.M (src j) k) + if 68090≤j∧k=76+c then 1 else 0:=by
  obtain ⟨h1,hp,hb,hs⟩:=begin_spec (I:=I) h hi hj ha hc ht hd
  have hlow:=(dst_bounds hi).1
  have hg:=h.via h1 (by unfold rowArea startRegs copyArea cellRegs constReg;intro;omega)
  have hf (k) (hh:k=6113∨k=6115∨k=5238∨k=6123) :=
    h1.frame k (by lia) (by unfold rowArea startRegs copyArea cellRegs;omega)
  obtain ⟨h2,hk,hv⟩:=flip_spec (I:=I) hg hj hi
    ((hf _ (by decide)).trans he) ((hf _ (by decide)).trans hx) hb ((hf _ (by decide)).trans hd) hu
  have h12:=h1.merge h2 (Y:=fun k => rowArea i k∨marked (dst i) k) (fun _ h => h)
  obtain ⟨h3,h3a,h3n⟩:=advance_spec (I:=I) h2.ok hi
    ((h2.frame _ (by decide) (by unfold marked;lia)).trans ((hf _ (by decide)).trans hd))
    ((h2.frame _ (by decide) (by unfold marked;lia)).trans ((hf _ (by decide)).trans hn))
  rw [z6_exec,append,append]
  refine ⟨h12.merge h3 (by unfold update;tauto),
    (h3.frame _ (by decide) (by unfold ends;lia)).trans
      ((h2.frame _ (by decide) (by unfold marked;lia)).trans hp),h3a,
    (h3.frame _ (by decide) (by unfold ends;lia)).trans hk,h3n,?_⟩
  intro k hkk
  have hr:=hv k hkk
  unfold RHS.Y lane at hr ⊢
  unfold dst at hlow hs
  rw [h3.frame _ (by lia) (by unfold ends;lia),hr,hs _ (by lia)]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackRow
section SourceV15RestorePackInduct
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
variable {τ:Perm}
def window (k:Nat):=k=6018∨k=6027∨k=6043∨k=6113∨k=6114∨k=6115 ∨
  6118≤k∧k≤6121∨k=6123∨solutionBase≤k∧k < solutionBase+48*65536
theorem window_safe (k:Nat) (hk:window k) : ¬constReg k ∧ ¬protectedReg k:=by
  unfold window solutionBase at hk;unfold constReg protectedReg;omega
theorem update_window (hi:i < 65536) (k:Nat) (hk:update i k):window k:=by
  unfold update rowArea startRegs copyArea marked cellRegs ends dst at hk;unfold window;lia
theorem earlier (hf:Keep M N (update i)) (hj:j < i) (hk:k < 96):RHS.Y N j k=RHS.Y M j k:=by
  unfold RHS.Y lane
  rw [hf _ (by unfold solutionBase;lia)
    (by unfold update rowArea startRegs copyArea marked cellRegs ends dst solutionBase;lia)]
def seed (M:Mem) (τ:Perm) (i k:Nat) :=
  packedRead M (src (number τ i)) k + if 68090≤number τ i∧k=76+seen τ i then 1 else 0
structure State (M:Mem) (τ:Perm) (i:Nat) (N:Mem):Prop where
  index:rd N 6027=toWord (ids+i)
  ptr:rd N 6113=toWord (dst i)
  count:rd N 6115=toWord (seen τ i)
  rest:rd N 6123=toWord (65536-i)
  prev : ∀ j,j < i → ∀ k,k<96→RHS.Y N j k=embed (seed M τ j k)
theorem State.move (h:State M τ i N) (hf:Tiny.Pres N O):State M τ i O:=by
  refine ⟨(hf _ (by decide)).trans h.index,(hf _ (by decide)).trans h.ptr,
    (hf _ (by decide)).trans h.count,(hf _ (by decide)).trans h.rest,?_⟩
  intro j hj k hk
  rw [← h.prev _ hj _ hk]
  unfold RHS.Y lane
  rw [hf _ (by unfold solutionBase;lia)]
theorem state_step (hi:i < 65536) (h:Regs s.M) (ht:State M τ i s.M) (hf:Keep M s.M window)
    (hids:IDs M τ) (hc:rd M 6003=toWord 68090) (hx:rd M 5238=toWord 38) :
    Shift s.M (step I z6 s).M window∧State M τ (i+1) (step I z6 s).M:=by
  have hn:rd s.M (ids+i)=toWord (number τ i):=by
    rw [hf _ (by unfold ids;lia) (by unfold window ids solutionBase;lia),number,dite_eq_left hi]
    exact hids (firstTop ⟨i,hi⟩)
  have hg:countNext (seen τ i) (number τ i)=seen τ (i+1):=(seen_step ..).symm
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=z6_spec (I:=I) h hi (number_lt τ i) hn
    ((hf _ (by decide) (by unfold window solutionBase;lia)).trans hc) ht.index ht.ptr ht.count
    ((hf _ (by decide) (by unfold window solutionBase;lia)).trans hx)
    ht.rest (by rw [hg];exact seen_max ..)
  rw [hg] at h4
  refine ⟨⟨h1.ok,h1.frame.simple (update_window hi)⟩,h2,h3,h4,h5,?_⟩
  intro j hj k hk
  by_cases he:j=i
  · subst j
    have hr:lane s.M (src (number τ i)) k=lane M (src (number τ i)) k:=by
      have:=number_lt τ i
      unfold lane
      rw [hf _ (by unfold src rhsBase;lia) (by unfold window src rhsBase solutionBase;lia)]
    rw [h6 _ hk,hr,seed,map_add,apply_ite embed,map_zero,map_one]
    rw [(packed_eq ..).2]
  rw [earlier h1.frame (by lia:j < i) hk,ht.prev _ (by lia) _ hk]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackInduct
section SourceV15RestorePackCursor
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
variable {τ:Perm}
def runRows:=Op.repeatK 201 6123 65536 z6
theorem cursor_move (h:RHS.Cursor M false 0 0 0 0) (hf:Shift M N window) :
    RHS.Cursor N false 0 0 0 0:=by
  have hh (i) (hi:5000≤ i∧i < 6000∨i=6011∨6101≤ i∧i≤6107 ∨
      i=6117∨i=6311∨i=6080∨i=6048) :=
    hf.frame i (by omega) (by unfold window solutionBase;omega)
  refine ⟨⟨h.adj.via hf (fun _ hw => (window_safe _ hw).1),
    (hh _ (by decide)).trans h.grid,(hh _ (by decide)).trans h.three,
    (hh _ (by decide)).trans h.sixteen,(hh _ (by decide)).trans h.halfBlock,
    (hh _ (by decide)).trans h.stepR,(hh _ (by decide)).trans h.edge,
    (hh _ (by decide)).trans h.block,(hh _ (by decide)).trans h.sol,
    (hh _ (by decide)).trans h.slice,(hh _ (by decide)).trans h.hold⟩,
    (hh _ (by decide)).trans h.active,(hh _ (by decide)).trans h.mode,
    (hh _ (by decide)).trans h.dir,(hh _ (by decide)).trans h.dst,
    (hh _ (by decide)).trans h.src,(hh _ (by decide)).trans h.offset,
    (hh _ (by decide)).trans h.col,(hh _ (by decide)).trans h.start,
    (hh _ (by decide)).trans h.idx,(hh _ (by decide)).trans h.more⟩
theorem rows_spec (h:RHS.Cursor s.M false 0 0 0 0) (h0:State s.M τ 0 s.M)
    (hids:IDs s.M τ) (hc:rd s.M 6003=toWord 68090) (hx:rd s.M 5238=toWord 38) :
    let u:=step I runRows s
    Shift s.M u.M window∧RHS.Cursor u.M false 0 0 0 0∧State s.M τ 65536 u.M:=by
  obtain ⟨hf,ht⟩:=collect (I:=I) (c:=201) (k:=65536) h.adj (by decide) (by decide)
    (by decide) (by decide:65536≤65536) (by decide)
    h0.rest window_safe z6 (State s.M τ) h0 (fun _ _ _ hr hm => hr.move hm)
    (fun _ _ hi hu hf hr => state_step hi hu hr hf hids hc hx)
  exact ⟨hf,cursor_move h hf,ht⟩
structure Constants (M:Mem):Prop extends regs:Regs M where
  grid:rd M 5001=toWord 6400
  three:rd M 5203=toWord 3
  sixteen:rd M 5216=toWord 16
  halfBlock:rd M 5232=toWord 32
  stepR:rd M 5248=toWord 48
  edge:rd M 5263=toWord 63
  block:rd M 5264=toWord 64
  sol:rd M 6101=toWord solutionBase
  hold:rd M 6311=toWord Tiny.origin
  bound:rd M 6003=toWord 68090
  idPtr:rd M 6004=toWord ids
  extra:rd M 5238=toWord 38
def resets (i:Nat):=i=5160∨i=6080∨i=6048
def zeroed (M:Mem):=rd M 5160=0∧rd M 6080=0∧rd M 6048=0
def initA:Op := .block [.const 6011 1,.const 6102 1,.const 6103 0,.const 6104 0,
  .const 6106 0,.const 6107 0,.const 6105 0]
def initB:Op := .block [.const 6116 48,.const 6117 32,.const 6115 0,
  .op .xor 6113 6101 3015,.op .xor 6123 6002 3015,.op .xor 6027 6004 3015]
def boot (i:Nat):=i=6011∨6102≤ i∧i≤6107
def fill (i:Nat):=i=6117∨i=6115∨i=6113∨i=6123∨i=6027
theorem boot_spec (h:Constants s.M) (hz:zeroed s.M) :
    let u:=run I [initA] s
    Shift s.M u.M boot ∧ ∀ N:Mem,Shift u.M N fill→ rd N 6117=toWord 32 →
      RHS.Cursor N false 0 0 0 0:=by
  have hs:=h.room
  have h1:Shift s.M (run I [initA] s).M boot:=by
    apply shifted h.toGood (by decide)
    · intro i hi hn;unfold boot at hn
      simp (disch:=omega) only [run,initA,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg boot;intro;omega
  refine ⟨h1,fun N h2 hv => ?_⟩
  have h12:=h1.merge h2 (Y:=fun i => boot i∨fill i) (fun _ h => h)
  have hh (i) (hi:5000≤ i∧i < 6000∨i=6101∨i=6311∨i=6080∨i=6048) :=
    h12.frame i (by lia) (by unfold boot fill;omega)
  refine ⟨⟨h.regs.via h12 (by unfold boot fill constReg;intro;omega),
    (hh _ (by decide)).trans h.grid,(hh _ (by decide)).trans h.three,
    (hh _ (by decide)).trans h.sixteen,(hh _ (by decide)).trans h.halfBlock,
    (hh _ (by decide)).trans h.stepR,(hh _ (by decide)).trans h.edge,
    (hh _ (by decide)).trans h.block,(hh _ (by decide)).trans h.sol,
    hv,(hh _ (by decide)).trans h.hold⟩,?_,?_,?_,?_,?_,?_,?_,
    (hh _ (by decide)).trans hz.1,(hh _ (by decide)).trans hz.2.1,(hh _ (by decide)).trans hz.2.2⟩
  all_goals rw [h2.frame _ (by decide) (by unfold fill;lia)]
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,initA,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
     Prim.run,rd_set_self,rd_set_ne]
  all_goals rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackCursor
section SourceV15RestorePackInitA
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
variable {τ:Perm}
def fillA:Op := .block [.const 6117 32,.const 6115 0]
def fillB:Op := .block [.op .xor 6113 6101 3015,.op .xor 6123 6002 3015,.op .xor 6027 6004 3015]
theorem fillA_spec (h:Good s.M) :
    let u:=run I [fillA] s
    Shift s.M u.M (fun i => i=6117∨i=6115)∧rd u.M 6117=toWord 32∧rd u.M 6115=0:=by
  have hs:=h.room
  refine ⟨?_,?_,?_⟩
  · apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=omega) only [run,fillA,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,fillA,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackInitA
section SourceV15RestorePackInitB
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
variable {τ:Perm}
theorem fillB_spec (h:Good s.M) (V Z P:Word) (hd:rd s.M 6002=Z) (ho:rd s.M 6101=V)
    (hp:rd s.M 6004=P) :
    let u:=run I [fillB] s
    Shift s.M u.M (fun i => i=6113∨i=6123∨i=6027)∧rd u.M 6113=V ∧
      rd u.M 6123=Z∧rd u.M 6027=P:=by
  have hs:=h.room
  refine ⟨?_,?_,?_,?_⟩
  · apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=omega) only [run,fillB,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,fillB,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
     Prim.run,rd_set_self,rd_set_ne,ho,hp,h.zero,hd]
  all_goals exact BitVec.xor_zero
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackInitB
section SourceV15RestorePackFill
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
variable {τ:Perm}
theorem fill_spec (h:Regs s.M) (ho:rd s.M 6101=toWord solutionBase)
    (hp:rd s.M 6004=toWord ids) :
    let u:=run I [initB] s
    Shift s.M u.M fill∧rd u.M 6117=toWord 32∧State u.M τ 0 u.M:=by
  obtain ⟨h1,hv,h0⟩:=fillA_spec (I:=I) h.toGood
  obtain ⟨h2,ho',hd,hp'⟩:=fillB_spec (I:=I) h1.ok _ _ _
    ((h1.frame _ (by decide) (by lia)).trans h.dim)
    ((h1.frame _ (by decide) (by lia)).trans ho)
    ((h1.frame _ (by decide) (by lia)).trans hp)
  have he:run I [initB] s=run I [fillB] (run I [fillA] s):=by
    simp only [run,List.foldl_cons,List.foldl_nil,initB,fillA,fillB,Op.ir,semXIR,runPrims_cons,runPrims_nil]
    rw [← h.stride,show Prim.run s.M (.const 6116 (rd s.M 6116))=s.M by rw [Prim.run,set_rd_self]]
  rw [he]
  refine ⟨h1.merge h2 (by unfold fill;intro;lia),
    (h2.frame _ (by decide) (by lia)).trans hv,hp',ho',?_,hd,by intro;lia⟩
  rw [seen_zero,h2.frame _ (by decide) (by lia),h0];rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackFill
section SourceV15RestorePackInitial
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Reconstruct
variable {τ:Perm}
def startup (i:Nat):=boot i∨fill i
def writes (i:Nat):=startup i∨window i
theorem z7_eq (I:Array Word) (s:St) :
    semXIR I z7.ir s=step I runRows (run I [initB] (run I [initA] s)):=by
  simp only [step,run,List.foldl_cons,List.foldl_nil,initA,initB,runRows,z7,Op.ir,
    semXIR_seq,semXIR,runPrims_cons,runPrims_nil]
theorem z7_spec (h:Constants s.M) (hz:zeroed s.M) (hids:IDs s.M τ) :
    let u:=semXIR I z7.ir s
    Shift s.M u.M writes∧RHS.Cursor u.M false 0 0 0 0∧rd u.M 6115=toWord (seen τ 65536) ∧
      ∀ i,i < 65536 → ∀ k,k < 96→RHS.Y u.M i k=embed (seed s.M τ i k):=by
  obtain ⟨h1,hh⟩:=boot_spec (I:=I) h hz
  obtain ⟨h2,hv,h0⟩:=fill_spec (I:=I) (τ:=τ) (h.regs.via h1 (by unfold boot constReg;intro;lia))
    ((h1.frame _ (by decide) (by unfold boot;lia)).trans h.sol)
    ((h1.frame _ (by decide) (by unfold boot;lia)).trans h.idPtr)
  have h12:=h1.merge h2 (Y:=startup) (fun _ h => h)
  have he (i) (hi:65536≤ i):=h12.frame i (by lia) (by unfold startup boot fill;lia)
  obtain ⟨h3,hg,hf⟩:=rows_spec (I:=I) (hh _ h2 hv) h0
    (hids.move (fun i hi _ => he i (by unfold ids at hi;lia)))
    ((h12.frame _ (by decide) (by unfold startup boot fill;lia)).trans h.bound)
    ((h12.frame _ (by decide) (by unfold startup boot fill;lia)).trans h.extra)
  rw [z7_eq]
  refine ⟨h12.merge h3 (fun _ h => h),hg,hf.count,?_⟩
  intro i hi k hk
  rw [hf.prev _ hi _ hk]
  unfold seed packedRead lane
  rw [he _ (by unfold src rhsBase;lia)]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack.Initialize
end SourceV15RestorePackInitial
section SourceV15RestorePackBridge
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
def result (M:Mem):Tiny.Table H 65536 :=
  fun i k => packedRead M (Apply.Yptr i.val) k
def held (M:Mem):Tiny.Block :=
  fun i k => packedRead M (Tiny.ptr i.val) k
def atLane (M:Mem) (k:Nat):Msg:=fun i => result M i k
theorem result_spec (M:Mem):Apply.Solved M (result M):=fun _ _ _ => (packed_eq ..).2
theorem held_spec (M:Mem):Tiny.Stored M (held M):=fun _ _ _ => (packed_eq ..).2
theorem atLane_eq (M:Mem) (k:Nat) (j:Fin 65536) :
    RHS.Y M j.val k=embed (atLane M k j):=(packed_eq ..).2
theorem held_eq (M:Mem) (k:Nat) (i:Tiny.Idx) :
    RHS.Hld M i.val k=embed (held M i k):=by
  unfold RHS.Hld held Tiny.ptr;rw [Nat.mul_comm 48];exact (packed_eq ..).2
theorem matrix_eq (M:Mem) (i j:Nat) :
    RHS.A M i j=embed (Adjoint.cell M i j):=(packed_eq ..).2
theorem grid_ok (h:RHS.Solved M N):grid M N:=by
  intro i j hi hj
  unfold Adjoint.cell packedRead lane
  rw [h.frame _ (by unfold RHS.safe matrixBase;lia)
    (.inl (by unfold matrixBase solutionBase;lia)) (.inl (by unfold matrixBase Tiny.origin;lia))]
theorem nonzero (h:Factors M D T τ):RHS.Nonzero M:=by
  intro i hi
  rw [matrix_eq]
  intro he;exact h.diag _ hi (embed.injective (he.trans (map_zero embed).symm))
theorem upper_eq (h:RHS.Solved M N) (k:Nat) (i:Fin 65536) :
    RHS.U N i.val k=embed (upperAct M (atLane N k) i):=by
  unfold RHS.U upperAct
  rw [← Fin.sum_univ_eq_sum_range (fun j => if i.val≤j then RHS.A N i.val j * RHS.Y N j k else 0),
    map_sum]
  apply sum_congr rfl
  intro j _
  rw [matrix_eq,grid_ok h _ _ (by lia) j.isLt,atLane_eq,Adjoint.upper,map_mul,apply_ite embed,map_zero]
  split
  · rfl
  rw [zero_mul]
theorem lower_sum (M:Mem) (x:Msg) (i:Fin 65536) :
    lowerAct M x (firstTop i)=x i + ∑ j∈range i.val,Adjoint.cell M i.val j * x ⟨j%65536,Nat.mod_lt _ (by decide)⟩:=by
  let f:=fun j => Adjoint.lower M i.val j * x ⟨j%65536,Nat.mod_lt _ (by decide)⟩
  have he:lowerAct M x (firstTop i) = ∑ j∈range 65536,f j:=by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [show (⟨j.val%65536,Nat.mod_lt _ (by decide)⟩:Fin 65536)=j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
    rfl
  rw [he,← sum_subset (range_mono (show i.val+1≤65536 from i.isLt)) (f:=f),sum_range_succ,add_comm]
  · have hd:f i.val=x i:=by
      unfold f
      rw [Adjoint.lower,ite_eq_left rfl,one_mul]
      exact congrArg x (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    rw [hd]
    apply congrArg _
    apply sum_congr rfl
    intro j hj
    replace hj:=mem_range.mp hj
    unfold f
    rw [Adjoint.lower,ite_eq_right (by omega),ite_eq_left hj]
  intro j _ hj
  rw [mem_range] at hj
  unfold f
  rw [Adjoint.lower,ite_eq_right (by omega),ite_eq_right (by omega),zero_mul]
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackBridge
section SourceV15RestorePackReduce
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
theorem outcomes (h:RHS.Solved M N) (hk:k < 96) (i:Fin 65536) :
    RHS.Y M i.val k=embed (topAct M (atLane N k) (firstTop i)):=by
  rw [h.lower _ hk _ i.isLt,topAct,lower_sum,map_add,upper_eq h k i,map_sum]
  refine congrArg₂ (fun x y:K => x+y) rfl ?_
  apply sum_congr rfl
  intro j hj
  replace hj:=mem_range.mp hj
  let p:Fin 65536:=⟨j,by lia⟩
  have hp:(⟨j%65536,Nat.mod_lt _ (by decide)⟩:Fin 65536)=p :=
    Fin.ext (Nat.mod_eq_of_lt p.isLt)
  rw [hp,map_mul,matrix_eq,← upper_eq h k p]
theorem residual (h:RHS.Solved M N) (hk:k < 96) (i:Tiny.Idx) :
    held N i k=held M i k + heldAct M (atLane N k) i:=by
  apply embed.injective
  rw [← held_eq,h.residual _ hk _ i.isLt,held_eq,map_add,heldAct,map_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => RHS.A M (68096+i.val) j * RHS.Y N j k)]
  apply congrArg (_+·)
  apply sum_congr rfl
  intro j _
  rw [matrix_eq,atLane_eq,map_mul]
def basis (M:Mem) (c:Nat) (a:Fin c→H) (i:Fin 65536) :=
  Tiny.action (result M) a i
theorem held_basis (M O:Mem) (a:Fin c→H) (i:Tiny.Idx) :
    heldAct M (basis O c a) i = ∑ j:Fin c,heldAct M (atLane O (76+j.val)) i * a j:=by
  unfold heldAct basis Tiny.action atLane
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact (mul_assoc ..).symm
theorem held_action (h:RHS.Solved M N) (hc:c≤6)
    (hz : ∀ i k,76≤k→k < 96→held M i k=0) (a:Fin c→H) (i:Tiny.Idx) :
    heldAct M (basis N c a) i=Tiny.action (held N) a i:=by
  rw [held_basis,Tiny.action]
  apply sum_congr rfl
  intro j _
  rw [residual h (by lia),hz _ _ (by lia) (by lia),zero_add]
theorem top_basis (M O:Mem) (a:Fin c→H) (i:Fin 65536) :
    topAct M (basis O c a) (firstTop i) =
      ∑ j:Fin c,topAct M (atLane O (76+j.val)) (firstTop i) * a j:=by
  have hu (p:Fin 65536) :
      upperAct M (basis O c a) p = ∑ j:Fin c,upperAct M (atLane O (76+j.val)) p * a j:=by
    unfold upperAct basis Tiny.action atLane
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    exact (mul_assoc ..).symm
  unfold topAct lowerAct
  simp only [hu,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact (mul_assoc ..).symm
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackReduce
section SourceV15RestorePackPhase
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
def reset:Op := .block [.const 5160 0,.const 6080 0,.const 6048 0]
def enter:=Apply.padding ++ [reset] ++ [.branch 6007 Reconstruct.z2 Reconstruct.z7] ++ [const 5157 24000000]
def phase:=enter ++ [RHS.solve] ++ flat Tiny.tiny ++ Apply.applySolution
theorem phase_eq (I:Array Word) (s:St):semXIR I Reconstruct.reconstruct.ir s=run I phase s:=by
  rw [flat_eq]
  have he:flat Reconstruct.reconstruct=(Apply.padding ++ flat reset ++
      [.branch 6007 Reconstruct.z2 Reconstruct.z7] ++ [const 5157 24000000]) ++ [RHS.solve] ++
      flat Tiny.tiny ++ Apply.applySolution:=by rfl
  rw [he,phase,enter]
  simp only [append,step_single,step,← flat_eq]
theorem reset_spec (h:Good s.M):let u:=run I [reset] s
    Shift s.M u.M resets∧zeroed u.M:=by
  have hs:=h.room
  refine ⟨?_,?_,?_,?_⟩
  · apply shifted h (by decide)
    · intro i hi hn;unfold resets at hn
      simp (disch:=omega) only [run,reset,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg resets;intro;omega
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [run,reset,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
     Prim.run,rd_set_self,rd_set_ne]
theorem fuel_spec (h:Good s.M):let u:=run I [const 5157 24000000] s
    Shift s.M u.M (fun i => i=5157)∧rd u.M 5157=toWord 24000000:=by
  have hs:=h.room
  constructor
  · apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=omega) only [run,const,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=omega) only [run,const,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
    runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
theorem after_fuel (h:RHS.Cursor M false 0 0 0 0) (hf:Shift M N (fun i => i=5157)) :
    RHS.Cursor N false 0 0 0 0:=by
  have hh (i) (hi:i=5001∨(5200≤ i∧i≤6311)∨i=5160) :=
    hf.frame i (by lia) (by lia)
  refine ⟨⟨h.adj.via hf (by unfold constReg;intro;lia),
    (hh _ (by decide)).trans h.grid,(hh _ (by decide)).trans h.three,
    (hh _ (by decide)).trans h.sixteen,(hh _ (by decide)).trans h.halfBlock,
    (hh _ (by decide)).trans h.stepR,(hh _ (by decide)).trans h.edge,
    (hh _ (by decide)).trans h.block,(hh _ (by decide)).trans h.sol,
    (hh _ (by decide)).trans h.slice,(hh _ (by decide)).trans h.hold⟩,
    (hh _ (by decide)).trans h.active,(hh _ (by decide)).trans h.mode,
    (hh _ (by decide)).trans h.dir,(hh _ (by decide)).trans h.dst,
    (hh _ (by decide)).trans h.src,(hh _ (by decide)).trans h.offset,
    (hh _ (by decide)).trans h.col,(hh _ (by decide)).trans h.start,
    (hh _ (by decide)).trans h.idx,(hh _ (by decide)).trans h.more⟩
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackPhase
section SourceV15RestorePackDeficits
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
theorem deficit_lt (hi:i < j) (hd:68090≤number τ i):seen τ i < seen τ j :=
  lt_of_lt_of_le (show seen τ i < seen τ (i+1) by rw [seen_step,ite_eq_left hd];lia)
    (seen_mono τ hi)
theorem deficit_at (hj:j < seen τ n) : ∃ i,i < n∧68090≤number τ i∧seen τ i=j:=by
  induction n with
  | zero => rw [seen_zero] at hj;lia
  | succ n ih =>
    by_cases h:j < seen τ n
    · obtain ⟨i,hi,hd,he⟩:=ih h
      exact ⟨i,by lia,hd,he⟩
    rw [seen_step] at hj
    split at hj
    · exact ⟨n,by lia,by assumption,by lia⟩
    lia
theorem spareIndex (he:c=seen τ 65536) (a:Fin c) :
    ∃ i:Fin 65536,68090≤number τ i.val∧seen τ i.val=a.val:=by
  obtain ⟨j,hj,hx,ht⟩:=deficit_at (τ:=τ) (n:=65536) (j:=a.val) (by lia)
  exact ⟨⟨j,hj⟩,hx,ht⟩
def pivot (he:c=seen τ 65536) (a:Fin c):=(spareIndex he a).choose
theorem pivot_spec (he:c=seen τ 65536) (a:Fin c) :
    68090≤number τ (pivot he a).val∧seen τ (pivot he a).val=a.val :=
  (spareIndex he a).choose_spec
theorem pivot_at (he:c=seen τ 65536) (p:Fin 65536) (hd:68090≤number τ p.val)
    (a:Fin c) (ha:seen τ p.val=a.val):pivot he a=p:=by
  obtain ⟨hp,hq⟩:=pivot_spec he a
  apply Fin.ext
  rcases lt_trichotomy (pivot he a).val p.val with h|h|h
  · have:=deficit_lt h hp;lia
  · exact h
  have:=deficit_lt h hd;lia
abbrev Filled (M N:Mem) (τ:Perm) :=
  ∀ i,i < 65536 → ∀ k,k < 96→RHS.Y N i k=embed (seed M τ i k)
def SpareZero (M:Mem) :=
  ∀ i,i < 68096 → ∀ k,76≤k→k < 96→packedRead M (src i) k=0
structure Solved (M N O:Mem) (τ:Perm):Prop where
  solve:RHS.Solved N O
  fill:Filled M N τ
  zero:SpareZero M
  low : ∀ i k,75≤k→k < 96→held N i k=0
theorem Solved.top (h:Solved M N O τ) (i:Fin 65536) (hk:k < 96) :
    topAct N (atLane O k) (firstTop i)=seed M τ i.val k :=
  embed.injective ((outcomes h.solve hk i).symm.trans (h.fill _ i.isLt _ hk))
theorem Solved.extra (h:Solved M N O τ) (i:Fin 65536) (hk:k < 20) :
    topAct N (atLane O (76+k)) (firstTop i) =
      if 68090≤number τ i.val∧k=seen τ i.val then 1 else 0:=by
  rw [h.top i (by lia),seed,h.zero _ (number_lt ..) _ (by lia) (by lia),zero_add]
  simp only [Nat.add_right_inj]
theorem Solved.spare (h:Solved M N O τ) (he:c=seen τ 65536)
    (a:Fin c→H) (j:Fin c) :
    topAct N (basis O c a) (firstTop (pivot he j))=a j:=by
  have hc:=seen_max τ 65536
  obtain ⟨hd,hx⟩:=pivot_spec he j
  rw [top_basis]
  apply sum_eq_single_of_mem j (mem_univ _)
    (fun i _ hn => by rw [h.extra _ (by lia),hx,ite_eq_right (fun h => hn (Fin.ext h.2)),zero_mul]) |>.trans
  rw [h.extra _ (by lia),hx,ite_eq_left ⟨hd,rfl⟩,one_mul]
theorem Solved.linear (h:Solved M N O τ) (he:c=seen τ 65536) :
    Function.Injective (basis O c):=by
  intro a b hab;funext i
  rw [← h.spare he a i,hab,h.spare]
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackDeficits
section SourceV15RestorePackEnter
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
structure Setup (M:Mem) (τ:Perm):Prop extends Constants M where
  ready:rd M 6007=0
  last:rd M 5237=toWord 37
  ext:rd M 5241=toWord 41
  tags:IDs M τ
def once (k:Nat):=Apply.padAll k∨resets k
def extra (k:Nat):=writes k∨k=5157
theorem one_moved (hf:Shift M N once) (i:Nat)
    (hi:5000≤ i∧i≤6311∧i≠5160∧i≠6048∧i≠6080) :
    rd N i=rd M i :=
  hf.frame i (by lia) (by unfold once Apply.padAll Apply.pads Apply.scratch Apply.region resets Tiny.origin;lia)
theorem Setup.once (h:Setup M τ) (hf:Shift M N once):Setup N τ:=by
  have hh:=one_moved hf
  refine ⟨⟨h.regs.via hf ?_,(hh _ (by decide)).trans h.grid,(hh _ (by decide)).trans h.three,
    (hh _ (by decide)).trans h.sixteen,(hh _ (by decide)).trans h.halfBlock,
    (hh _ (by decide)).trans h.stepR,(hh _ (by decide)).trans h.edge,
    (hh _ (by decide)).trans h.block,(hh _ (by decide)).trans h.sol,
    (hh _ (by decide)).trans h.hold,(hh _ (by decide)).trans h.bound,
    (hh _ (by decide)).trans h.idPtr,(hh _ (by decide)).trans h.extra⟩,
    (hh _ (by decide)).trans h.ready,(hh _ (by decide)).trans h.last,(hh _ (by decide)).trans h.ext,
    h.tags.move ?_⟩
  · rintro i (hi|hi)
    · exact (Apply.pad_safe _ hi).1
    unfold resets at hi;unfold constReg;lia
  intro i hi hj
  unfold ids at hi hj
  exact hf.frame _ (by lia)
    (by unfold Resolve.once Apply.padAll Apply.pads Apply.scratch Apply.region resets Tiny.origin;lia)
structure Started (M:Mem) (τ:Perm) (N:Mem):Prop where
  cursor:RHS.Cursor N false 0 0 0 0
  count:rd N 6115=toWord (seen τ 65536)
  fuel:rd N 5157=toWord 24000000
  last:rd N 5237=toWord 37
  val38:rd N 5238=toWord 38
  ext:rd N 5241=toWord 41
  fill:Filled M N τ
  grid_eq:grid M N
  data : ∀ i:Tiny.Idx,∀ k:Lanes,held N i k.val=held M i k.val
  low : ∀ i k,75≤k→k < 96→held N i k=0
theorem correct_grid (h:Keep M N once) (g:Keep N O extra):grid M O:=by
  intro i j hi hj
  unfold Adjoint.cell packedRead lane
  rw [g _ (by unfold matrixBase;lia)
    (by unfold extra Initialize.writes Initialize.startup Initialize.window Initialize.boot Initialize.fill matrixBase solutionBase;lia),
    h _ (by unfold matrixBase;lia)
    (by unfold once Apply.padAll Apply.pads Apply.scratch Apply.region resets Tiny.origin matrixBase;lia)]
theorem top_seed (h:Keep M N once) (τ:Perm) (i k:Nat) (hk:k < 96) :
    seed N τ i k=seed M τ i k:=by
  have:=number_lt τ i
  unfold seed packedRead lane
  rw [h _ (by unfold Initialize.src rhsBase;lia)
    (by unfold once Apply.padAll Apply.pads Apply.scratch Apply.region resets Tiny.origin Initialize.src rhsBase;lia)]
theorem post_pad (h:Keep M N resets) (g:Keep N O extra) (i:Tiny.Idx) (k:Nat) (hk:k < 96) :
    lane O (Tiny.ptr i.val) k=lane M (Tiny.ptr i.val) k:=by
  unfold lane
  rw [g _ (by unfold Tiny.ptr Tiny.origin;lia)
    (by unfold extra Initialize.writes Initialize.startup Initialize.window Initialize.boot Initialize.fill Tiny.ptr Tiny.origin solutionBase;lia),
    h _ (by unfold Tiny.ptr Tiny.origin;lia)
    (by unfold resets Tiny.ptr Tiny.origin;lia)]
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackEnter
section SourceV15RestorePackFree
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
theorem Solved.fixed (h:Solved M N O τ) (he:c=seen τ 65536)
    (a:Fin c→H) (i:Fin 65536) (hi:number τ i.val < 68090) :
    topAct N (basis O c a) (firstTop i)=0:=by
  have hc:=seen_max τ 65536
  rw [top_basis]
  apply sum_eq_zero
  intro j _
  rw [h.extra _ (by lia),ite_eq_right (fun h => not_le.mpr hi h.1),zero_mul]
theorem Solved.kernel (h:Solved M N O τ) (he:c=seen τ 65536)
    (f:Factors N D T τ) (ht:FirstPivots T τ)
    (x:Msg):(∀ i,T x i=0) ↔ ∃ a,basis O c a=x:=by
  constructor
  · intro hx
    let a:=fun j => topAct N x (firstTop (pivot he j))
    refine ⟨a,upper_unique N f.diag _ _ (lower_unique N _ _ ?_)⟩
    intro i
    change topAct N (basis O c a) (firstTop i)=topAct N x (firstTop i)
    by_cases hi:number τ i.val < 68090
    · rw [h.fixed he _ i hi,← f.lower _ _ (by rw [← number_eq];exact hi),hx]
    have hj:=deficit_lt i.isLt (le_of_not_gt hi)
    let j:Fin c:=⟨seen τ i.val,by lia⟩
    have ht':=pivot_at he i (le_of_not_gt hi) j rfl
    rw [← ht',h.spare]
  rintro ⟨a,rfl⟩
  apply (Eliminate.basisSet_kernel T _).mpr
  intro b hb
  obtain ⟨i,hi⟩:=τ.surjective ⟨b.val,by lia⟩
  have hx:(τ i).val=b.val:=congrArg Fin.val hi
  have hu:(τ i).val < 68090:=by lia
  have hl:(⟨(τ i).val,hu⟩:Fin 68090)=b:=Fin.ext hx
  have hv:=old_slot τ (Eliminate.basisSet T) ht i hu b hl hb
  rw [← hl,f.lower]
  exact h.fixed he a ⟨i.val,hv⟩ (by rw [number_eq];exact hu)
def tinyMatrix (O:Mem) (c:Nat):Eliminate.Matrix H c 16096 where
  toFun:=Tiny.action (held O)
  map_add':=by
    intro x y
    funext i
    simp only [Pi.add_apply,Tiny.action,mul_add,sum_add_distrib]
  map_smul':=by
    intro a x
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Tiny.action,mul_sum]
    apply sum_congr rfl
    intro j _
    exact mul_left_comm ..
theorem Solved.free (h:Solved M N O τ) (he:c=seen τ 65536)
    (f:Factors N D T τ) (a:Fin c→H) (i:Tiny.Idx) :
    D (basis O c a) (bottomID i)=tinyMatrix O c a i:=by
  have hc:=seen_max τ 65536
  rw [f.upper,held_action h.solve (by lia:c≤6) (fun i k hk => h.low i k (by lia))]
  rfl
theorem Solved.full (h:Solved M N O τ) (he:c=seen τ 65536)
    (hD:Function.Injective D) (f:Factors N D T τ) (ht:FirstPivots T τ) :
    Function.Injective (tinyMatrix O c) :=
  injective_held hD (basis O c) (h.linear he) f.top (h.free he f) (h.kernel he f ht)
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackFree
section SourceV15RestorePackMessage
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
abbrev Msgs:=Fin 75→Msg
structure Corrected (M:Mem) (D:Eliminate.Matrix H 65536 84186) (m:Msgs):Prop where
  first : ∀ i:Fin 68090,∀ k:Lanes,packedRead M (src i.val) k.val=D (m k) (topID i)
  last : ∀ i:Tiny.Idx,∀ k:Lanes,held M i k.val=D (m k) (bottomID i)
  spare:SpareZero M
theorem Solved.zeros (h:Solved M N O τ) (f:Factors N D T τ)
    (k:Nat) (hl:82≤k) (hu:k < 96):atLane O k=0:=by
  apply upper_unique N f.diag
  apply lower_unique
  intro i
  change topAct N _ (firstTop i)=topAct N _ (firstTop i)
  have hh:=seen_max τ 65536
  have hv : ¬ (68090≤number τ i.val∧k=76+seen τ i.val):=by
    rintro ⟨hd,he⟩;have:=deficit_lt i.isLt hd;lia
  rw [h.top i hu,seed,h.zero _ (number_lt ..) _ (by lia) hu,ite_eq_right hv]
  simp only [topAct,lowerAct,upperAct,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
theorem Solved.unused (h:Solved M N O τ) (f:Factors N D T τ) (hc:c≤6)
    (a:Fin c) (i:Tiny.Idx):held O i (82+a.val)=0:=by
  rw [residual h.solve (by lia),h.low _ _ (by lia) (by lia),
    h.zeros f _ (by lia) (by lia)]
  simp only [heldAct,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
theorem Solved.offset (h:Solved M N O τ) (hM:Msgs)
    (f:Factors N D T τ) (ht:FirstPivots T τ) (hr:Corrected M D hM) (k:Lanes) :
    ∀ i,T (hM k + atLane O k.val) i=0:=by
  apply (Eliminate.basisSet_kernel T _).mpr
  intro b hb
  obtain ⟨i,hi⟩:=τ.surjective ⟨b.val,by lia⟩
  have hx:(τ i).val=b.val:=congrArg Fin.val hi
  have hu:(τ i).val < 68090:=by lia
  have hl:(⟨(τ i).val,hu⟩:Fin 68090)=b:=Fin.ext hx
  have hv:=old_slot τ (Eliminate.basisSet T) ht i hu b hl hb
  have hz:number τ i.val=(τ i).val:=number_eq τ ⟨i.val,hv⟩
  have ham:topAct N (atLane O k.val) i=seed M τ i.val k.val:=h.top ⟨i.val,hv⟩ (by lia)
  have hv':T (atLane O k.val) b=seed M τ i.val k.val :=
    (congrArg (T (atLane O k.val)) hl.symm).trans ((f.lower _ i hu).trans ham)
  have hseed:seed M τ i.val k.val=packedRead M (src b.val) k.val:=by
    unfold seed
    rw [hz,hx,ite_eq_right (by lia),add_zero]
  have ha:packedRead M (src b.val) k.val=T (hM k) b:=(hr.first b k).trans (f.top (hM k) b)
  rw [map_add,Pi.add_apply,hv',hseed,ha,double]
theorem Solved.correct (h:Solved M N O τ) (hM:Msgs)
    (f:Factors N D T τ) (ht:FirstPivots T τ) (hr:Corrected M D hM)
    (hl : ∀ i:Tiny.Idx,∀ k:Lanes,held N i k.val=held M i k.val)
    (hs:c=seen τ 65536)
    (hv:Tiny.Valid he (tinyMatrix O c) (held O) c σ B) :
    Apply.final he (result O) B=hM:=by
  have hc:c≤6:=hs.symm ▸ seen_max τ 65536
  funext k
  obtain ⟨a,ha⟩:=(h.kernel hs f ht _).mp (h.offset hM f ht hr k)
  have htiny:(fun i => held O i k.val)=tinyMatrix O c a:=by
    funext i
    rw [← h.free hs f,ha,map_add,Pi.add_apply,residual h.solve (by lia),hl,hr.last,f.upper _ i]
    rw [f.upper]
  have hlane (j:Fin c):B (Fin.castLE he j) k.val=a j:=by
    rw [hv.solved_rows j k.val (by lia),htiny]
    exact hv.left_inv hc (fun _ _ => rfl) a j
  funext i
  unfold Apply.final
  simp only [hlane]
  change atLane O k.val i + basis O c a i=hM k i
  rw [ha,Pi.add_apply,add_left_comm,double,add_zero]
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackMessage
section SourceV15RestorePackEntering
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
theorem enter_spec (h:Setup s.M τ):Started s.M τ (run I enter s).M:=by
  obtain ⟨h1,hp⟩:=Apply.padding_spec (I:=I) h.regs h.last h.hold
  obtain ⟨h2,hz⟩:=reset_spec (I:=I) h1.ok
  have h12:=h1.merge h2 (Y:=once) (fun _ h => h)
  have hh:=h.once h12
  obtain ⟨h3,hc,hn,hg⟩:=z7_spec (I:=I) hh.toConstants hz hh.tags
  obtain ⟨h4,hf⟩:=fuel_spec (I:=I) h3.ok
  have h34:=h3.merge h4 (Y:=extra) (fun _ h => h)
  have hv (k) (hk:5237≤k∧k≤5241):=h34.frame k (by lia)
    (by unfold extra Initialize.writes Initialize.startup Initialize.window Initialize.boot Initialize.fill solutionBase;omega)
  rw [enter,append,append,append,branch_zero hh.ready,step]
  refine ⟨after_fuel hc h4,(h4.frame _ (by decide) (by decide)).trans hn,hf,
    (hv _ (by decide)).trans hh.last,(hv _ (by decide)).trans hh.extra,
    (hv _ (by decide)).trans hh.ext,?_,correct_grid h12.frame h34.frame,?_,?_⟩
  · intro i hi k hk
    rw [← top_seed h12.frame τ i k hk,← hg i hi k hk]
    unfold RHS.Y lane
    rw [h4.frame _ (by unfold solutionBase;lia) (by unfold solutionBase;lia)]
  · intro i k
    unfold held packedRead
    rw [post_pad h2.frame h34.frame i k.val (by lia),hp _ i.isLt _ (by lia),ite_eq_left k.isLt]
  · intro i k hl hu
    unfold held packedRead
    rw [post_pad h2.frame h34.frame i k hu,hp _ i.isLt _ hu,ite_eq_right (by lia)]
    exact elem_eq read_zero
structure Ended (M:Mem) (τ:Perm) (N O:Mem):Prop extends Started M τ N where
  outcome:RHS.Solved N O
  count':rd O 6115=toWord (seen τ 65536)
  last':rd O 5237=toWord 37
  val38':rd O 5238=toWord 38
  ext':rd O 5241=toWord 41
theorem end_spec (h:Started M τ s.M) (f:Factors M D T τ) (hc:RHS.Correct) :
    Ended M τ s.M (step I RHS.solve s).M:=by
  have hs:=hc I s h.cursor (nonzero (f.move h.grid_eq)) h.fuel
  have hh (k:Nat) (hk:k=6115∨k=5237∨k=5238∨k=5241) :=
    hs.frame k (by unfold RHS.safe;lia)
      (.inl (by unfold solutionBase;lia)) (.inl (by unfold Tiny.origin;lia))
  unfold step
  exact ⟨h,hs,(hh _ (by decide)).trans h.count,(hh _ (by decide)).trans h.last,
    (hh _ (by decide)).trans h.val38,(hh _ (by decide)).trans h.ext⟩
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackEntering
section SourceV15RestorePackInterface
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
abbrev Letters:=Fin 75→Fin 84186→H
structure Initial (M:Mem) (τ:Perm) (D:Eliminate.Matrix H 65536 84186)
    (y:Letters) (z:Probe.Triple F 20):Prop where
  setup:Setup M τ
  factors:Factors M D (Branch.topMat D) τ
  pivots:FirstPivots (Branch.topMat D) τ
  probes : ∀ i,Probes.Results M z i
  rows : ∀ (l:Fin 75) (i:Fin 84186),eval32 (lane M (rhsBase + 48 * atRow i) l.val)=embed (y l i)
  backup:Backed M y
  spare : ∀ (l:Fin 96) (i:Fin 84192),75≤l.val→lane M (rhsBase+48*i.val) l.val=0
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackInterface
section SourceHybridDecoderLedgerJoin
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
theorem permutation (h:State T M c) : ∃ τ:Labels,Adjoint.Pack.IDs M τ:=by
  let labelMap:Location→Location:=fun i => ⟨id M i.val,h.bound _ i.isLt⟩
  have hj:Function.Bijective labelMap:=by
    refine ⟨fun i j he => Fin.ext (h.inj _ _ i.isLt j.isLt (congrArg (fun p:Location => p.val) he)),?_⟩
    intro i
    obtain ⟨j,hj,he⟩:=h.onto i.val i.isLt
    exact ⟨⟨j,hj⟩,Fin.ext he⟩
  exact ⟨Equiv.ofBijective labelMap hj,fun i => id_word M i.val⟩
theorem after_setup (h:Boot.Prepared P M) (hc:Const N)
    (hf:Tail 7000 0 65536 M N) {τ:Labels} (ht:Adjoint.Pack.IDs N τ) :
    Adjoint.Pack.Resolve.Setup N τ:=by
  have hi:=hc.ready
  have hg:Cure.Good N:=by
    refine ⟨hi.inv,hi.size,hi.one,hi.r31,hi.r33,hi.m1,hi.m2,hi.zero,hi.rot,hi.five,
      hc.idx 12 (by decide),?_,?_⟩
    all_goals
      rw [hf.keep _ (by unfold outside Rect.remote Tri.guard matrixBase;decide)]
      exact h.info.get (by decide +kernel)
  have hr:Adjoint.Regs N:=⟨hg,hi.mask,hc.base,hc.rows,hc.cols,hc.stride,
    (hf.keep 6309 (by unfold outside Rect.remote Tri.guard matrixBase;decide)).trans
      (h.info.get (by decide +kernel))⟩
  refine ⟨⟨hr,hc.grid,hc.idx 3 (by decide),hc.idx 16 (by decide),hc.idx 32 (by decide),
    hc.idx 48 (by decide),hc.idx 63 (by decide),hc.idx 64 (by decide),?_,?_,hc.actual,hc.ids,
    hc.idx 38 (by decide)⟩,?_,hc.idx 37 (by decide),hc.idx 41 (by decide),ht⟩
  all_goals
    rw [hf.keep _ (by unfold outside Rect.remote Tri.guard matrixBase;decide)]
    exact h.info.get (by decide +kernel)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
theorem id_perm {τ:Labels} (h:Adjoint.Pack.IDs M τ) (p:Location) :
    id M p.val=(τ p).val:=by
  have he:Scan.Index M p.val=toWord (τ p).val:=h p
  rw [id,he,toNat_toWord (by lia)]
theorem first_pivots (h:At T M 65536 65536) {τ:Labels} (he:Adjoint.Pack.IDs M τ) :
    Adjoint.Pack.FirstPivots T τ:=by
  intro p hp
  rw [basis_iff]
  constructor
  · rintro ⟨j,hj,hv⟩
    have hg:=h.prev j hj
    unfold Picked at hg
    split at hg
    · have hh:=Option.some.inj (hg.symm.trans hv)
      have ht:id M j=id M p.val:=(congrArg Fin.val hh).trans (id_perm he p).symm
      rwa [← h.inj _ _ (by lia) p.isLt ht]
    simp [hv] at hg
  intro hj
  refine ⟨p.val,hj,?_⟩
  have hg:=h.prev _ hj
  rw [id_perm he p] at hg
  exact hg.some hp
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
open Adjoint.Pack
variable {D:Eliminate.Matrix H 65536 84186} {τ:Labels}
abbrev ChecksInput:=Fin 18650→Fin 12→H
variable {data:Fin 75→Fin 84186→H} {w:ChecksInput}
theorem top_action (h:At T M 65536 65536) (hp:IDs M τ) (x:Msg) (p:Location)
    (hi:(τ p).val < 68090):T x ⟨(τ p).val,hi⟩=topAct M x p:=by
  have hv:=id_perm hp p
  have hg:=coef ((LinearMap.proj ⟨(τ p).val,hi⟩).comp T) x
  change (∑ j,T (Pi.single j 1) ⟨(τ p).val,hi⟩ * x j)=_ at hg
  simp only [topAct,lowerAct,upperAct]
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  refine hg.symm.trans ?_
  apply Finset.sum_congr rfl
  intro k _
  have ht:=product h p.isLt (hv.trans_lt hi) k
  rw [ht,show (⟨id M p.val,hv.trans_lt hi⟩:Original)=⟨(τ p).val,hi⟩ from Fin.ext hv]
theorem factor_data (h:At (Branch.topMat D) M 65536 65536) (hp:IDs M τ)
    (hh : ∀ (i:Tiny.Idx) (j:Fin 65536),val M (68096+i.val) j.val=D (Pi.single j 1) (bottomID i)) :
    Factors M D (Branch.topMat D) τ:=by
  refine ⟨?_,fun _ _ => rfl,top_action h hp,?_⟩
  · intro i hi
    change val M i i≠0
    rw [h.cell _ _ (by lia) hi,top hi le_rfl]
    exact nonzero _ _
  intro x i
  have hg:=coef ((LinearMap.proj (bottomID i)).comp D) x
  refine hg.symm.trans ?_
  unfold heldAct
  apply Finset.sum_congr rfl
  intro j _
  rw [show Adjoint.cell M (68096+i.val) j.val=D (Pi.single j 1) (bottomID i) from hh i j]
  rfl
theorem launch_factor (h:Boot.Prepared P M) (hn:Narrow (Branch.topMat D))
    (hs:Source M (fun i j => D (Pi.single j 1) i) data w) :
    At (Branch.topMat D) M 0 65536:=by
  refine ⟨prepared_state h hn,?_⟩
  intro i j hi hj
  have hu:id M i=i:=by
    have hv:Scan.Index M i=toWord i:=h.perm i hi
    rw [id,hv,toNat_toWord (by lia)]
  rw [hu,waiting (by lia) (by lia),residual,initial]
  apply embed.injective
  rw [← at_pivot,Pivot.value,Scan.scalar]
  by_cases he:i < 68090
  · rw [dite_eq_left he,dite_eq_left hj]
    have hx:=hs.1 (topID ⟨i,he⟩) ⟨j,hj⟩
    have ht:atRow (topID ⟨i,he⟩)=i:=by rw [atRow,ite_eq_left (show (topID ⟨i,he⟩).val<68090 from he)];rfl
    rw [ht] at hx
    exact hx
  rw [dite_eq_right he,map_zero,lane,h.dummyM _ (by unfold Boot.dummyA;lia)
    (by unfold Boot.dummyA;lia)]
  simp
  exact eval32_zero
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
open RecursionFast Lvm.X Lvm6.X Work Quad Quad.Eliminate Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {T:TopMap} {M N P Q:Mem} {sp a b c d i j k l n r u v y z:Nat}
attribute [local irreducible] residual choice mark
open Adjoint.Pack
variable {D:Eliminate.Matrix H 65536 84186} {τ:Labels}
variable {data:Resolve.Letters} {w:ChecksInput} {q:Probe.Triple F 20}
theorem hold_rows (h:Tail 7000 0 65536 M N)
    (hs:Source M (fun i j => D (Pi.single j 1) i) data w)
    (i:Tiny.Idx) (j:Fin 65536) :
    val N (68096+i.val) j.val=D (Pi.single j 1) (bottomID i):=by
  apply embed.injective
  rw [← at_pivot,Pivot.value,Scan.scalar,lane,h.keep _ (by
    unfold outside Rect.remote Tri.guard matrixBase; omega)]
  have hx:=hs.1 (bottomID i) j
  have ht:atRow (bottomID i)=68096+i.val:=bot_phys i
  rw [ht] at hx
  exact hx
theorem preserved_rhs (h:Tail 7000 0 65536 M N)
    (i l:Nat) (hi:i < 84192) (hl:l < 96) :
    lane N (rhsBase+48*i) l=lane M (rhsBase+48*i) l:=by
  unfold lane
  rw [h.keep _ (by unfold outside Rect.remote Tri.guard matrixBase rhsBase;omega)]
theorem preserved_backup (h:Tail 7000 0 65536 M N) (hb:Backed M data):Backed N data:=by
  intro l i hi
  refine Eq.trans ?_ (hb l i hi)
  unfold lane
  rw [h.keep _ (by unfold outside Rect.remote Tri.guard matrixBase Copies.backup;omega)]
theorem preserved_probes (I:Array Word) {s:St} (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hq : ∀ i,Probes.Results s.M q i) (hp:Boot.Prepared (semXIR I Save.saveHeld.ir s).M M)
    (h:Tail 7000 0 65536 M N) (i:Fin 18650):Probes.Results N q i:=by
  intro j
  have ht:=(Copies.save I hi hs).2.1
  rw [h.keep _ (by unfold outside Rect.remote Tri.guard matrixBase Probes.dst;lia),
    hp.spare _ (by unfold Probes.dst;lia) (by unfold Probes.dst;lia)
      (by unfold Boot.dummyA matrixBase Probes.dst;lia) (by unfold rhsBase Probes.dst;lia),
    ht _ (by unfold Probes.dst;lia) (Or.inl (by unfold Copies.backup Probes.dst;lia))]
  exact hq i j
theorem sufficient (I:Array Word) {s:St} (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hn:Narrow (Branch.topMat D))
    (hw:Source s.M (fun i j => D (Pi.single j 1) i) data w)
    (hq : ∀ i,Probes.Results s.M q i) :
    let x:=semXIR I Save.saveHeld.ir s
    let t:=semXIR I Boot.initialPhase.ir x
    let u:=semXIR I Boot.factor.ir t
    ∃ τ,Resolve.Initial u.M τ D data q:=by
  obtain ⟨hx,hx',hg,hb⟩:=save_source I hi hs hw
  have hp:=Boot.init_ok I hx hx'
  have ha:=hp.source hg
  have hf:=launch_factor hp hn ha
  obtain ⟨hc,hu,ht⟩:=factor I (prepared_run hp) (prepared_instr hp) hf
  obtain ⟨τ,hτ⟩:=permutation hu.toState
  refine ⟨τ,after_setup hp hc ht hτ,factor_data hu hτ (hold_rows ht ha),
    first_pivots hu hτ,preserved_probes I hi hs hq hp ht,?_,preserved_backup ht (hp.backed hb),?_⟩
  · intro l i
    rw [preserved_rhs ht _ _ (by unfold atRow;split <;> lia) (by lia)]
    exact ha.2.1 l i
  intro l i hl
  rw [preserved_rhs ht _ _ i.isLt l.isLt]
  exact hp.zero_lanes l i hl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Control.LU
end SourceHybridDecoderLedgerJoin
section SourceV15RestorePackStages
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
def done (M:Mem) (m:Msgs):=Good M∧rd M 7999=1∧rd M 6011=0∧Result M m∧Apply.HighZero M
theorem survived (h : ∀ i,Tiny.safe i→ rd N i=rd M i) :
    Apply.Solved N (result M):=by
  intro i k hk
  refine Eq.trans ?_ (result_spec M i k hk)
  unfold lane
  rw [h _ (Tiny.safe_of_high (by unfold Apply.Yptr solutionBase;lia)
    (.inr (by unfold Tiny.finish Tiny.origin Apply.Yptr solutionBase;lia))
    (.inl (by unfold Tiny.idbase Apply.Yptr solutionBase;lia)))]
theorem last_step {m:Msgs} (h:Ended M τ N s.M) (f:Factors M D T τ)
    (ht:FirstPivots T τ) (hD:Function.Injective D)
    (hr:Corrected M D m) (hs:c=seen τ 65536) :
    done (run I Apply.applySolution (semXIR I Tiny.tiny.ir s)).M m:=by
  have hu:Solved M N s.M τ:=⟨h.outcome,h.fill,hr.spare,h.low⟩
  have f':=f.move h.grid_eq
  have hc:c≤6:=hs.symm ▸ seen_max τ 65536
  have he:c≤16096:=by lia
  have hg:=h.outcome.regs
  have hin:Tiny.Inputs s.M:=⟨hg.stride,h.val38',h.ext',hg.held,hg.hold⟩
  obtain ⟨hx,⟨B,σ,hv⟩,hf⟩:=Tiny.tiny_spec I hg.adj.ready hin hg.goals
    (h.count'.trans (congrArg toWord hs.symm)) hc he (hu.full hs hD f' ht)
      (held_spec s.M) (fun _ _ => rfl) (hu.unused f' hc)
  have hs':=tinyShift hg.adj hx (size_sem ..) hf
  have hg':=safe_regs hg.adj hs'
  have hlow (i:Nat) (hi:i=6115∨i=6311∨i=5238∨i=5237∨i=6101) :=
    hf i (by unfold Tiny.safe Tiny.pristine Tiny.stable Tiny.outer Tiny.heldFrame Tiny.clean Tiny.origin Tiny.idbase;omega)
  have hp:Apply.Prelude (semXIR I Tiny.tiny.ir s).M c :=
    ⟨(hlow _ (by decide)).trans (h.count'.trans (congrArg toWord hs.symm)),
      (hlow _ (by decide)).trans hg.hold,(hlow _ (by decide)).trans h.val38',
      (hlow _ (by decide)).trans h.last',(hlow _ (by decide)).trans hg.sol⟩
  obtain ⟨hf',ho,hz,ht',hy⟩:=Apply.apply_spec (I:=I) hg' hp hc he (survived hf) hv.hold
  have hm:=hu.correct m f' ht hr h.data hs hv.valid
  exact ⟨hf'.ok,ho,hz,(congrArg (Result _) hm).mp ht',hy⟩
theorem reconstruct_spec {m:Msgs} (hc:RHS.Correct)
    (h:Setup s.M τ) (f:Factors s.M D T τ) (ht:FirstPivots T τ) (hD:Function.Injective D)
    (hr:Corrected s.M D m) :
    done (semXIR I Reconstruct.reconstruct.ir s).M m:=by
  have he:=end_spec (I:=I) (enter_spec (I:=I) h) f hc
  rw [phase_eq,phase,append,append,append,step_single,← flat_eq]
  exact last_step (c:=seen τ 65536) he f ht hD hr rfl
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
def kick:=[reset] ++ [.branch 6007 Reconstruct.z2 Reconstruct.z7] ++ [const 5157 24000000]
def changing (k:Nat):=resets k∨extra k
theorem boot_eq (I:Array Word) (s:St) :
    semXIR I Boot.finish.ir s=step I RHS.solve (run I kick s):=by
  simp only [kick,append,step_single,step,Boot.finish,Op.ir,
    semXIR_seq]
  rfl
theorem kick_spec {y:Letters} (h:Initial s.M τ D y z) :
    let N:=(run I kick s).M
    Shift s.M N changing∧Started s.M τ N:=by
  obtain ⟨h2,hz⟩:=reset_spec (I:=I) h.setup.regs.toGood
  have h12:Shift s.M (run I [reset] s).M once :=
    ⟨h2.ok,fun i hi hx => h2.frame i hi fun hh => hx (.inr hh)⟩
  have hh:=h.setup.once h12
  obtain ⟨h3,hc,hn,hg⟩:=z7_spec (I:=I) hh.toConstants hz hh.tags
  obtain ⟨h4,hf⟩:=fuel_spec (I:=I) h3.ok
  have h34:=h3.merge h4 (Y:=extra) (fun _ h => h)
  have hv (k) (hk:5237≤k∧k≤5241):=h34.frame k (by lia)
    (by unfold extra Initialize.writes Initialize.startup Initialize.window Initialize.boot Initialize.fill solutionBase;omega)
  rw [kick,append,append,branch_zero hh.ready,step]
  refine ⟨h2.merge h34 (fun _ h => h),after_fuel hc h4,(h4.frame _ (by decide) (by decide)).trans hn,hf,
    (hv _ (by decide)).trans hh.last,(hv _ (by decide)).trans hh.extra,
    (hv _ (by decide)).trans hh.ext,?_,correct_grid h12.frame h34.frame,?_,?_⟩
  · intro i hi k hk
    rw [← top_seed h12.frame τ i k hk,← hg i hi k hk]
    unfold RHS.Y lane
    rw [h4.frame _ (by unfold solutionBase;lia) (by unfold solutionBase;lia)]
  · intro i k
    unfold held packedRead
    rw [post_pad h2.frame h34.frame i k.val (by lia)]
  · intro i k hl hu
    unfold held packedRead
    rw [post_pad h2.frame h34.frame i k hu]
    have hh:=h.spare ⟨k,hu⟩ ⟨68096+i.val,by lia⟩ hl
    change lane s.M (rhsBase + 48*(68096+i.val)) k=0 at hh
    rw [show Tiny.ptr i.val=rhsBase + 48*(68096+i.val) by unfold Tiny.ptr Tiny.origin rhsBase;lia,hh]
    exact elem_eq read_zero
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
def preserve (i:Nat):=i=6003∨i=6004∨i=6007 ∨
    (65536≤ i∧(i < solutionBase∨solutionBase+48*65536≤ i) ∧
       (i < Tiny.origin∨Tiny.origin+48*16096≤ i))
def Transit (M O:Mem) := ∀ i,preserve i→ rd O i=rd M i
theorem transit (h:Shift M N changing) (hs:RHS.Solved N O):Transit M O:=by
  intro i hi
  unfold preserve Tiny.origin solutionBase at hi
  rw [hs.frame _ (by unfold RHS.safe;lia)
    (by unfold RHS.untouched solutionBase;lia)
    (by unfold RHS.untouched Tiny.origin;lia),
    h.frame _ (by lia) (by
      unfold changing resets extra Initialize.writes Initialize.startup Initialize.boot Initialize.fill Initialize.window
      unfold solutionBase; omega)]
theorem reentry (h:Setup M τ) (ho:Transit M O) (hs:Ended M τ N O):Setup O τ:=by
  have g:=hs.outcome.regs
  refine ⟨⟨g.adj,g.grid,g.three,g.sixteen,g.halfBlock,g.stepR,g.edge,g.block,g.sol,g.hold,
    (ho _ (by unfold preserve;lia)).trans h.bound,(ho _ (by unfold preserve;lia)).trans h.idPtr,
    hs.val38'⟩,(ho _ (by unfold preserve;lia)).trans h.ready,hs.last',hs.ext',h.tags.move ?_⟩
  intro i hi hj
  exact ho _ (by unfold preserve Tiny.origin solutionBase; unfold ids at hi hj;lia)
theorem probes_move (h : ∀ i,Probes.Results M z i) (ho:Transit M O) :
    ∀ i,Probes.Results O z i:=by
  intro i j
  rw [ho _ (by unfold preserve Probes.dst Tiny.origin solutionBase;lia)]
  exact h i j
theorem spare_move (h:SpareZero M) (ho:Transit M O):SpareZero O:=by
  intro i hi k hl hu
  rw [← h i hi k hl hu]
  unfold packedRead lane
  rw [ho _ (by unfold preserve Initialize.src rhsBase Tiny.origin solutionBase;omega)]
theorem initial_spare {y:Letters} (h:Initial M τ D y z):SpareZero M:=by
  intro i hi k hl hu
  have hh:=h.spare ⟨k,hu⟩ ⟨i,by lia⟩ (by change 75≤k;lia)
  change lane M (rhsBase+48*i) k=0 at hh
  unfold packedRead Initialize.src
  rw [hh]
  exact elem_eq read_zero
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
structure Contacts (M:Mem) (y:Letters):Prop where
  rows : ∀ (l:Lanes) (i:Slot),i.val < 68090 →
    eval32 (lane M (rhsBase+48*atRow i) l.val)=embed (y l i)
  backup:Backed M y
  spare:SpareZero M
variable {y:Letters}
theorem contacts (h:Initial M τ D y z) (ho:Transit M O):Contacts O y:=by
  refine ⟨?_,?_,spare_move (initial_spare h) ho⟩
  · intro l i hi
    rw [← h.rows]
    unfold lane
    rw [ho _ (by unfold preserve rhsBase atRow solutionBase Tiny.origin;rw [ite_eq_left hi];lia)]
  intro l i hi
  rw [← h.backup l i hi]
  unfold lane
  rw [ho _ (by unfold preserve Copies.backup solutionBase Tiny.origin;lia)]
theorem Contacts.affected (h:Contacts M y) (hf:Keep M N Pack.affected):Contacts N y:=by
  refine ⟨?_,?_,?_⟩
  · intro l i hi
    rw [← h.rows l i hi]
    unfold lane
    rw [affected_rhs hf _ (.inl (by unfold atRow;rw [ite_eq_left hi];lia))]
  · intro l i hi
    rw [← h.backup l i hi]
    unfold lane
    rw [affected_rhs hf _ (.inr (by lia))]
  intro i hi k hl hu
  rw [← h.spare i hi k hl hu]
  unfold packedRead lane
  rw [affected_rhs hf _ (.inl (by unfold Initialize.src;lia))]
theorem Contacts.primal_eq (h:Contacts M y) (l:Lanes):primal M l=y l:=by
  funext i
  apply embed.injective
  unfold primal rhs ix
  dsimp only
  by_cases hi:i.val < 68090
  · rw [ite_eq_left (by unfold atRow;rw [ite_eq_left hi];lia),← (packed_eq ..).2]
    exact h.rows l i hi
  rw [ite_eq_right (by unfold atRow;rw [ite_eq_right hi];lia),← (packed_eq ..).2,
    show atRow i-68096=i.val-68090 by unfold atRow;rw [ite_eq_right hi];lia]
  exact h.backup l i (by lia)
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
def extend (C:Slot→Cure.Vec) (i:Pos):Cure.Vec :=
  if h:i.val < 68090 then C ⟨i.val,h.trans (by decide)⟩
  else if g:68096≤ i.val then C ⟨i.val-6,by clear * - i g; omega⟩ else 0
theorem extend_at (C:Slot→Cure.Vec) (i:Slot):extend C (ix i)=C i:=by
  by_cases hi:i.val < 68090
  · simp only [extend,ix,atRow,hi,ite_true,dite_eq_left]
  have hh:atRow i=i.val+6:=ite_eq_right hi
  have ha:68096≤atRow i:=by lia
  rw [extend,dite_eq_right (show ¬ (ix i).val < 68090 from not_lt.mpr (le_trans (by decide) ha)),
    dite_eq_left (show 68096≤(ix i).val from ha)]
  exact congrArg C (Fin.ext (by change atRow i-6=i.val;lia))
def Mistakes (D:Eliminate.Matrix H 65536 84186) (m:Msgs) (y:Letters) :=
    ∃ e:Finset (Fin 84186),e.card≤2 ∧ ∀ l i,i∉e→y l i=D (m l) i
structure Payload (R:Data) (D:Eliminate.Matrix H 65536 84186)
    (m:Msgs) (y:Letters):Prop where
  error : ∀ l i,y l i + R.e l i=D (m l) i
  parity : ∀ l,syn R.D (y l)=R.syn l
theorem payload {C:Slot→Cure.Vec} {m:Msgs} {y:Letters}
    (hz : ∀ x,syn C (D x)=0) (hs:separates C) (he:Mistakes D m y) :
    ∃ R:Data,R.D=C∧Payload R D m y:=by
  obtain ⟨S,hS,hf⟩:=he
  let R:Data:=⟨C,fun l i => y l i + D (m l) i,S,extend C,hS,
    fun l i hi => by change y l i + D (m l) i=0;rw [hf l i hi,double],hs,extend_at C,
    fun i hi hj => by rw [extend,dite_eq_right (by lia),dite_eq_right (by lia)]⟩
  refine ⟨R,rfl,?_,?_⟩
  · intro l i
    change y l i + (y l i + D (m l) i)=_
    rw [← add_assoc,double,zero_add]
  intro l
  funext j
  change syn C (y l) j=syn C (fun i => y l i + D (m l) i) j
  have hh:=congrFun (hz (m l)) j
  simp only [syn,Pi.zero_apply] at hh
  simp only [syn,add_mul,sum_add_distrib,hh,add_zero]
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
def repairArea (i:Nat):=Pack.affected i ∨ ¬ Copies.outside i ∨
    Copies.hold≤ i∧i < Copies.hold+Copies.length∨finalWrites i
theorem through (h:Shift M N affected) (hr:Adjoint.Regs N)
    (hf : ∀ i,Copies.outside i→(i < Copies.hold∨Copies.hold+Copies.length≤ i)→ rd O i=rd N i)
    (hs:Shift O t.M finalWrites) :
    Shift M t.M repairArea∧Adjoint.Regs t.M:=by
  have hu (i:Nat) (hi:256≤ i) (ho:Copies.outside i)
      (hb:i < Copies.hold∨Copies.hold+Copies.length≤ i)
      (he : ¬ finalWrites i):=(hs.frame i hi he).trans (hf i ho hb)
  constructor
  · refine ⟨hs.ok,?_⟩
    intro i hi he
    unfold repairArea at he
    exact (hu i hi (by tauto) (by omega) (by tauto)).trans (h.frame i hi (by tauto))
  apply hr.move hs.ok
  intro i hi
  unfold constReg at hi
  apply hu _ (by omega) (by unfold Copies.outside;omega)
    (by unfold Copies.hold;omega)
  rintro (hw | ⟨j,hg,_⟩)
  · unfold Cure.Writes Scratch keys at hw;omega
  unfold rhsBase at hg;omega
theorem changed_frame (hf:Keep M N repairArea) (i:Nat)
    (hi:i=5001∨5200≤ i∧i≤5264∨i=6101∨i=6311∨i=6003∨i=6004 ∨
      i=6007∨ids≤ i∧i < ids+68096∨matrixBase≤ i∧i<matrixBase + 84192*32768) :
    rd N i=rd M i:=by
  unfold ids matrixBase at hi
  apply hf _ (by omega)
  rintro (ha | hc | hc | hw | ⟨j,hg,hj⟩)
  · unfold affected Tiny.finish Tiny.origin Tiny.idend Tiny.idbase ds flags base synd at ha;omega
  · unfold Copies.outside at hc;omega
  · unfold Copies.hold Copies.length at hc;omega
  · unfold Cure.Writes Scratch keys at hw;omega
  unfold rhsBase at hg hj;omega
theorem changes (hf:Keep M N repairArea) (h:Setup M τ) (hr:Adjoint.Regs N) :
    Setup N τ∧grid M N:=by
  have hh:=changed_frame hf
  refine ⟨⟨⟨hr,(hh _ (by lia)).trans h.grid,(hh _ (by lia)).trans h.three,
    (hh _ (by lia)).trans h.sixteen,(hh _ (by lia)).trans h.halfBlock,
    (hh _ (by lia)).trans h.stepR,(hh _ (by lia)).trans h.edge,
    (hh _ (by lia)).trans h.block,(hh _ (by lia)).trans h.sol,
    (hh _ (by lia)).trans h.hold,(hh _ (by lia)).trans h.bound,
    (hh _ (by lia)).trans h.idPtr,(hh _ (by lia)).trans h.extra⟩,
    (hh _ (by lia)).trans h.ready,(hh _ (by lia)).trans h.last,(hh _ (by lia)).trans h.ext,
    h.tags.move ?_⟩,?_⟩
  · exact fun i hi hj => hh i (by omega)
  intro i j hi hj
  unfold Adjoint.cell packedRead lane
  rw [hh _ (by lia)]
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
theorem restore_spare (h:SpareZero M)
    (hf : ∀ i,Copies.outside i→(i < Copies.hold∨Copies.hold+Copies.length≤ i)→ rd N i=rd M i)
    (hs:Shift N O finalWrites):SpareZero O:=by
  intro i hi k hl hu
  rw [← h i hi k hl hu]
  unfold packedRead lane
  rw [hs.frame _ (by unfold Initialize.src rhsBase;lia) ?_,
    hf _ (Copies.high (by unfold Initialize.src rhsBase;lia)) (.inl (by unfold Initialize.src rhsBase Copies.hold;lia))]
  rintro (hw | ⟨j,hj,hb⟩)
  · unfold Cure.Writes Scratch keys Initialize.src rhsBase at hw;lia
  unfold Initialize.src at hj hb
  lia
theorem correct_of_view {m:Msgs} (h:SpareZero M)
    (hr : ∀ a:Slot,∀ l:Lanes,view M (ix a) l.val=embed (D (m l) a)) :
    Corrected M D m:=by
  refine ⟨?_,?_,h⟩
  · intro i k
    apply embed.injective
    rw [← hr,← (packed_eq ..).2]
    unfold view
    rw [show (ix (topID i)).val=i.val from top_phys i]
    rfl
  intro i k
  apply embed.injective
  rw [← hr,← held_eq]
  unfold view RHS.Hld
  rw [show (ix (bottomID i)).val=68096+i.val from bot_phys i,
    show rhsBase+48*(68096+i.val)=Tiny.origin+48*i.val by unfold rhsBase Tiny.origin;lia]
theorem repair {m:Msgs} {y:Letters} {R:Data}
    (h:Setup M τ) (f:Factors M D T τ) (p:Payload R D m y)
    (hv:Contacts M y) (hf:Shift M s.M affected) (hs:Adjoint.Regs s.M) (ht:Table R s.M) :
    let N:=(semXIR I Repair.repair.ir s).M
    Setup N τ∧Factors N D T τ∧Corrected N D m:=by
  obtain ⟨hu,hv',_⟩:=repair_spec (I:=I) hs.toGood ht
  obtain ⟨_,hd,_⟩:=Copies.restore I hs.inv hs.room hs.one
  obtain ⟨ha,hg⟩:=through hf hs hd hu
  obtain ⟨h',hf'⟩:=changes ha.frame h hg
  have hc:=hv.affected hf.frame
  have hr:=restore_source I hs.inv hs.room hs.one hc.backup hc.rows
  refine ⟨h',f.move hf',correct_of_view (restore_spare hc.spare hd hu) ?_⟩
  intro a l
  rw [hv',← p.error,map_add]
  exact congrArg (· + _) (hr l a)
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6600
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
open Finset
variable {τ:Perm} {σ:Tiny.Order} {A B:Tiny.Block} {z:Probe.Triple F 20}
variable {W':Eliminate.Matrix H c 16096} {he:c≤16096}
variable {D:Eliminate.Matrix H 65536 84186} {hD:Function.Injective D}
variable {T:Eliminate.Matrix H 65536 68090}
namespace Resolve
open Initialize
attribute [local irreducible] Eliminate.basisSet seen
theorem after_dual {m:Msgs} {y:Letters} {R:Data}
    (h:Setup s.M τ) (f:Factors s.M D T τ) (ht:FirstPivots T τ)
    (p:Payload R D m y) (hc:Contacts s.M y)
    (hz : ∀ i,Probes.Results s.M z i) (hR:R.D=fixedChecks D hD z)
    (hu:Solved M N s.M τ) (f':Factors N D T τ)
    (hn:rd s.M 6115=toWord (seen τ 65536)) :
    let O:=(semXIR I Repair.repair.ir (semXIR I Dual.dual.ir s)).M
    Setup O τ∧Factors O D T τ∧Corrected O D m:=by
  have hp:Prelude s.M τ (seen τ 65536):=⟨h.regs,h.idPtr,h.tags,h.bound,hn,h.hold,h.extra,h.ext⟩
  have hg:=seen_max τ 65536
  obtain ⟨hv,hh,hq⟩:=dual_spec (I:=I) (W':=tinyMatrix s.M (seen τ 65536)) hp hg
    (held_spec s.M) (fun _ _ => rfl) (hu.unused f' hg) hD ht
    (basis s.M _) (hu.linear rfl) f (hu.free rfl f') (hu.kernel rfl f' ht)
    hz R hR (fun j => (congrArg (syn R.D) (hc.primal_eq j)).trans (p.parity j))
  exact repair h f p hc hv hh hq
attribute [local instance] tower
local instance:Module H F:=tower.toModule
theorem finishes (hs:RHS.Correct) (I:Array Word) (s:St) (τ:Perm)
    (D:Eliminate.Matrix H 65536 84186) (hD:Function.Injective D)
    (m:Msgs) (y:Letters) (z:Probe.Triple F 20) (h:Initial s.M τ D y z)
    (hd:separates (fixedChecks D hD z))
    (he : ∃ e:Finset (Fin 84186),e.card≤2 ∧ ∀ l i,i∉e→y l i=D (m l) i) :
    Result (semXIR I (.seq Boot.finish.ir (.seq Dual.dual.ir
      (.seq Repair.repair.ir Reconstruct.reconstruct.ir))) s).M m:=by
  have hz : ∀ x,syn (fixedChecks D hD z) (D x)=0 :=
    Parity.check_code (Eliminate.plan D hD (by decide:84186-65536≤2^20))
      Quad.Tasks.Inner.Physical.split z
  obtain ⟨R,hR,p⟩:=payload hz hd he
  obtain ⟨hf,hk⟩:=kick_spec (I:=I) h
  have hv:=end_spec (I:=I) hk h.factors hs
  have ho:=transit hf hv.outcome
  have h':=reentry h.setup ho hv
  have hu:Solved s.M (run I kick s).M (step I RHS.solve (run I kick s)).M τ :=
    ⟨hv.outcome,hv.fill,initial_spare h,hv.low⟩
  have f':=h.factors.move hv.grid_eq
  obtain ⟨hg,ft,hp⟩:=after_dual (I:=I) (hD:=hD) h' (f'.move (grid_ok hv.outcome)) h.pivots p
    (contacts h ho) (probes_move h.probes ho) hR hu f' hv.count'
  rw [semXIR_seq,semXIR_seq,semXIR_seq,boot_eq]
  exact (reconstruct_spec (I:=I) hs hg ft h.pivots hD hp).2.2.2.1
end Resolve
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Pack
end SourceV15RestorePackStages
section SourceHybridDecoderCertified
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open Lvm.X Lvm6.X Adjoint.Pack
attribute [local irreducible] semXIR
theorem core_correct:SolverSpec:=by
  intro I s D hD z m y hi hs hn hsep herr hsrc
  have hq : ∀ i,Probes.Results s.M z i:=hsrc.2.2
  obtain ⟨τ,h0⟩:=Control.LU.sufficient I hi hs hn hsrc hq
  have hf:=Resolve.finishes RHS.certified I _ τ D hD m y z h0 hsep herr
  have combine (p q a b c r:XIR)
      (h : ∀ u,semXIR I q u=semXIR I c (semXIR I b (semXIR I a u))) :
      semXIR I (.seq p (.seq q r)) s =
      semXIR I (.seq c r) (semXIR I b (semXIR I a (semXIR I p s))) := by
    rw [semXIR_seq,semXIR_seq,h,semXIR_seq]
  rw [coreIR,combine _ _ _ _ _ _ (Boot.separate I)]
  exact hf
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderCertified
