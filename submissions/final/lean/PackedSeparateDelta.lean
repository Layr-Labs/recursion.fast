import PackedSeparatePhase
section SourceSeparateCount
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {p:Nat} {small:Bool}
def lastPhase (small:Bool):=if small then 2 else 9
def height (small:Bool) (p:Nat) :=
  if small∧p=2 then 7 else if p%5=0 then 12 else 13
structure Counts (M N:Mem) (small:Bool) (p:Nat):Prop where
  stop:rd N 5075=if p=lastPhase small then 1 else 0
  rows:rd N 23=toWord (height small p)
  keep : ∀ v,v≠5003→v≠5075→v≠23→ rd N v=rd M v
theorem counts_ok (I:Array Word) (h:65536≤s.M.size)
    (h2:rd s.M 5202=2) (h9:rd s.M 5209=9) (hz:rd s.M 3015=0)
    (hph:rd s.M 5013=toWord p) (hp:p < 10)
    (hN:rd s.M 5011=0↔small) (hn:rd s.M 23=if p%5=0 then 12 else 13) :
    Counts s.M (semXIR I counts.ir s).M small p:=by
  have hne:(1:Word)≠0:=by decide
  have h₂:toWord p=2↔p=2:=by
    constructor
    · intro he;rw [← toNat_toWord (show p < 2^64 by exact Nat.lt_trans hp (by decide)),he];rfl
    · intro he;rw [he];rfl
  have h₉:toWord p=9↔p=9:=by
    constructor
    · intro he;rw [← toNat_toWord (show p < 2^64 by exact Nat.lt_trans hp (by decide)),he];rfl
    · intro he;rw [he];rfl
  have hword:toWord (if p%5=0 then 12 else 13)=if p%5=0 then 12 else 13:=by
    split <;> rfl
  cases small
  · refine ⟨?_,?_,fun v hv h₁ h₂' => ?_⟩ <;>
      simp (disch:=first | decide | ((try simp only [size_set]);omega))
        only [counts,lastPhase,height,z34,z35,z32,z33,Op.ir,semXIR,runPrims_cons,runPrims_nil,
          Prim.run,XOp.eval,rd_set_self,rd_set_ne,hph,hn,hz,h9,h₉,hN,Bool.false_eq_true,
          false_and,ite_true,ite_false,hword]
  · by_cases hs:p=2 <;>
      refine ⟨?_,?_,fun v hv h₁ h₂' => ?_⟩ <;>
      simp (disch:=first | decide | ((try simp only [size_set]);omega))
        only [counts,lastPhase,height,z34,z35,z32,z33,Op.ir,semXIR,runPrims_cons,runPrims_nil,
          Prim.run,XOp.eval,rd_set_self,rd_set_ne,hph,hn,hz,h2,h₂,hN,true_and,hs,ite_true,
          ite_false,hword,show toWord 2=2 from rfl,ite_eq_right hne] <;> rfl
theorem finish_ok (I:Array Word) (h:65536≤s.M.size) (h₁:rd s.M 5212=12)
    (hflag:rd s.M 5075≠0) :
    let t:=semXIR I finish.ir s
    (∀ v,v≠5003→v≠6012→v≠5000→ rd t.M v=rd s.M v) ∧
    (if rd s.M 5000=rd s.M 5001 then rd t.M 6012=0∧rd t.M 5000=rd s.M 5000
     else rd t.M 6012=rd s.M 6012∧rd t.M 5000=rd s.M 5000 - 12):=by
  have hne:(1:Word)≠0:=by decide
  by_cases hs:rd s.M 5000=rd s.M 5001 <;>
    refine ⟨fun v hv ha hb => ?_,?_⟩ <;>
    simp (disch:=first | decide | ((try simp only [size_set]);omega))
      only [finish,z36,z37,z38,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
        rd_set_self,rd_set_ne,h₁,ite_eq_right hflag,hs,ite_true,ite_false,ite_eq_right hne,and_self]
theorem more_ok (I:Array Word) {sp:Nat} (hi:Inv s.M) (h:65536≤s.M.size)
    (h₁:rd s.M 3006=1) (h₈:rd s.M 5208=8)
    (hflag:rd s.M 5075=0) (hs:rd s.M 5000=toWord sp)
    (hsp:6400≤sp) (ht:sp+8 < 65536)
    (hpp:rd s.M 5013=toWord p) :
    let t:=semXIR I finish.ir s
    (∀ v,v≠cTmp→v≠5013→v≠5004→v≠sp+8→ rd t.M v=rd s.M v) ∧
    rd t.M (sp+8)=toWord (p+1)∧rd t.M 5013=toWord (p+1):=by
  let L:XIR := .blk [.op .add 5013 5013 3006,.op .add 5004 5000 5208]
  let r:=semXIR I L s
  have h₀:r.M.size=s.M.size:=size_sem I _ _
  have hr:Inv r.M:=inv_sem I (P:=L) (s:=s) (by simp [L,WF,Prim.dst]) hi
  have hreg:rd r.M 5004=toWord (sp+8)∧rd r.M 5013=toWord (p+1) ∧
      ∀ v,v≠5013→v≠5004→ rd r.M v=rd s.M v:=by
    refine ⟨?_,?_,fun v hv hv' => ?_⟩ <;>
      simp (disch:=first | decide | ((try simp only [size_set]);omega))
        only [r,L,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,rd_set_self,rd_set_ne,hs,hpp,h₁,h₈]
    · exact toWord_add _ _
    · exact toWord_add _ _
  obtain ⟨hwrite,hkeep,_⟩:=store_sem I r hr (p:=5004) (v:=5013) (by decide)
    (by decide) hreg.1 (by unfold regs;exact Nat.le_trans (by decide) (Bounds.step hsp)) (Nat.lt_trans ht (by decide)) (by lia)
  rw [finish,Op.ir,semXIR_ite,ite_eq_left hflag,z39,Op.ir,semXIR_seq]
  exact ⟨fun v ht' ha hb hc => (hkeep v hc ht').trans (hreg.2.2 v ha hb),
    hwrite.trans hreg.2.1,(hkeep 5013 (Bounds.apart (Bounds.step hsp)) (by decide)).trans hreg.2.1⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateCount
section SourceSeparateBefore
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {p:Nat} {small:Bool}
def before:Op := .seq prepare counts
theorem cut_leaf (I:Array Word) (s:St) :
    semXIR I z40.ir s=semXIR I finish.ir (semXIR I worker (semXIR I before.ir s)):=by
  rw [z40_eq,before,Op.ir,Op.ir,Op.ir,Op.ir,Op.ir,semXIR_seq,semXIR_seq,semXIR_seq,semXIR_seq]
structure Header (M:Mem) (small:Bool) (p:Nat):Prop where
  inv:Inv M
  room:65536≤M.size
  zero:rd M 3015=0
  one:rd M 3006=1
  two:rd M 5202=2
  five:rd M 5205=5
  eight:rd M 5208=8
  nine:rd M 5209=9
  twelve:rd M 5212=12
  mode:rd M 5011=0↔small
  count:rd M 5013=toWord p
  max:p < 10
def Saved (v:Nat):=v≠5003∧v≠5073∧v≠5074∧v≠5075
structure Before (M N:Mem) (small:Bool) (p:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  start:rd N 24=if p%5=0 then 1 else 0
  count:rd N 23=toWord (height small p)
  stop:rd N 5075=if p=lastPhase small then 1 else 0
  boot:p%5=0→ rd N 6=rd M 5005∧rd N 7=rd M 5006 + toWord (shift p) ∧
    rd N 8=rd M 5007 + toWord (shift p)∧rd N 9=rd M 5008 ∧
    rd N 10=rd M 6072∧rd N 11=rd M 6068
  keep : ∀ v,v≠23→v≠24→(v < 6∨11 < v∨p%5≠0)→Saved v→ rd N v=rd M v
theorem before_ok (I:Array Word) (hh:Header s.M small p) :
    Before s.M (semXIR I before.ir s).M small p:=by
  let t:=semXIR I phase.ir s
  let r:=semXIR I initial.ir t
  let u:=semXIR I counts.ir r
  have h₁:Phase s.M t.M p:=phase_ok I hh.room hh.five hh.zero hh.count hh.max
  have hs₁:t.M.size=s.M.size:=size_sem I _ _
  have hs₂:r.M.size=s.M.size:=(size_sem I _ _).trans hs₁
  have h₂:Initial t.M r.M p :=
    initial_ok (s:=t) I (by rw [hs₁];exact hh.room)
      ((h₁.keep 3015 (by decide) (by decide) (by decide)).trans hh.zero) h₁.stepReg
  have hf (v:Nat) (hv:2560≤v) (hsp:Saved v):rd r.M v=rd s.M v :=
    (h₂.keep v (Bounds.above hv) (Bounds.above hv) (.inr (.inl (Nat.lt_of_lt_of_le (by decide) hv)))).trans (h₁.keep v hsp.1 hsp.2.1 hsp.2.2.1)
  have h₃:Counts r.M u.M small p :=
    counts_ok (s:=r) I (by rw [hs₂];exact hh.room)
      ((hf 5202 (by decide) (by unfold Saved; decide)).trans hh.two)
      ((hf 5209 (by decide) (by unfold Saved; decide)).trans hh.nine)
      ((hf 3015 (by decide) (by unfold Saved; decide)).trans hh.zero)
      ((hf 5013 (by decide) (by unfold Saved; decide)).trans hh.count) hh.max
      (by rw [hf 5011 (by decide) (by unfold Saved; decide)]; exact hh.mode) h₂.rows
  have inv:Inv u.M:=inv_sem I (s:=s) (P:=before.ir)
    (Op.valid (p:=before) (by decide +kernel)).wf hh.inv
  have hs₃:u.M.size=s.M.size:=(size_sem I _ _).trans hs₂
  have keep (v:Nat) (hv:6≤v) (hw:v≤11):rd u.M v=rd r.M v :=
    h₃.keep v (Nat.ne_of_lt (Nat.lt_of_le_of_lt hw (by decide))) (Nat.ne_of_lt (Nat.lt_of_le_of_lt hw (by decide))) (Nat.ne_of_lt (Nat.lt_of_le_of_lt hw (by decide)))
  refine ⟨inv,hs₃,(h₃.keep 24 (by decide) (by decide) (by decide)).trans h₂.trigger,
    h₃.rows,h₃.stop,?_,?_⟩
  · intro hx
    have hh' (v:Nat) (hv:5005≤v) (hw:v≤6072)
        (hne:v≠5073) (hne':v≠5074):rd t.M v=rd s.M v :=
      h₁.keep v (Bounds.above hv) hne hne'
    have hb:=h₂.boot hx
    unfold Boot at hb
    change rd u.M 6=_∧rd u.M 7=_∧rd u.M 8=_∧rd u.M 9=_∧rd u.M 10=_∧rd u.M 11=_
    simp (disch:=decide) only [keep,h₁.shiftReg,hh'] at hb ⊢
    exact hb
  · intro v hv hw hq hs
    exact (h₃.keep v hs.1 hs.2.2.2 hv).trans ((h₂.keep v hv hw hq).trans
      (h₁.keep v hs.1 hs.2.1 hs.2.2.1))
theorem Before.high (h:Before M N small p) (v:Nat) (hv:2560≤v) (hs:Saved v) :
    rd N v=rd M v:=h.keep v (Bounds.above hv) (Bounds.above hv) (.inr (.inl (Nat.lt_of_lt_of_le (by decide) hv))) hs
theorem Before.heap (h:Before M N small p):Same M N :=
  fun v hv => h.high _ (Nat.le_trans (by decide) hv) (by unfold Saved;omega)
theorem Before.config (h:Before M N small p) (he:Settings M):Settings N:=by
  unfold Settings Prepared
  have hf (v:Nat) (hv:12≤v) (hw:v≤17):rd N v=rd M v :=
    h.keep v (Nat.ne_of_lt (Nat.lt_of_le_of_lt hw (by decide))) (Nat.ne_of_lt (Nat.lt_of_le_of_lt hw (by decide))) (.inr (.inl (Nat.lt_of_lt_of_le (by decide) hv))) (by unfold Saved;omega)
  simp (disch:= decide) only [h.size,hf]
  exact he
theorem Before.loaded {B:Nat→Nat→K} (h:Before M N small p) (he:Loaded M B) :
    Loaded N B:=by
  intro i hi j hj
  rw [h.keep _ (by unfold Breg;lia) (by unfold Breg;lia)
    (by unfold Breg;lia) (by unfold Saved Breg;lia)]
  exact he i hi j hj
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateBefore
section SourceSeparateLeaf
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {p a d b h c g n sp:Nat} {small:Bool} {B:Nat→Nat→K}
structure Space (M:Mem) (a d c g n:Nat):Prop extends Region a d c g n where
  upperA : ∀ i < n,a+i*d+32≤2^64
  upperC : ∀ i < n,c+i*g+16≤2^64
  fitsC : ∀ i < n,c+i*g+16≤M.size
structure Resume (M:Mem) (a d c g:Nat) (B:Nat→Nat→K):Prop where
  reg6:rd M 6=toWord a
  reg8:rd M 8=toWord c
  reg9:rd M 9=toWord d
  reg11:rd M 11=toWord g
  settings:Settings M
  loaded:Loaded M B
structure Begin (M:Mem) (p a d b h c g:Nat) (B:Nat→Nat→K):Prop where
  regA:rd M 5005=toWord a
  regB:rd M 5006 + toWord (shift p)=toWord b
  regC:rd M 5007 + toWord (shift p)=toWord c
  regD:rd M 5008=toWord d
  regH:rd M 6072=toWord h
  regG:rd M 6068=toWord g
  low:65536≤b
  high:b+63*h+16≤2^64
  grid:Grid M b h B
def Enter (M:Mem) (p a d c g:Nat) (B:Nat→Nat→K) :=
  if p%5=0 then ∃ b h,Begin M p a d b h c g B else Resume M a d c g B
theorem Before.next (h:Before M N small p) (hf:p%5≠0)
    (he:Resume M a d c g B):Resume N a d c g B :=
  ⟨(h.keep _ (by decide) (by decide) (.inr (.inr hf)) (by unfold Saved;decide)).trans he.reg6,
    (h.keep _ (by decide) (by decide) (.inr (.inr hf)) (by unfold Saved;decide)).trans he.reg8,
    (h.keep _ (by decide) (by decide) (.inr (.inr hf)) (by unfold Saved;decide)).trans he.reg9,
    (h.keep _ (by decide) (by decide) (.inr (.inr hf)) (by unfold Saved;decide)).trans he.reg11,
    h.config he.settings,h.loaded he.loaded⟩
theorem Space.layout (hs:Space M a d c g n) (hh:Header M small p)
    (hb:Before M N small p) (hn:n=height small p) (h₆:rd N 6=toWord a)
    (h₈:rd N 8=toWord c) (h₉:rd N 9=toWord d) (h₁₁:rd N 11=toWord g) :
    Layout N a d c g n :=
  ⟨hb.inv,by rw [hb.size];have:=hh.room;exact Nat.le_trans (by decide) this,h₆,h₈,h₉,h₁₁,by rw [hn];exact hb.count,
    by have:=hs.lowerA;exact Nat.le_trans (by decide) this,hs.upperA,by have:=hs.lowerC;exact Nat.le_trans (by decide) this,hs.upperC,
    by rw [hb.size];exact hs.fitsC,hs.stride,hs.apart⟩
theorem Before.launch (I:Array Word) (hb:Before M s.M small p) (hh:Header M small p)
    (hs:Space M a d c g n) (hn:n=height small p) (he:Enter M p a d c g B) :
    Output s.M (semXIR I worker s).M a d c g n B:=by
  unfold Enter at he
  by_cases hp:p%5=0
  · rw [ite_eq_left hp] at he
    obtain ⟨b,h,he⟩:=he
    obtain ⟨h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩:=hb.boot hp
    have hl:=hs.layout hh hb hn (h₆.trans he.regA) (h₈.trans he.regC)
      (h₉.trans he.regD) (h₁₁.trans he.regG)
    have hv:Grid s.M b h B:=by
      intro i hi j hj
      unfold lane
      rw [hb.heap _ (by have:=he.low;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _))]
      exact he.grid i hi j hj
    apply worker_ok I hl
    rw [hb.start,ite_eq_left hp,ite_eq_right (by decide:(1:Word)≠0)]
    exact ⟨by rw [hn];unfold height;split_ifs <;> decide,
      b,h,h₇.trans he.regB,h₁₀.trans he.regH,by have:=he.low;exact Nat.le_trans (by decide) this,he.high,hv⟩
  · rw [ite_eq_right hp] at he
    have hr:=hb.next hp he
    apply worker_ok I (hs.layout hh hb hn hr.reg6 hr.reg8 hr.reg9 hr.reg11)
    rw [hb.start,ite_eq_right hp,ite_eq_left rfl]
    exact ⟨by rw [hn];unfold height;split_ifs <;> decide,hr.settings,hr.loaded⟩
theorem Output.again (hl:Layout M a d c g n) (ho:Output M N a d c g n B) :
    Resume N (a+n*d) d (c+n*g) g B :=
  ⟨ho.reg6,ho.reg8,(ho.keep _ (by unfold Spare FixedReg cTmp;decide)
    (outside_below (by have:=hl.lowerC;exact Bounds.below this))).trans hl.reg9,
    (ho.keep _ (by unfold Spare FixedReg cTmp;decide)
    (outside_below (by have:=hl.lowerC;exact Bounds.below this))).trans hl.reg11,ho.config,ho.loaded⟩
def Active (v:Nat):Prop:=2560≤v∧v < 65536
structure Issued (M N:Mem) (small:Bool) (p a d c g n:Nat) (B:Nat→Nat→K):Prop where
  inv:Inv N
  size:N.size=M.size
  next:Resume N (a+n*d) d (c+n*g) g B
  stop:rd N 5075=if p=lastPhase small then 1 else 0
  keep : ∀ v,Active v→Saved v→ rd N v=rd M v
  heap:Effect M N a d c g n B
theorem Before.issued (hb:Before M P small p) (hh:Header M small p)
    (hs:Space M a d c g n) (hn:n=height small p) (he:Enter M p a d c g B)
    (ho:Output P N a d c g n B):Issued M N small p a d c g n B:=by
  have hf (v:Nat) (hv:Active v):rd N v=rd P v :=
    ho.heap hv.1 (outside_below (by have:=hs.lowerC;have:=hv.2;lia))
  refine ⟨ho.inv,ho.size.trans hb.size,?_,(hf 5075 (by unfold Active;decide)).trans hb.stop,
    fun v hv he => (hf v hv).trans (hb.high _ hv.1 he),ho.effect.before hb.heap hs.toRegion⟩
  apply ho.again
  unfold Enter at he;split at he
  · rename_i hp
    obtain ⟨b,h,he⟩:=he
    obtain ⟨h₆,_,h₈,h₉,_,h₁₁⟩:=hb.boot hp
    exact hs.layout hh hb hn (h₆.trans he.regA) (h₈.trans he.regC)
      (h₉.trans he.regD) (h₁₁.trans he.regG)
  · rename_i hp
    have hr:=hb.next hp he
    exact hs.layout hh hb hn hr.reg6 hr.reg8 hr.reg9 hr.reg11
def launch (I:Array Word) (s:St):=semXIR I worker (semXIR I before.ir s)
theorem launch_ok (I:Array Word) (hh:Header s.M small p)
    (hs:Space s.M a d c g n) (hn:n=height small p) (he:Enter s.M p a d c g B) :
    Issued s.M (launch I s).M small p a d c g n B:=by
  have hb:=before_ok I hh
  exact hb.issued hh hs hn he (hb.launch I hh hs hn he)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateLeaf
section SourceRHSPass
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
def vital (k:Nat):=2560≤k∧k < 65536 ∧ ¬altered k∧k≠5160
def trunk (k:Nat):=(6≤k∧k < 18)∨(512≤k∧k < 2560)∨vital k∨65536≤k
structure Pass (M N:Mem):Prop where
  inv:Inv N
  size:N.size=M.size
  keep : ∀ k,trunk k→ rd N k=rd M k
theorem Pass.thenP (h:Pass M N) (g:Pass N O):Pass M O :=
  ⟨g.inv,g.size.trans h.size,fun k hk => (g.keep k hk).trans (h.keep k hk)⟩
theorem Pass.same (h:Pass M N):Work.Same M N:=fun k hk => h.keep k (.inr (.inr (.inr hk)))
theorem Pass.regs (h:Pass M N) (g:Regs M):Regs N :=
  ⟨g.adj.move (g.toGood.extend h.inv h.size (W:=fun k => ¬trunk k)
    (fun k _ hn => h.keep k (by exact not_not.mp hn)) (by unfold protectedReg trunk vital altered;intro i;omega)).ok
      (fun k hk => h.keep k (by unfold Adjoint.constReg at hk;unfold trunk vital altered;omega)),
    (h.keep _ (by unfold trunk vital altered;decide)).trans g.grid,
    (h.keep _ (by unfold trunk vital altered;decide)).trans g.three,
    (h.keep _ (by unfold trunk vital altered;decide)).trans g.sixteen,
    (h.keep _ (by unfold trunk vital altered;decide)).trans g.halfBlock,
    (h.keep _ (by unfold trunk vital altered;decide)).trans g.stepR,
    (h.keep _ (by unfold trunk vital altered;decide)).trans g.edge,
    (h.keep _ (by unfold trunk vital altered;decide)).trans g.block,
    (h.keep _ (by unfold trunk vital altered;decide)).trans g.sol,
    (h.keep _ (by unfold trunk vital altered;decide)).trans g.slice,
    (h.keep _ (by unfold trunk vital altered;decide)).trans g.hold⟩
theorem Pass.resume {B:Nat→Nat→K} (h:Pass M N) (hr:Work.Resume M a d c j B) :
    Work.Resume N a d c j B :=
  ⟨(h.keep 6 (by left;decide)).trans hr.reg6,(h.keep 8 (by left;decide)).trans hr.reg8,
    (h.keep 9 (by left;decide)).trans hr.reg9,(h.keep 11 (by left;decide)).trans hr.reg11,
    hr.settings.move h.size (fun v h₁ h₂ => h.keep v (.inl (by lia))),
    hr.loaded.move (fun v h₁ h₂ => h.keep v (.inr (.inl ⟨h₁,h₂⟩)))⟩
def rear:=XIR.seq (.blk [.op .add 5160 5160 3006,.op .eq 5003 5160 5203]) (.ite 5003 z37.ir z4.ir)
def mid:=XIR.seq pre (.ite 5160 z11.ir z4.ir)
theorem passMid (I:Array Word) (h:Regs s.M) (hp:rd s.M 5160≠0) :
    let N:=(semXIR I mid s).M
    Pass s.M N∧rd N 5160=rd s.M 5160∧rd N 6018=0:=by
  let t:=semXIR I pre s
  have hr:2^34≤t.M.size:=by unfold t;rw [size_sem];exact h.room
  have hf (k:Nat) (hk : ¬altered k):rd t.M k=rd s.M k:=by
    unfold altered at hk
    have hh:=h.room
    by_cases hb:XOp.eq.eval (rd s.M 6102) (rd s.M 3006)=0 <;> by_cases hu:rd s.M 6105=0 <;>
      simp (disch:=first | decide | ((try simp only [size_set]);omega)) only [t,pre,initialPhase,semXIR,Op.ir,z10,z8,z9,z11,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hb,hu,ite_true,ite_false]
  have hs:=hf 5160 (by unfold altered;decide)
  have hv:Pass s.M t.M :=
    ⟨inv_sem I (by simp +decide [pre,initialPhase,z10,z8,z9,z11,Op.ir,WF,Prim.dst]) h.inv,size_sem ..,
      fun k hk => hf k (by unfold trunk vital altered at hk;unfold altered;lia)⟩
  rw [mid,semXIR_seq]
  have he:semXIR I (.ite 5160 z11.ir z4.ir) t=semXIR I z11.ir t:=by rw [semXIR,hs,ite_eq_right hp]
  rw [he]
  refine ⟨hv.thenP ⟨inv_sem I (by simp +decide [z11,Op.ir,WF]) hv.inv,size_sem ..,?_⟩,?_,?_⟩
  · intro k hk;exact rd_set_ne (by unfold trunk vital altered at hk;lia)
  · exact (rd_set_ne (by decide:6018≠5160)).trans hs
  · exact rd_set_self (by exact Bounds.below hr:6018 < t.M.size)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSPass
section SourceRHSLink
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
def advance:=XIR.blk [.op .add 5160 5160 3006,.op .eq 5003 5160 5203]
def passN (i:Nat):=if i=1 then 13 else 7
theorem passDec (h:Inv s.M):Pass s.M (decS 200 s).M :=
  ⟨inv_decS h (by decide),size_decS ..,fun k hk => rd_decS (by unfold trunk vital at hk;lia) _⟩
theorem passRear (I:Array Word) (h:Regs s.M) (hs:rd s.M 5160=toWord i) (hi:i < 2) :
    Pass s.M (semXIR I rear s).M∧rd (semXIR I rear s).M 5160=toWord (i+1):=by
  let u:=semXIR I advance s
  have hv:Inv u.M:=inv_sem _ (by simp +decide [advance,WF]) h.inv
  have hu:Pass s.M u.M:=by
    refine ⟨hv,size_sem ..,?_⟩
    intro k hk
    unfold trunk vital altered at hk
    simp (disch:=omega) only [u,advance,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hr:=h.room
  have he:rd u.M 5160=toWord (i+1)∧rd u.M 5003=0:=by
    interval_cases i <;> simp +decide (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hr;decide))) only
      [u,advance,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hs,h.one,h.three]
  have hx:semXIR I rear s=u:=by
    change semXIR I (.seq advance _) s=_
    rw [semXIR_seq,semXIR,he.2,ite_eq_left rfl,nop I _ hv (hu.regs h).room (hu.regs h).zero]
  rw [hx];exact ⟨hu,he.1⟩
theorem follow (I:Array Word) (h:Regs s.M) (hs:rd s.M 5160=toWord (i+1)) (hi:i < 2) :
    let N:=(semXIR I z28.ir s).M
    Pass s.M N∧rd N 5160=toWord (i+1)∧rd N 24=0∧rd N 23=toWord (passN (i+1)):=by
  have hr:=h.room
  refine ⟨⟨inv_sem I (by simp +decide [z28,z26,z27,Op.ir,WF]) h.inv,size_sem ..,?_⟩,?_,?_,?_⟩
  all_goals
    try intro k hk;unfold trunk vital altered at hk
    interval_cases i <;> simp +decide (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [z28,z26,z27,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
        hs,h.one,XOp.eval,ite_true,ite_false,passN]
attribute [local irreducible] semXIR
def halfTick (I:Array Word) (s:St):=decS 200 (semXIR I rear (semXIR I worker s))
def tick (I:Array Word) (s:St):=decS 200 (semXIR I z40.ir s)
theorem linked (I:Array Word) (h:Regs s.M) (ho:rd s.M 6011=1)
    (hs:rd s.M 5160=toWord i) (hi:i < 2) :
    ∃ t:St,Pass s.M t.M∧rd t.M 5160=toWord (i+1)∧rd t.M 24=0 ∧
      rd t.M 23=toWord (passN (i+1))∧tick I (decS 200 (semXIR I rear s))=halfTick I t:=by
  let t:=decS 200 (semXIR I rear s)
  let u:=semXIR I mid t
  obtain ⟨hr,hs'⟩:=passRear I h hs hi
  have ht:Pass s.M t.M:=hr.thenP (passDec hr.inv)
  have hc:rd t.M 5160=toWord (i+1):=(rd_decS (by decide:200≠5160) _).trans hs'
  have hn:rd t.M 5160≠0:=by rw [hc];interval_cases i <;> decide
  obtain ⟨hm,hf,he⟩:=passMid I (ht.regs h) hn
  have hu:Pass s.M u.M:=ht.thenP hm
  obtain ⟨hv,h₁,h₂,h₃⟩:=follow I (hu.regs h) (hf.trans hc) hi
  refine ⟨_,hu.thenP hv,h₁,h₂,h₃,?_⟩
  have h1:rd t.M 6011≠0:=by rw [ht.keep _ (by unfold trunk vital altered;decide),ho];decide
  change tick I t=_
  rw [tick,z40,Op.ir,semXIR,ite_eq_right h1]
  change decS 200 (semXIR I (.seq pre (.seq (.ite 5160 z11.ir z4.ir) (.ite 6018 z25.ir z38.ir))) t)=_
  have hsel:semXIR I (.ite 6018 z25.ir z38.ir) u=semXIR I z38.ir u:=by rw [semXIR,he,ite_eq_left rfl]
  rw [semXIR_seq,semXIR_seq,← semXIR_seq I pre (.ite 5160 z11.ir z4.ir)]
  erw [hsel]
  change decS 200 (semXIR I (.seq (.seq (.ite 5160 z28.ir z36.ir) worker) rear) u)=_
  have hbr:semXIR I (.ite 5160 z28.ir z36.ir) u=semXIR I z28.ir u:=by rw [semXIR,ite_eq_right (mt (hf.symm.trans ·) hn)]
  rw [semXIR_seq,semXIR_seq,hbr]
  rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSLink
section SourceRHSExit
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
def stopped (M:Mem):Word:=if rd M 6102=3 then 0 else 1
def vital0 (k:Nat):=vital k∧k≠6011
structure Close (M N:Mem):Prop where
  regs:Regs N
  active:rd N 6011=stopped M
  sub:rd N 5160=0
  rest : ∀ k,vital0 k→ rd N k=rd M k
  same:Work.Same M N
theorem close (I:Array Word) (h:Regs s.M) (ho:rd s.M 6011=1) (hs:rd s.M 5160=2) :
    Close s.M (decS 200 (semXIR I rear s)).M:=by
  let t:=semXIR I rear s
  have ht:Inv t.M:=inv_sem _ (by simp +decide [rear,z37,z4,z2,Op.ir,WF]) h.inv
  have hr:=h.room
  have hr':rd t.M 6011=stopped s.M∧rd t.M 5160=0 ∧
      ∀ k,k≠6011→k≠5160→k≠5003→k≠6017→ rd t.M k=rd s.M k:=by
    refine ⟨?_,?_,?_⟩
    all_goals
      try intro k hk hu hv hw
      by_cases hm:rd s.M 6102=3 <;>
        simp +decide (disch:= first | decide | ((try simp only [size_set]);omega)) only
          [t,rear,z37,z4,z2,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,
            hs,ho,h.one,h.zero,h.three,show toWord 3=3 by rfl,stopped,hm,XOp.eval,ite_true,ite_false]
  have same (k:Nat) (hk:k≠6011) (hu:k≠5160) (hv:k≠5003):rd t.M k=rd s.M k:=by
    by_cases he:k=6017
    · subst k
      by_cases hm:rd s.M 6102=3 <;>
        simp +decide (disch:= first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hr;decide))) only
          [t,rear,z37,z4,z2,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,
            hs,ho,h.one,h.zero,h.three,show toWord 3=3 by rfl,hm,XOp.eval,ite_true,ite_false]
      exact BitVec.xor_zero
    exact hr'.2.2 k hk hu hv he
  have hfr (k:Nat) (hk:vital0 k∨65536≤k):rd (decS 200 t).M k=rd s.M k:=by
    unfold vital0 vital altered at hk
    exact (rd_decS (by lia) _).trans (same k (by lia) (by lia) (by lia))
  have hgood:=h.toGood.extend (inv_decS (s:=t) ht (by decide:4≤200))
    ((size_decS ..).trans (size_sem ..)) (W:=fun k => ¬vital0 k)
    (fun k _ hv => hfr k (.inl (not_not.mp hv))) (by unfold protectedReg vital0 vital altered;intro;omega)
  have h₁:=h.adj.via hgood (by unfold Adjoint.constReg vital0 vital altered;intro;omega)
  refine ⟨⟨h₁,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,(rd_decS (by decide:200≠6011) _).trans hr'.1,
      (rd_decS (by decide:200≠5160) _).trans hr'.2.1,fun k hk => hfr k (.inl hk),fun k hk => hfr k (.inr hk)⟩
  all_goals rw [hfr _ (by unfold vital0 vital altered;decide)]
  all_goals first | exact h.grid | exact h.three | exact h.sixteen | exact h.halfBlock | exact h.stepR | exact h.edge | exact h.block | exact h.sol | exact h.slice | exact h.hold
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSExit
section SourceRHSSlice
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Work
variable {B:Nat→Nat→K}
structure Place (a c:Nat):Prop where
  lo:65536≤a
  hi:a+32*32768≤7200000000
  dst:7200000000≤c
  cap:c+32*48≤2^34
theorem Place.region (h:Place a c):Region a 32768 c 48 32:=by
  obtain ⟨h₁,h₂,h₃,h₄⟩:=h
  exact ⟨h₁,Nat.le_trans (by decide) h₃,by decide,fun i hi j hj => .inl (by lia)⟩
theorem Place.layout (h:Place a c) (hr:Regs M) (hn:i+n≤32)
    (h₁:rd M 6=toWord (a+i*32768)) (h₂:rd M 8=toWord (c+i*48))
    (h₃:rd M 9=toWord 32768) (h₄:rd M 11=toWord 48)
    (h₅:rd M 23=toWord n):Layout M (a+i*32768) 32768 (c+i*48) 48 n:=by
  obtain ⟨hx,hy,hz,hw⟩:=h
  have hh:=hr.room
  exact ⟨hr.inv,Nat.le_trans (by decide) hh,h₁,h₂,h₃,h₄,h₅,Nat.le_trans (by decide) (Bounds.step hx),fun u hu => by lia,Nat.le_trans (by decide) (Bounds.step hz),
    fun u hu => by lia,fun u hu => by lia,by decide,fun u hu v hv => .inl (by lia)⟩
def holds (k:Nat):=2560≤k∧k < 65536
structure Cont (M N:Mem):Prop where
  regs:Regs N
  first : ∀ k,vital k→ rd N k=rd M k
theorem cont (h:Regs M) (hf:Output M N a 32768 c 48 n B) (hc:65536≤c) :
    Cont M N∧rd N 5160=rd M 5160:=by
  have hk (k) (hl:2560≤k) (hu:k < 65536):=hf.heap (v:=k) hl (outside_below (Nat.lt_of_lt_of_le hu hc))
  have hg:=h.toGood.extend hf.inv hf.size (W:=fun k => ¬holds k)
    (fun k _ hn => hk k (not_not.mp hn).1 (not_not.mp hn).2) (by unfold protectedReg holds;intro;omega)
  have h₁:=h.adj.via hg (by unfold Adjoint.constReg holds;intro;omega)
  refine ⟨⟨⟨h₁,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,fun k hv => hk k hv.1 hv.2.1⟩,
    hk _ (by decide) (by decide)⟩
  all_goals rw [hk _ (by decide) (by decide)]
  all_goals first | exact h.grid | exact h.three | exact h.sixteen | exact h.halfBlock | exact h.stepR | exact h.edge | exact h.block | exact h.sol | exact h.slice | exact h.hold
theorem Cont.trans (h:Cont M N) (hf:Pass N O):Cont M O :=
  ⟨hf.regs h.regs,fun k hv => (hf.keep k (.inr (.inr (.inl hv)))).trans (h.first k hv)⟩
theorem Cont.join (h:Cont M N) (hf:Cont N O):Cont M O :=
  ⟨hf.regs,fun k hv => (hf.first k hv).trans (h.first k hv)⟩
theorem Cont.active (h:Cont M N) (ho:rd M 6011=1):rd N 6011=1 :=
  (h.first _ (by unfold vital altered;decide)).trans ho
theorem Cont.same (h:Cont M N):stopped N=stopped M:=by
  unfold stopped;rw [h.first _ (by unfold vital altered;decide)]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSSlice
section SourceRHSIssue
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Work
variable {B:Nat→Nat→K}
attribute [local irreducible] semXIR tick
structure Begins (M:Mem) (a b c:Nat):Prop where
  regs:Regs M
  act:rd M 6011=1
  initialPhase:rd M 5160=0
  r6:rd M 6=toWord a
  r7:rd M 7=toWord b
  r8:rd M 8=toWord c
  r9:rd M 9=toWord 32768
  r10:rd M 10=toWord 48
  r11:rd M 11=toWord 48
  r23:rd M 23=toWord 12
  r24:rd M 24=1
structure Finished (M N:Mem) (a c:Nat) (B:Nat→Nat→K):Prop where
  regs:Regs N
  sub:rd N 5160=0
  on:rd N 6011=stopped M
  keep : ∀ k,vital0 k→ rd N k=rd M k
  done:Effect M N a 32768 c 48 32 B
def run3 (I:Array Word) (s:St):=tick I (tick I (halfTick I s))
theorem issue (I:Array Word) (h:Begins s.M a b c) (hp:Place a c) (hb:2560≤b)
    (hu:b + 63*48+16≤2^64) (hg:Grid s.M b 48 B) :
    Finished s.M (run3 I s).M a c B:=by
  let t:=semXIR I worker s
  have hc:=hp.region.lowerC
  have h₀:=hp.layout h.regs (i:=0) (by decide:0+12≤32) h.r6 h.r8 h.r9 h.r11 h.r23
  have ht:Output s.M t.M a 32768 c 48 12 B :=
    (worker_first I h₀ (by decide) (b:=b) (h:=48) ⟨h.r7,h.r10,hb,hu,hg⟩ (by rw [h.r24];decide)).1
  obtain ⟨ht',hts⟩:=cont h.regs ht hc
  obtain ⟨u,fu,us,u24,u23,ue⟩:=linked (s:=t) I ht'.regs (ht'.active h.act)
    (i:=0) (hts.trans h.initialPhase) (by decide)
  have htu:=ht'.trans fu
  have hu':=fu.resume (Output.again h₀ ht)
  have h₁:=hp.layout htu.regs (i:=12) (by decide:12+13≤32) hu'.reg6 hu'.reg8 hu'.reg9 hu'.reg11 u23
  let v:=semXIR I worker u
  have hv:Output u.M v.M (a+12*32768) 32768 (c+12*48) 48 13 B :=
    worker_ok I h₁ (by rw [ite_eq_left u24];exact ⟨by decide,hu'.settings,hu'.loaded⟩)
  obtain ⟨hv',hvs⟩:=cont htu.regs hv (Bounds.step hc)
  have htv:=htu.join hv'
  obtain ⟨w,fw,ws,w24,w23,we⟩:=linked (s:=v) I htv.regs (htv.active h.act)
    (i:=1) (hvs.trans us) (by decide)
  have htw:=htv.trans fw
  have hw:=fw.resume (Output.again h₁ hv)
  have h₂:=hp.layout htw.regs (i:=25) (by decide:25+7≤32)
    (hw.reg6.trans (congrArg toWord (by lia))) (hw.reg8.trans (congrArg toWord (by lia)))
    hw.reg9 hw.reg11 w23
  let z:=semXIR I worker w
  have hz:Output w.M z.M (a+25*32768) 32768 (c+25*48) 48 7 B :=
    worker_ok I h₂ (by rw [ite_eq_left w24];exact ⟨by decide,hw.settings,hw.loaded⟩)
  obtain ⟨hz',hzs⟩:=cont htw.regs hz (Bounds.step hc)
  have htz:=htw.join hz'
  have finished:=close (s:=z) I htz.regs (htz.active h.act) (hzs.trans ws)
  have ef:=strip32 hp.region (ht.effect.transfer fu.same hc)
    (hv.effect.transfer fw.same (Bounds.step hc)) hz.effect
  have e1:tick I (halfTick I s)=halfTick I u:=ue
  have e2:tick I (halfTick I u)=halfTick I w:=we
  rw [run3,e1,e2]
  exact ⟨finished.regs,finished.sub,finished.active.trans htz.same,
    fun k hk => (finished.rest k hk).trans (htz.first k hk.1),ef.transfer finished.same hc⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSIssue
section SourceSeparateAfter
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {p a d c g n sp:Nat} {small:Bool} {B:Nat→Nat→K}
def Retained (M N:Mem):Prop := ∀ v,6≤v→v < 2560→ rd N v=rd M v
theorem Resume.keep (hr:Resume M a d c g B) (hk:Retained M N) (hz:N.size=M.size) :
    Resume N a d c g B:=by
  refine ⟨(hk _ (by decide) (by decide)).trans hr.reg6,
    (hk _ (by decide) (by decide)).trans hr.reg8,(hk _ (by decide) (by decide)).trans hr.reg9,
    (hk _ (by decide) (by decide)).trans hr.reg11,?_,?_⟩
  · unfold Settings Prepared
    unfold Retained at hk
    simp (disch:= decide) only [hz,hk]
    exact hr.settings
  · intro i hi j hj
    rw [hk _ (by unfold Breg;exact Bounds.offset (by decide)) (by unfold Breg;lia)]
    exact hr.loaded i hi j hj
structure Ended (M N:Mem) (sp p:Nat) (last:Prop) [Decidable last]:Prop where
  low:Retained M N
  high:Same M N
  keep : ∀ v,Active v→v≠5003→v≠5004→v≠5013→v≠6012→v≠5000 →
    v≠sp+8→ rd N v=rd M v
  branch:if last then
      if rd M 5000=rd M 5001 then rd N 6012=0∧rd N 5000=rd M 5000
      else rd N 6012=rd M 6012∧rd N 5000=rd M 5000 - 12
    else rd N 5000=rd M 5000∧rd N 6012=rd M 6012∧rd N (sp+8)=toWord (p+1)
theorem Issued.end_ok (I:Array Word) (hh:Header M small p)
    (ho:Issued M s.M small p a d c g n B) (hsp:rd M 5000=toWord sp)
    (hs:6400≤sp) (ht:sp+8 < 65536) :
    Ended s.M (semXIR I finish.ir s).M sp p (p=lastPhase small):=by
  have h:65536≤s.M.size:=by rw [ho.size];exact hh.room
  by_cases he:p=lastPhase small
  · have h12:=(ho.keep 5212 (by unfold Active;decide) (by unfold Saved;decide)).trans hh.twelve
    obtain ⟨hk,hm⟩:=finish_ok (s:=s) I h h12 (by rw [ho.stop,ite_eq_left he];decide)
    refine ⟨fun v hv hw => hk _ (Nat.ne_of_lt (Nat.lt_trans hw (by decide))) (Nat.ne_of_lt (Nat.lt_trans hw (by decide))) (Nat.ne_of_lt (Nat.lt_trans hw (by decide))),
      fun v hv => hk _ (Bounds.above hv) (Bounds.above hv) (Bounds.above hv),
      fun v _ ha _ _ hb hc _ => hk v ha hb hc,?_⟩
    rw [ite_eq_left he];exact hm
  · have h1:=(ho.keep 3006 (by unfold Active;decide) (by unfold Saved;decide)).trans hh.one
    have h8:=(ho.keep 5208 (by unfold Active;decide) (by unfold Saved;decide)).trans hh.eight
    have h5:=(ho.keep 5000 (by unfold Active;decide) (by unfold Saved;decide)).trans hsp
    have h13:=(ho.keep 5013 (by unfold Active;decide) (by unfold Saved;decide)).trans hh.count
    obtain ⟨hk,hw,_⟩:=more_ok (s:=s) I ho.inv h h1 h8
      (by rw [ho.stop,ite_eq_right he]) h5 hs ht h13
    refine ⟨fun v hv hw => hk v (by unfold cTmp;exact Bounds.above hv) (Nat.ne_of_lt (Nat.lt_trans hw (by decide))) (Nat.ne_of_lt (Nat.lt_trans hw (by decide))) (by lia),
      fun v hv => hk v (by unfold cTmp;exact Bounds.above hv) (Bounds.above hv) (Bounds.above hv) (Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hv)),
      fun v hv _ ha hb _ _ hc => hk v (by unfold Active at hv;unfold cTmp;exact Bounds.above hv.1) hb ha hc,?_⟩
    rw [ite_eq_right he]
    exact ⟨hk _ (by decide) (by decide) (by decide) (Bounds.apart (Bounds.step hs)),
      hk _ (by decide) (by decide) (by decide) (Bounds.apart (Bounds.step hs)),hw⟩
def Stable (sp v:Nat):Prop:=Active v∧Saved v∧v≠5004∧v≠5013∧v≠6012 ∧
    v≠5000∧v≠sp+8
structure Completed (M N:Mem) (small:Bool) (sp p a d c g n:Nat) (B:Nat→Nat→K):Prop where
  inv:Inv N
  size:N.size=M.size
  next:Resume N (a+n*d) d (c+n*g) g B
  keep : ∀ v,Stable sp v→ rd N v=rd M v
  branch:if p=lastPhase small then
      if rd M 5000=rd M 5001 then rd N 6012=0∧rd N 5000=rd M 5000
      else rd N 6012=rd M 6012∧rd N 5000=rd M 5000 - 12
    else rd N 5000=rd M 5000∧rd N 6012=rd M 6012∧rd N (sp+8)=toWord (p+1)
  heap:Effect M N a d c g n B
theorem Issued.completed (I:Array Word) (hh:Header M small p)
    (ho:Issued M s.M small p a d c g n B) (hc:65536≤c) (hsp:rd M 5000=toWord sp)
    (hs:6400≤sp) (ht:sp+8 < 65536) :
    Completed M (semXIR I finish.ir s).M small sp p a d c g n B:=by
  have he:=ho.end_ok I hh hsp hs ht
  have inv:=inv_sem I (P:=finish.ir) (s:=s) (Op.valid (p:=finish) (by decide +kernel)).wf ho.inv
  have hz:=size_sem I finish.ir s
  refine ⟨inv,hz.trans ho.size,ho.next.keep he.low hz,?_,?_,ho.heap.transfer he.high hc⟩
  · intro v hv
    obtain ⟨ha,hb,h1,h2,h3,h4,h5⟩:=hv
    exact (he.keep v ha hb.1 h1 h2 h3 h4 h5).trans (ho.keep v ha hb)
  · have hb:=he.branch
    rw [ho.keep 5000 (by unfold Active;decide) (by unfold Saved;decide),
      ho.keep 5001 (by unfold Active;decide) (by unfold Saved;decide),
      ho.keep 6012 (by unfold Active;decide) (by unfold Saved;decide)] at hb
    exact hb
attribute [local irreducible] semXIR worker launch
theorem leaf_ok (I:Array Word) (hh:Header s.M small p)
    (hs:Space s.M a d c g n) (hn:n=height small p) (he:Enter s.M p a d c g B)
    (hsp:rd s.M 5000=toWord sp) (hb:6400≤sp) (ht:sp+8 < 65536) :
    Completed s.M (semXIR I z40.ir s).M small sp p a d c g n B:=by
  rw [cut_leaf]
  have ho:=launch_ok I hh hs hn he
  have h:=Issued.completed (s:=launch I s) I hh ho hs.lowerC hsp hb ht
  unfold launch at h
  exact h
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateAfter
section SourceSeparatePull
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp v p:Nat} {xs:List Nat}
def slot (v:Nat):Prop:=5005≤v∧v≤6072
def fetchStep (v:Nat):XIR := .seq (.load v 5004) (.blk [.op .add 5004 5004 3006])
def fetch (I:Array Word):List Nat→St→St
  | [],s => s
  | v::xs,s => fetch I xs (semXIR I (fetchStep v) s)
structure Ptr (M:Mem) (p:Nat):Prop where
  inv:Inv M
  room:65536≤M.size
  one:rd M 3006=1
  ptr:rd M 5004=toWord p
  base:6400≤p
theorem step (I:Array Word) (h:Ptr s.M p) (hp:p < 65536) (hv:slot v) :
    let t:=semXIR I (fetchStep v) s
    Ptr t.M (p+1)∧t.M.size=s.M.size∧rd t.M v=rd s.M p ∧
      ∀ u,u≠v→u≠5004→ rd t.M u=rd s.M u:=by
  have hroom:=h.room
  have hsize:=size_sem I (fetchStep v) s
  have hinv:=inv_sem I (P:=fetchStep v) (s:=s)
    (by unfold slot at hv;simp [fetchStep,WF,Prim.dst];exact Nat.le_trans (by decide) hv.1) h.inv
  unfold slot at hv
  refine ⟨⟨hinv,by rw [hsize];exact h.room,?_,?_,by have:=h.base;exact Bounds.step this⟩,
    hsize,?_,fun u hu hu' => ?_⟩ <;>
    simp (disch:= first | decide | ((try simp only [size_set]);omega))
      only [fetchStep,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,h.one,h.ptr,
        rd_set_ne,rd_set_self,toNat_toWord (by exact Nat.lt_trans hp (by decide):p < 2^64)]
  exact toWord_add _ _
structure Fetched (M N:Mem) (p:Nat) (xs:List Nat):Prop where
  ptr:Ptr N (p+xs.length)
  size:N.size=M.size
  values : ∀ i (hi:i < xs.length),rd N xs[i]=rd M (p+i)
  keep : ∀ v,v∉xs→v≠5004→ rd N v=rd M v
theorem pairBlk (I:Array Word) (a b:Prim) (s:St) :
    semXIR I (.blk [a,b]) s=semXIR I (.blk [b]) (semXIR I (.blk [a]) s):=rfl
attribute [local irreducible] semXIR
theorem fetch_ok (I:Array Word) (h:Ptr s.M p) (hp:p+xs.length≤65536)
    (hx : ∀ v∈xs,slot v) (hu:xs.Nodup) :
    Fetched s.M (fetch I xs s).M p xs:=by
  induction xs generalizing s p with
  | nil =>
    exact ⟨h,rfl,fun i hi => absurd hi (Nat.not_lt_zero i),fun _ _ _ => rfl⟩
  | cons v xs ih =>
    have hv:=hx v List.mem_cons_self
    simp only [List.length_cons] at hp
    simp only [List.nodup_cons] at hu
    let r:=semXIR I (fetchStep v) s
    obtain ⟨hr,hsize,hv',hk⟩:=step (s:=s) I h (by lia) hv
    have hh:=ih (s:=r) (p:=p+1) hr (by lia)
      (fun u hu => hx u (List.mem_cons_of_mem _ hu)) hu.2
    rw [fetch]
    refine ⟨by rw [List.length_cons,show p+(xs.length+1)=p+1+xs.length by lia];exact hh.ptr,
      hh.size.trans hsize,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact (hh.keep v hu.1 (by unfold slot at hv;exact Bounds.above hv.1)).trans hv'
      | succ i =>
        have hi':i < xs.length:=by simpa using hi
        rw [List.getElem_cons_succ,hh.values i hi',show p+(i+1)=p+1+i by lia]
        have hb:=h.base
        exact hk _ (by unfold slot at hv;lia) (by lia)
    · intro u hu hne
      simp only [List.mem_cons,not_or] at hu
      exact (hh.keep u hu.2 hne).trans (hk u hu.1 hne)
def cells:List Nat:=[5005,5006,5007,5008,6072,6068,5011,5012,5013,5070,5071]
theorem fetch_cells (I:Array Word) (h:Ptr s.M sp) (hp:sp+11≤65536) :
    Fetched s.M (fetch I cells s).M sp cells :=
  fetch_ok I h hp (by simp [cells,slot]) (by decide)
def startDispatch:Op := .seq (.block [.op .eq 5003 6012 3006])
  (.seq (.branch 5003 z0 z1) (.block [.op .xor 5004 5000 3015]))
def checkedBranch:Op := .seq (.block [.op .ltu 5003 5264 5011]) (.branch 5003 z27 z40)
theorem dispatch_eq (I:Array Word) (s:St) :
    semXIR I dispatch.ir s=semXIR I checkedBranch.ir (fetch I cells (semXIR I startDispatch.ir s)):=by
  unfold dispatch checkedBranch startDispatch
  generalize z0 = a, z1 = b, z27 = c, z40 = d
  have seq (p q:Op) (u:St) :
      semXIR I (Op.seq p q).ir u=semXIR I q.ir (semXIR I p.ir u):=by
    rw [Op.ir,semXIR_seq]
  have stepEq (v:Nat) (u:St) :
      semXIR I (fetchStep v) u=semXIR I (Op.block [.op .add 5004 5004 3006]).ir
        (semXIR I (Op.load v 5004).ir u):=by
    simp only [fetchStep,Op.ir,semXIR_seq]
  have pair (x y:Prim) (u:St) :
      semXIR I (Op.block [x,y]).ir u=semXIR I (Op.block [y]).ir (semXIR I (Op.block [x]).ir u):=by
    simp only [Op.ir,pairBlk]
  simp only [cells,seq,fetch,stepEq,pair]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparatePull
section SourceSeparateJump
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp v p:Nat} {xs:List Nat}
def testSize:XIR := .blk [.op .ltu 5003 5264 5011]
def select (I:Array Word) (s:St):=semXIR I testSize (fetch I cells (semXIR I startDispatch.ir s))
structure Stack (M:Mem) (sp:Nat):Prop where
  inv:Inv M
  room:65536≤M.size
  one:rd M 3006=1
  zero:rd M 3015=0
  size64:rd M 5264=64
  active:rd M 6012=2
  ptr:rd M 5000=toWord sp
  base:6400≤sp
  upper:sp+11≤65536
theorem start_ok (I:Array Word) (hs:Stack s.M sp) :
    let t:=semXIR I startDispatch.ir s
    Ptr t.M sp∧t.M.size=s.M.size ∧ ∀ v,v≠5003→v≠5004→ rd t.M v=rd s.M v:=by
  have hz:=size_sem I startDispatch.ir s
  have hi:=inv_sem I (P:=startDispatch.ir) (s:=s) (Op.valid (p:=startDispatch)
    (by decide +kernel)).wf hs.inv
  have h:=hs.room
  have hne:(2:Word)≠1:=by decide
  refine ⟨⟨hi,by rw [hz];exact h,?_,?_,hs.base⟩,hz,fun v hv hv' => ?_⟩ <;>
    simp (disch:= first | decide | ((try simp only [size_set]);omega))
      only [startDispatch,z1,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
         XOp.eval,rd_set_self,rd_set_ne,hs.active,hs.one,hs.ptr,hs.zero,
         ite_eq_right hne,ite_true,word_xor_zero] <;>
    by_cases he:v=6017
  · subst v
    simp (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ h;decide)))
      only [rd_set_self,rd_set_ne]
  · rw [rd_set_ne (Ne.symm he),rd_set_ne (Ne.symm hv)]
def SafeReg (v:Nat):=v≠5003∧v≠5004∧v∉cells
structure Selected (M N:Mem) (sp:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  branch:rd N 5003=if (64:Word) < rd M (sp+6) then 1 else 0
  values : ∀ i (hi:i < cells.length),rd N cells[i]=rd M (sp+i)
  keep : ∀ v,SafeReg v→ rd N v=rd M v
theorem test_ok (I:Array Word) (s:St) (h:5003 < s.M.size) :
    rd (semXIR I testSize s).M 5003=XOp.ltu.eval (rd s.M 5264) (rd s.M 5011) ∧
    ∀ i,5003≠i→ rd (semXIR I testSize s).M i=rd s.M i :=
  ⟨rd_set_self h,fun _ hne => rd_set_ne hne⟩
attribute [local irreducible] semXIR fetch
theorem select_ok (I:Array Word) (hs:Stack s.M sp) :
    Selected s.M (select I s).M sp:=by
  let t:=semXIR I startDispatch.ir s
  let u:=fetch I cells t
  obtain ⟨hp,hz,hk⟩:=start_ok I hs
  have hf:Fetched t.M u.M sp cells:=fetch_cells I hp hs.upper
  have hv (i:Nat) (hi:i < cells.length):rd u.M cells[i]=rd s.M (sp+i) :=
    (hf.values i hi).trans (hk _ (by have:=hs.base;lia) (by have:=hs.base;lia))
  have hsize:5003 < u.M.size:=by have:=hf.ptr.room;exact Bounds.below this
  have hq:rd u.M 5264=64:=(hf.keep _ (by decide) (by decide)).trans
    ((hk _ (by decide) (by decide)).trans hs.size64)
  have hn:rd u.M 5011=rd s.M (sp+6):=hv 6 (by decide)
  have hi:=inv_sem I (s:=u) (P:=testSize) (by simp [testSize,WF,Prim.dst]) hf.ptr.inv
  have ht:=test_ok I u hsize
  unfold select
  refine ⟨hi,(size_sem I testSize u).trans (hf.size.trans hz),?_,?_,?_⟩
  · exact ht.1.trans (by rw [hq,hn];rfl)
  · intro i hh
    have hne:5003≠cells[i]:=by
      have h : ∀ v∈cells,5003≠v:=by simp [cells]
      exact h _ (List.getElem_mem hh)
    exact (ht.2 _ hne).trans (hv i hh)
  · intro v h
    exact (ht.2 _ h.1.symm).trans ((hf.keep v h.2.2 h.2.1).trans (hk _ h.1 h.2.1))
theorem Selected.low (he:Selected M N sp):Retained M N:=by
  intro v hv hw
  exact he.keep v (by simp only [SafeReg,cells,List.mem_cons,List.not_mem_nil,or_false];omega)
theorem Selected.high (he:Selected M N sp) (v:Nat) (hv:6400≤v) :
    rd N v=rd M v:=he.keep v (by simp only [SafeReg,cells,List.mem_cons,List.not_mem_nil,or_false];omega)
theorem Selected.read (he:Selected M N sp) :
    rd N 5005=rd M sp∧rd N 5006=rd M (sp+1)∧rd N 5007=rd M (sp+2) ∧
    rd N 5008=rd M (sp+3)∧rd N 6072=rd M (sp+4)∧rd N 6068=rd M (sp+5) ∧
    rd N 5011=rd M (sp+6)∧rd N 5012=rd M (sp+7)∧rd N 5013=rd M (sp+8) ∧
    rd N 5070=rd M (sp+9)∧rd N 5071=rd M (sp+10) :=
  ⟨he.values 0 (by decide),he.values 1 (by decide),he.values 2 (by decide),
    he.values 3 (by decide),he.values 4 (by decide),he.values 5 (by decide),
    he.values 6 (by decide),he.values 7 (by decide),he.values 8 (by decide),
    he.values 9 (by decide),he.values 10 (by decide)⟩
theorem dispatch_step (I:Array Word) (hs:Stack s.M sp) :
    semXIR I dispatch.ir s =
      if (64:Word) < rd s.M (sp+6) then semXIR I z27.ir (select I s)
      else semXIR I z40.ir (select I s):=by
  rw [dispatch_eq,checkedBranch,Op.ir,Op.ir,Op.ir,semXIR_seq,semXIR_ite]
  change (if rd (select I s).M 5003=0 then _ else _)=_
  rw [(select_ok I hs).branch]
  split <;> simp [select,testSize]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateJump
section SourceSeparateStack
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {p a d c g n sp:Nat} {small:Bool} {B:Nat→Nat→K}
structure Controls (M:Mem) (sp:Nat):Prop extends Stack M sp where
  two:rd M 5202=2
  five:rd M 5205=5
  eight:rd M 5208=8
  nine:rd M 5209=9
  twelve:rd M 5212=12
def kind (small:Bool):Word:=if small then 0 else 64
structure AtLeaf (M:Mem) (sp:Nat) (small:Bool) (p:Nat):Prop extends Controls M sp where
  mode:rd M (sp+6)=kind small
  count:rd M (sp+8)=toWord p
  max:p < 10
structure Args (M:Mem) (sp a d b h c g:Nat):Prop where
  regA:rd M sp=toWord a
  regB:rd M (sp+1)=toWord b
  regC:rd M (sp+2)=toWord c
  regD:rd M (sp+3)=toWord d
  regH:rd M (sp+4)=toWord h
  regG:rd M (sp+5)=toWord g
structure BootStack (M:Mem) (sp p a d b h c g:Nat) (B:Nat→Nat→K):Prop where
  regA:rd M sp=toWord a
  regB:rd M (sp+1) + toWord (shift p)=toWord b
  regC:rd M (sp+2) + toWord (shift p)=toWord c
  regD:rd M (sp+3)=toWord d
  regH:rd M (sp+4)=toWord h
  regG:rd M (sp+5)=toWord g
  low:65536≤b
  high:b+63*h+16≤2^64
  grid:Grid M b h B
def AtEntry (M:Mem) (sp p a d c g:Nat) (B:Nat→Nat→K) :=
  if p%5=0 then ∃ b h,BootStack M sp p a d b h c g B else Resume M a d c g B
theorem Selected.header (hs:Selected M N sp) (hh:AtLeaf M sp small p) :
    Header N small p:=by
  obtain ⟨_,_,_,_,_,_,hm,_,hc,_,_⟩:=hs.read
  refine ⟨hs.inv,by rw [hs.size];exact hh.room,?_,?_,?_,?_,?_,?_,?_,?_,hc.trans hh.count,hh.max⟩
  · exact (hs.keep _ (by unfold SafeReg;decide)).trans hh.zero
  · exact (hs.keep _ (by unfold SafeReg;decide)).trans hh.one
  · exact (hs.keep _ (by unfold SafeReg;decide)).trans hh.two
  · exact (hs.keep _ (by unfold SafeReg;decide)).trans hh.five
  · exact (hs.keep _ (by unfold SafeReg;decide)).trans hh.eight
  · exact (hs.keep _ (by unfold SafeReg;decide)).trans hh.nine
  · exact (hs.keep _ (by unfold SafeReg;decide)).trans hh.twelve
  · rw [hm,hh.mode];cases small <;> decide
theorem Selected.enter (hs:Selected M N sp) (he:AtEntry M sp p a d c g B) :
    Enter N p a d c g B:=by
  unfold AtEntry at he
  unfold Enter
  split at he
  · rename_i hx
    rw [ite_eq_left hx]
    obtain ⟨b,h,hb⟩:=he
    obtain ⟨ha,hb',hc,hd,hh,hg,_⟩:=hs.read
    refine ⟨b,h,ha.trans hb.regA,by rw [hb'];exact hb.regB,by rw [hc];exact hb.regC,
      hd.trans hb.regD,hh.trans hb.regH,hg.trans hb.regG,hb.low,hb.high,?_⟩
    intro i hi j hj
    unfold lane
    rw [hs.high _ (by have:=hb.low;lia)]
    exact hb.grid i hi j hj
  · rename_i hx
    rw [ite_eq_right hx]
    exact he.keep hs.low hs.size
theorem Space.transfer (h:Space M a d c g n) (hz:N.size=M.size):Space N a d c g n :=
  ⟨h.toRegion,h.upperA,h.upperC,by rw [hz];exact h.fitsC⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateStack
section SourceSeparateRun
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {p a d c g n sp:Nat} {small:Bool} {B:Nat→Nat→K}
def Protected (sp v:Nat):=Stable sp v∧SafeReg v
structure Ran (M N:Mem) (small:Bool) (sp p a d c g n:Nat) (B:Nat→Nat→K):Prop where
  inv:Inv N
  size:N.size=M.size
  next:Resume N (a+n*d) d (c+n*g) g B
  keep : ∀ v,Protected sp v→ rd N v=rd M v
  branch:if p=lastPhase small then
      if rd M 5000=rd M 5001 then rd N 6012=0∧rd N 5000=rd M 5000
      else rd N 6012=rd M 6012∧rd N 5000=rd M 5000 - 12
    else rd N 5000=rd M 5000∧rd N 6012=rd M 6012∧rd N (sp+8)=toWord (p+1)
  heap:Effect M N a d c g n B
theorem Completed.back (hc:Completed P N small sp p a d c g n B) (hs:Selected M P sp)
    (hr:Region a d c g n):Ran M N small sp p a d c g n B:=by
  refine ⟨hc.inv,hc.size.trans hs.size,hc.next,
    fun v hv => (hc.keep _ hv.1).trans (hs.keep _ hv.2),?_,
    hc.heap.before (fun v hv => hs.high _ (Nat.le_trans (by decide) hv)) hr⟩
  have h:=hc.branch
  rw [hs.keep 5000 (by unfold SafeReg;decide),hs.keep 5001 (by unfold SafeReg;decide),
    hs.keep 6012 (by unfold SafeReg;decide)] at h
  exact h
attribute [local irreducible] semXIR dispatch z40 select
theorem leaf_dispatch (I:Array Word) (hh:AtLeaf s.M sp small p)
    (hs:Space s.M a d c g n) (hn:n=height small p) (he:AtEntry s.M sp p a d c g B) :
    Ran s.M (semXIR I dispatch.ir s).M small sp p a d c g n B:=by
  have hx : ¬ (64:Word) < rd s.M (sp+6):=by rw [hh.mode];cases small <;> decide
  rw [dispatch_step I hh.toStack,ite_eq_right hx]
  have hf:=select_ok I hh.toStack
  have hsp:=(hf.keep _ (by unfold SafeReg;decide)).trans hh.ptr
  have h:=leaf_ok (s:=select I s) I (hf.header hh) (hs.transfer hf.size)
    hn (hf.enter he) hsp hh.base (by have:=hh.upper;lia)
  exact h.back hf hs.toRegion
theorem Ran.stack (hr:Ran M N small sp p a d c g n B)
    (v:Nat) (hv:6400≤v) (hw:v < 65536) (hx:v≠sp+8) :
    rd N v=rd M v:=by
  apply hr.keep
  simp only [Protected,Stable,SafeReg,Active,Saved,cells,List.mem_cons,List.not_mem_nil,or_false]
  omega
theorem Ran.continueAt (hr:Ran M N small sp p a d c g n B)
    {p₀:Nat} (hh:AtLeaf M sp small p₀) (hp:p < lastPhase small):AtLeaf N sp small (p+1):=by
  have hb:=hr.branch
  rw [ite_eq_right hp.ne] at hb
  have hlo:=hh.base
  have hhi:=hh.upper
  have keep (v:Nat) (hl:2560≤v) (hu:v≤6399) (h:v≠5000)
      (ha:v≠6012) (hs:Saved v) (he:SafeReg v):rd N v=rd M v :=
    hr.keep v ⟨⟨⟨hl,Nat.lt_of_le_of_lt hu (by decide)⟩,hs,he.2.1,by
      intro h';subst v;exact he.2.2 (by decide),ha,h,by lia⟩,he⟩
  refine ⟨⟨⟨hr.inv,by rw [hr.size];exact hh.room,?_,?_,?_,hb.2.1.trans hh.active,
    hb.1.trans hh.ptr,hlo,hhi⟩,?_,?_,?_,?_,?_⟩,
    (hr.stack _ (Bounds.step hlo) (by lia) (by lia)).trans hh.mode,hb.2.2,?_⟩
  all_goals try simp (disch:= first | decide | (unfold Saved;decide) | (unfold SafeReg;decide))
    only [keep,hh.one,hh.zero,hh.size64,hh.two,hh.five,hh.eight,hh.nine,hh.twelve]
  unfold lastPhase at hp
  split at hp <;> lia
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateRun
section SourceSeparateTick
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {p a d c g n sp:Nat} {small:Bool} {B:Nat→Nat→K}
theorem fixed_dispatch:Solve.z45=dispatch:=rfl
def turn (I:Array Word) (s:St):=decS 200 (semXIR I Solve.z116.ir s)
theorem turn_eq (I:Array Word) (s:St) (h1:rd s.M 6011≠0) (h2:rd s.M 6012≠0) :
    turn I s=decS 200 (semXIR I dispatch.ir s):=by
  rw [turn,Solve.z116,Op.ir,semXIR_ite,ite_eq_right h1,Solve.z115,Op.ir,semXIR_ite,
    ite_eq_right h2,fixed_dispatch]
theorem Resume.dec (h:Resume s.M a d c g B):Resume (decS 200 s).M a d c g B:=by
  refine ⟨(rd_decS (by decide) s).trans h.reg6,(rd_decS (by decide) s).trans h.reg8,
    (rd_decS (by decide) s).trans h.reg9,(rd_decS (by decide) s).trans h.reg11,?_,?_⟩
  · unfold Settings Prepared
    simp (disch:= decide) only [size_decS,rd_decS]
    exact h.settings
  · intro i hi j hj
    rw [rd_decS (by unfold Breg;lia)]
    exact h.loaded i hi j hj
theorem Ran.dec (h:Ran M s.M small sp p a d c g n B) (hc:65536≤c) (hsp:6400≤sp) :
    Ran M (decS 200 s).M small sp p a d c g n B:=by
  refine ⟨inv_decS h.inv (by decide),(size_decS ..).trans h.size,h.next.dec,
    fun v hv => (rd_decS (by have:=hv.1.1.1;exact Bounds.apart this) s).trans (h.keep _ hv),?_,
    h.heap.transfer (fun v hv => rd_decS (Bounds.apart hv) s) hc⟩
  simp (disch:= omega) only [rd_decS]
  exact h.branch
attribute [local irreducible] semXIR dispatch z40 select
theorem leaf_turn (I:Array Word) (h1:rd s.M 6011≠0)
    (hh:AtLeaf s.M sp small p) (hs:Space s.M a d c g n)
    (hn:n=height small p) (he:AtEntry s.M sp p a d c g B) :
    Ran s.M (turn I s).M small sp p a d c g n B:=by
  rw [turn_eq I s h1 (by rw [hh.active];decide)]
  exact Ran.dec (s:=semXIR I dispatch.ir s) (leaf_dispatch I hh hs hn he) hs.lowerC hh.base
def turns (I:Array Word) (n:Nat) (s:St):=iterL (semXIR I Solve.z116.ir) 200 n s
theorem turns_zero (I:Array Word) (s:St):turns I 0 s=s:=rfl
theorem turns_succ (I:Array Word) (s:St) (n:Nat) :
    turns I (n+1) s=turns I n (turn I s):=rfl
theorem turns_add (I:Array Word) (s:St) (n m:Nat) :
    turns I (n+m) s=turns I m (turns I n s):=by
  induction n generalizing s with
  | zero => rw [zero_add,turns_zero]
  | succ n ih => rw [Nat.succ_add,turns_succ,turns_succ I s,ih]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateTick
section SourceSeparateIter
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {p₀ p p' a d c g n m sp r:Nat} {small:Bool} {B:Nat→Nat→K}
theorem Space.cut (h:Space M a d c g n) (hm:m≤n):Space M a d c g m :=
  ⟨h.toRegion.cut hm,fun i hi => h.upperA i (Nat.lt_of_lt_of_le hi hm),fun i hi => h.upperC i (Nat.lt_of_lt_of_le hi hm),
    fun i hi => h.fitsC i (Nat.lt_of_lt_of_le hi hm)⟩
theorem Space.skip (h:Space M a d c g (n+m)):Space M (a+n*d) d (c+n*g) g m:=by
  refine ⟨⟨by have:=h.lowerA;exact Bounds.step this,by have:=h.lowerC;exact Bounds.step this,h.stride,?_⟩,?_,?_,?_⟩
  · intro i hi j hj
    rw [shifted,shifted]
    exact h.apart (n+i) (by lia) (n+j) (by lia)
  · intro i hi;rw [shifted];exact h.upperA (n+i) (by lia)
  · intro i hi;rw [shifted];exact h.upperC (n+i) (by lia)
  · intro i hi;rw [shifted];exact h.fitsC (n+i) (by lia)
theorem Ran.control (h:Ran M N small sp p a d c g n B) (hsp:6400≤sp)
    (v:Nat) (hl:2560≤v) (hu:v≤6399) (h₀:v≠5000) (h₁:v≠6012)
    (h₂:Saved v) (h₃:SafeReg v):rd N v=rd M v :=
  h.keep v ⟨⟨⟨hl,Nat.lt_of_le_of_lt hu (by decide)⟩,h₂,h₃.2.1,by intro e;subst v;exact h₃.2.2 (by decide),
    h₁,h₀,by lia⟩,h₃⟩
theorem Ran.on (h:Ran M N small sp p a d c g n B) (hsp:6400≤sp)
    (ho:rd M 6011≠0):rd N 6011≠0:=by
  rw [h.control hsp 6011 (by decide) (by decide) (by decide) (by decide)
    (by unfold Saved;decide) (by unfold SafeReg;decide)]
  exact ho
theorem Ran.append (h:Ran M N small sp p a d c g n B)
    (h':Ran N P small sp p' (a+n*d) d (c+n*g) g m B)
    (hr:Region a d c g (n+m)) (hp:p<lastPhase small) (hsp:6400≤sp) :
    Ran M P small sp p' a d c g (n+m) B:=by
  refine ⟨h'.inv,h'.size.trans h.size,?_,fun v hv => (h'.keep v hv).trans (h.keep v hv),?_,
    h.heap.extend hr h'.heap⟩
  · rw [← shifted,← shifted]
    exact h'.next
  · have hq:=h.branch
    rw [ite_eq_right hp.ne] at hq
    have hz:=h'.branch
    rw [hq.1,hq.2.1,h.control hsp 5001 (by decide) (by decide) (by decide) (by decide)
      (by unfold Saved;decide) (by unfold SafeReg;decide)] at hz
    exact hz
attribute [local irreducible] turns turn
theorem Ran.more (I:Array Word) (h:Ran M s.M small sp p a d c g n B)
    (h1:rd M 6011≠0) (hh:AtLeaf M sp small p₀)
    (hs:Space M a d c g (n+m)) (hn:m=height small (p+1))
    (hp:p < lastPhase small) (hnz:(p+1)%5≠0) :
    Ran M (turn I s).M small sp (p+1) a d c g (n+m) B:=by
  have he:AtEntry s.M sp (p+1) (a+n*d) d (c+n*g) g B:=by
    rw [AtEntry,ite_eq_right hnz];exact h.next
  have ht:=leaf_turn (s:=s) I (h.on hh.base h1) (h.continueAt hh hp)
    (hs.skip.transfer h.size) hn he
  exact h.append ht hs.toRegion hp hh.base
theorem Ran.advance (I:Array Word) (h:Ran M (turns I r s).M small sp p a d c g n B)
    (h1:rd M 6011≠0) (hh:AtLeaf M sp small p₀)
    (hs:Space M a d c g (n+m)) (hn:m=height small (p+1))
    (hp:p < lastPhase small) (hnz:(p+1)%5≠0) :
    Ran M (turns I (r+1) s).M small sp (p+1) a d c g (n+m) B:=by
  rw [turns_add I s r 1,show turns I 1 (turns I r s)=turn I (turns I r s) by
    rw [turns_succ,turns_zero]]
  exact h.more I h1 hh hs hn hp hnz
theorem three (I:Array Word) (h1:rd s.M 6011≠0)
    (hh:AtLeaf s.M sp true 0) (hs:Space s.M a d c g 32)
    (he:AtEntry s.M sp 0 a d c g B) :
    Ran s.M (turns I 3 s).M true sp 2 a d c g 32 B:=by
  have h₁:Ran s.M (turns I 1 s).M true sp 0 a d c g 12 B:=by
    rw [turns_succ,turns_zero]
    exact leaf_turn I h1 hh (hs.cut (by decide)) rfl he
  have h₂:=h₁.advance (m:=13) I h1 hh (hs.cut (by decide)) rfl (by decide) (by decide)
  exact h₂.advance (m:=7) I h1 hh hs rfl (by decide) (by decide)
theorem five (I:Array Word) (h1:rd s.M 6011≠0)
    (hh:AtLeaf s.M sp false p) (hp:p=0∨p=5) (hs:Space s.M a d c g 64)
    (he:AtEntry s.M sp p a d c g B) :
    Ran s.M (turns I 5 s).M false sp (p+4) a d c g 64 B:=by
  have h₁:Ran s.M (turns I 1 s).M false sp p a d c g 12 B:=by
    rw [turns_succ,turns_zero]
    exact leaf_turn I h1 hh (hs.cut (by decide)) (by rcases hp with rfl|rfl <;> rfl) he
  have h₂:=h₁.advance (m:=13) I h1 hh (hs.cut (by decide))
    (by rcases hp with rfl|rfl <;> rfl) (by rcases hp with rfl|rfl <;> decide) (by omega)
  have h₃:=h₂.advance (m:=13) I h1 hh (hs.cut (by decide))
    (by rcases hp with rfl|rfl <;> rfl) (by rcases hp with rfl|rfl <;> decide) (by omega)
  have h₄:=h₃.advance (m:=13) I h1 hh (hs.cut (by decide))
    (by rcases hp with rfl|rfl <;> rfl) (by rcases hp with rfl|rfl <;> decide) (by omega)
  exact h₄.advance (m:=13) I h1 hh hs
    (by rcases hp with rfl|rfl <;> rfl) (by rcases hp with rfl|rfl <;> decide) (by omega)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateIter
section SourceSeparateMultiply
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {p a d b h c g n w sp:Nat} {small:Bool} {B:Nat→Nat→K}
structure Return (M N:Mem) (sp:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  keep : ∀ v,Protected sp v→ rd N v=rd M v
  exit:if rd M 5000=rd M 5001 then rd N 6012=0∧rd N 5000=rd M 5000
      else rd N 6012=rd M 6012∧rd N 5000=rd M 5000 - 12
structure LeafProduct (M N:Mem) (sp a d b h c g n w:Nat):Prop extends Return M N sp where
  value:MulAdd M N a d b h c g n 64 w
theorem Ran.complete (hr:Ran M N small sp p a d c g n B)
    (hp:p=lastPhase small):Return M N sp:=by
  have hr':=hr.branch
  rw [ite_eq_left hp] at hr'
  exact ⟨hr.inv,hr.size,hr.keep,hr'⟩
theorem Ran.finish (hr:Ran M N small sp p a d c g n B)
    {a' d' c' g' n' p':Nat} {B':Nat→Nat→K}
    (ht:Ran N P small sp p' a' d' c' g' n' B')
    (hp:p < lastPhase small) (h':p'=lastPhase small)
    (hsp:6400≤sp):Return M P sp:=by
  have h₁:=hr.branch
  rw [ite_eq_right hp.ne] at h₁
  have h₂:=(ht.complete h').exit
  rw [h₁.1,h₁.2.1,hr.control hsp 5001 (by decide) (by decide) (by decide) (by decide)
    (by unfold Saved;decide) (by unfold SafeReg;decide)] at h₂
  exact ⟨ht.inv,ht.size.trans hr.size,fun v hv => (ht.keep v hv).trans (hr.keep v hv),h₂⟩
theorem Ran.args (hr:Ran M N small sp p a d c g n B)
    (ha:Args M sp a d b h c g) (hs:Stack M sp):Args N sp a d b h c g:=by
  have hlo:=hs.base
  have hhi:=hs.upper
  exact ⟨(hr.stack _ (by lia) (by lia) (by lia)).trans ha.regA,
    (hr.stack _ (Bounds.step hlo) (by lia) (by lia)).trans ha.regB,
    (hr.stack _ (Bounds.step hlo) (by lia) (by lia)).trans ha.regC,
    (hr.stack _ (Bounds.step hlo) (by lia) (by lia)).trans ha.regD,
    (hr.stack _ (Bounds.step hlo) (by lia) (by lia)).trans ha.regH,
    (hr.stack _ (Bounds.step hlo) (by lia) (by lia)).trans ha.regG⟩
theorem Args.enter (ha:Args M sp a d b h c g)
    (hb:65536≤b) (hh:b+63*h+16≤2^64) :
    AtEntry M sp 0 a d c g (coeff M b h):=by
  rw [AtEntry,ite_eq_left (by decide)]
  refine ⟨b,h,ha.regA,?_,?_,ha.regD,ha.regH,ha.regG,hb,hh,fun _ _ _ _ => rfl⟩
  · rw [ha.regB,toWord_add];rfl
  · rw [ha.regC,toWord_add];rfl
theorem Args.right (ha:Args M sp a d b h c g)
    (hb:65536≤b) (hh:b+63*h+32≤2^64) :
    AtEntry M sp 5 a d (c+16) g (coeff M (b+16) h):=by
  rw [AtEntry,ite_eq_left (by decide)]
  refine ⟨b+16,h,ha.regA,?_,?_,ha.regD,ha.regH,ha.regG,Bounds.step hb,by omega,fun _ _ _ _ => rfl⟩
  · rw [ha.regB,toWord_add];rfl
  · rw [ha.regC,toWord_add];rfl
attribute [local irreducible] turns turn
theorem halfProduct (I:Array Word) (h1:rd s.M 6011≠0)
    (hh:AtLeaf s.M sp true 0) (hs:Space s.M a d c g 32)
    (ha:Args s.M sp a d b h c g) (hb:65536≤b) (hr:b+63*h+16≤2^64) :
    LeafProduct s.M (turns I 3 s).M sp a d b h c g 32 16:=by
  have ht:=three I h1 hh hs (ha.enter hb hr)
  exact ⟨ht.complete rfl,ht.heap.mulAdd (fun _ _ _ _ => rfl)⟩
theorem fullProduct (I:Array Word) (h1:rd s.M 6011≠0)
    (hh:AtLeaf s.M sp false 0) (hs:Space s.M a d c g 64)
    (hs':Space s.M a d (c+16) g 64)
    (ha:Args s.M sp a d b h c g) (hb:65536≤b) (hr:b+63*h+32≤2^64)
    (hg:32≤g)
    (hA : ∀ i < 64,∀ j < 64,a+i*d+32≤c+j*g∨c+j*g+16≤a+i*d)
    (hB : ∀ i < 64,∀ j < 64,b+i*h+32≤c+j*g∨c+j*g≤b+i*h) :
    LeafProduct s.M (turns I 10 s).M sp a d b h c g 64 32:=by
  let u:=turns I 5 s
  have hL:=five I h1 hh (Or.inl rfl) hs (ha.enter hb (by lia))
  have hi:=hL.continueAt hh (by decide)
  have hR:=five (s:=u) I (hL.on hh.base h1) hi (Or.inr rfl)
    (hs'.transfer hL.size) ((hL.args ha hh.toStack).right hb hr)
  rw [show 10=5+5 from rfl,turns_add]
  refine ⟨hL.finish hR (by decide) rfl hh.base,?_⟩
  exact (hL.heap.mulAdd (b:=b) (h:=h) (fun _ _ _ _ => rfl)).square
    (hR.heap.mulAdd (b:=b+16) (h:=h) (fun _ _ _ _ => rfl))
    hs.lowerA hb hs.lowerC hg hA hB
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateMultiply
section SourceSeparateRestart
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s t:St} {v p sp:Nat} {xs:List Nat}
structure EqualExcept (s t:St):Prop where
  size:t.M.size=s.M.size
  output:t.o=s.o
  same : ∀ v,v≠5003→ rd t.M v=rd s.M v
theorem mem_ext (h:M.size=N.size) (he : ∀ i,rd M i=rd N i):M=N:=by
  apply Array.ext h
  intro i hi hj
  have ht:=he i
  simp [rd,Array.getD,hi,hj] at ht
  exact ht
theorem close_except (h:EqualExcept s t) (he:rd t.M 5003=rd s.M 5003):t=s:=by
  have eq:t.M=s.M:=by
    apply mem_ext h.size
    intro i
    by_cases hi:i=5003
    · subst i;exact he
    · exact h.same i hi
  have ho:=h.output
  cases t;cases s
  exact congrArg₂ St.mk eq ho
theorem EqualExcept.write (h:EqualExcept s t) (v:Nat) (w:Word) :
    EqualExcept ⟨s.M.setIfInBounds v w,s.o⟩ ⟨t.M.setIfInBounds v w,t.o⟩:=by
  refine ⟨by simp only [size_set,h.size],h.output,?_⟩
  intro i hi
  simp only [rd_set,h.size,h.same _ hi]
theorem EqualExcept.fetchStep (I:Array Word) (h:EqualExcept s t) (hp:Ptr s.M p)
    (hhigh:p < 65536) (hv:slot v) :
    EqualExcept (semXIR I (Work.fetchStep v) s) (semXIR I (Work.fetchStep v) t):=by
  have hu:p≠5003:=by have:=hp.base;exact Bounds.above this
  have h₄:=h.same 5004 (by decide)
  have ha:=h.same 3006 (by decide)
  unfold slot at hv
  simp (disch:=omega) only [Work.fetchStep,semXIR,runPrims_cons,runPrims_nil,Prim.run,
    h₄,hp.ptr,toNat_toWord (by exact Nat.lt_trans hhigh (by decide):p < 2^64),h.same p hu,rd_set_ne,ha]
  exact (h.write _ _).write _ _
theorem EqualExcept.fetch (I:Array Word) (h:EqualExcept s t) (hp:Ptr s.M p)
    (hhigh:p+xs.length≤65536) (hx : ∀ v∈xs,slot v) :
    EqualExcept (Work.fetch I xs s) (Work.fetch I xs t):=by
  induction xs generalizing p s t with
  | nil => exact h
  | cons v xs ih =>
    rw [List.length_cons] at hhigh
    rw [Work.fetch,Work.fetch]
    have hv:=hx v List.mem_cons_self
    exact ih (p:=p+1) (h.fetchStep I hp (by omega) hv) (step I hp (by omega) hv).1
      (by omega) (fun _ hh => hx _ (List.mem_cons_of_mem _ hh))
theorem EqualExcept.test (I:Array Word) (h:EqualExcept s t)
    (hs:5003 < s.M.size):semXIR I testSize t=semXIR I testSize s:=by
  have ht:5003 < t.M.size:=by rw [h.size];exact hs
  have he:=h.write 5003 (XOp.ltu.eval (rd s.M 5264) (rd s.M 5011))
  have hx:EqualExcept (semXIR I testSize s) (semXIR I testSize t):=by
    simp only [testSize,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      h.same 5264 (by decide),h.same 5011 (by decide)]
    exact he
  exact close_except hx (by rw [(test_ok I t ht).1,(test_ok I s hs).1,
    h.same 5264 (by decide),h.same 5011 (by decide)])
theorem again (I:Array Word) (hs:Stack s.M sp) (hp:rd s.M 5004=toWord sp) :
    EqualExcept s (semXIR I startDispatch.ir s):=by
  obtain ⟨hr,hz,hk⟩:=start_ok I hs
  refine ⟨hz,?_,fun v hv => ?_⟩
  · have hne:(2:Word)≠1:=by decide
    have hh:=hs.room
    simp (disch:=(refine Nat.lt_of_lt_of_le ?_ hh;decide)) only [startDispatch,z1,Op.ir,semXIR,runPrims_cons,runPrims_nil,
      Prim.run,XOp.eval,rd_set_self,hs.active,hs.one,ite_eq_right hne,ite_true]
  · by_cases h:v=5004
    · subst v;exact hr.ptr.trans hp.symm
    · exact hk v hv h
attribute [local irreducible] semXIR fetch
theorem redundant (I:Array Word) (hs:Stack s.M sp) (hp:rd s.M 5004=toWord sp) :
    semXIR I dispatch.ir s=semXIR I checkedBranch.ir (fetch I cells s):=by
  have hr:Ptr s.M sp:=⟨hs.inv,hs.room,hs.one,hp,hs.base⟩
  have h:=(again I hs hp).fetch (xs:=cells) I hr hs.upper (by simp [cells,slot])
  have ht:=h.test I (by have:=(fetch_cells I hr hs.upper).ptr.room;exact Bounds.below this)
  rw [dispatch_eq,checkedBranch,Op.ir,semXIR_seq,semXIR_seq]
  unfold testSize at ht
  rw [Op.ir,ht]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateRestart
section SourceSeparateKick
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s t:St} {sp p:Nat}
def initX:XIR := .blk [.op .eq 5003 6012 3006]
def initY:XIR := .blk [.op .xor 5000 5001 3015,.const 6012 2,.op .add 5004 5000 5209]
def adv:XIR := .blk [.op .add 5004 5004 3006]
def endX:XIR := .blk [.op .xor 5004 5000 3015]
def clear:XIR := .store 5004 3015
def ready (I:Array Word) (s:St):=semXIR I initY (semXIR I initX s)
def wiped (I:Array Word) (s:St):=semXIR I clear (semXIR I adv (semXIR I clear s))
structure Entry (M:Mem) (sp:Nat):Prop where
  inv:Inv M
  room:65536≤M.size
  one:rd M 3006=1
  zero:rd M 3015=0
  size64:rd M 5264=64
  nine:rd M 5209=9
  start:rd M 6012=1
  ptr:rd M 5001=toWord sp
  base:6400≤sp
  upper:sp+11≤65536
structure Wiping (M:Mem) (p:Nat):Prop where
  ptr:Ptr M p
  zero:rd M 3015=0
  upper:p+2≤65536
theorem wipe (I:Array Word) (h:Wiping s.M p) :
    let t:=wiped I s
    Inv t.M∧t.M.size=s.M.size∧rd t.M p=0∧rd t.M (p+1)=0 ∧
    ∀ v,v≠4→v≠5004→v≠p→v≠p+1→ rd t.M v=rd s.M v:=by
  let u:=semXIR I clear s
  let v:=semXIR I adv u
  have hlow:=h.ptr.base
  have hhigh:=h.upper
  have hroom:=h.ptr.room
  obtain ⟨h₀,hk,hi⟩:=store_sem I s h.ptr.inv (p:=5004) (v:=3015)
    (by decide) (by decide) h.ptr.ptr (by unfold regs;exact Nat.le_trans (by decide) hlow) (by lia) (by lia)
  have h₁:rd u.M 5004=toWord p:=(hk _ (Bounds.apart hlow) (by decide)).trans h.ptr.ptr
  have h₂:rd u.M 3006=1:=(hk _ (Bounds.apart hlow) (by decide)).trans h.ptr.one
  have h₃:rd u.M 3015=0:=(hk _ (Bounds.apart hlow) (by decide)).trans h.zero
  have hz:u.M.size=s.M.size:=size_sem I _ _
  have hz':v.M.size=s.M.size:=(size_sem I adv u).trans hz
  have hh:rd v.M 5004=toWord (p+1):=by
    have hw:rd v.M 5004=rd u.M 5004 + rd u.M 3006:=rd_set_self (by lia)
    rw [hw,h₁,h₂];exact toWord_add p 1
  have hf (j:Nat) (hj:j≠5004):rd v.M j=rd u.M j:=rd_set_ne (Ne.symm hj)
  have hv:=inv_sem I (P:=adv) (s:=u) (by simp [adv,WF,Prim.dst]) hi
  obtain ⟨h₄,hb,hzv⟩:=store_sem I v hv (p:=5004) (v:=3015)
    (by decide) (by decide) hh (by unfold regs;exact Nat.le_trans (by decide) (Bounds.step hlow)) (by lia) (by lia)
  exact ⟨hzv,(size_sem I clear v).trans hz',
    (hb p (Nat.ne_of_lt (Nat.lt_succ_self _)) (by unfold cTmp;exact Bounds.above hlow)).trans ((hf _ (Bounds.above hlow)).trans (h₀.trans h.zero)),
    h₄.trans ((hf _ (by decide)).trans h₃),
    fun j h4 h5 hp hp' => (hb j hp' h4).trans ((hf _ h5).trans (hk _ hp h4))⟩
theorem ready_ok (I:Array Word) (hs:Entry s.M sp) :
    let t:=ready I s
    Wiping t.M (sp+9)∧t.M.size=s.M.size∧rd t.M 5000=toWord sp∧rd t.M 6012=2 ∧
    ∀ v,v≠5000→v≠5003→v≠5004→v≠6012→ rd t.M v=rd s.M v:=by
  have hz:(ready I s).M.size=s.M.size:=(size_sem I initY _).trans (size_sem I initX _)
  have hi:Inv (ready I s).M:=inv_sem I (P:=initY) (s:=semXIR I initX s)
    (by simp [initY,WF,Prim.dst]) (inv_sem I (P:=initX) (s:=s) (by simp [initX,WF,Prim.dst]) hs.inv)
  have hr:=hs.room
  refine ⟨⟨⟨hi,hz.symm ▸ hs.room,?_,?_,by have:=hs.base;exact Bounds.step this⟩,?_,hs.upper⟩,hz,
    ?_,?_,fun v h₀ h₁ h₂ h₃ => ?_⟩ <;>
    simp (disch:= first | decide | ((try simp only [size_set]);omega))
      only [ready,initX,initY,semXIR,runPrims_cons,runPrims_nil,Prim.run,
        XOp.eval,rd_set_self,rd_set_ne,hs.one,hs.zero,hs.ptr,hs.nine,word_xor_zero]
  exact toWord_add _ _
theorem initial_entry (I:Array Word) (hs:Entry s.M sp) :
    semXIR I startDispatch.ir s=semXIR I endX (wiped I (ready I s)):=by
  have he:rd (semXIR I initX s).M 5003≠0:=by
    have hr:=hs.room
    simp (disch:=(refine Nat.lt_of_lt_of_le ?_ hr;decide)) only [initX,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      XOp.eval,rd_set_self,hs.start,hs.one,ite_true]
    decide
  rw [startDispatch,Op.ir,Op.ir,Op.ir,Op.ir,semXIR_seq,semXIR_seq,Op.ir,semXIR_ite]
  unfold initX at he
  rw [ite_eq_right he]
  simp only [wiped,ready,endX,initX,initY,clear,adv,z0,Op.ir,semXIR_seq]
def beginRun (I:Array Word) (s:St):=semXIR I startDispatch.ir s
structure Started (M N:Mem) (sp:Nat):Prop where
  stack:Stack N sp
  size:N.size=M.size
  ptr:rd N 5004=toWord sp
  row:rd N (sp+9)=0
  col:rd N (sp+10)=0
  keep : ∀ v,v≠4→v≠5000→v≠5003→v≠5004→v≠6012 →
    v≠sp+9→v≠sp+10→ rd N v=rd M v
theorem end_ok (I:Array Word) (t:St) (h:65536≤t.M.size) :
    rd (semXIR I endX t).M 5004=rd t.M 5000 ^^^ rd t.M 3015 ∧
    ∀ v,v≠5004→ rd (semXIR I endX t).M v=rd t.M v :=
  ⟨rd_set_self (Bounds.below h),fun v hv => rd_set_ne (Ne.symm hv)⟩
attribute [local irreducible] semXIR ready wiped
theorem start_reset (I:Array Word) (hs:Entry s.M sp) :
    Started s.M (beginRun I s).M sp:=by
  rw [beginRun,initial_entry I hs]
  let u:=ready I s
  let t:=wiped I u
  obtain ⟨hp,hz,h0,h2,hk⟩:=ready_ok I hs
  obtain ⟨hi,hz',hr,hc,hk'⟩:=wipe (s:=u) I hp
  have hb:=hs.base
  have hm:t.M.size=s.M.size:=hz'.trans hz
  have he:(semXIR I endX t).M.size=s.M.size:=(size_sem I endX t).trans hm
  obtain ⟨hx,hf⟩:=end_ok I t (by rw [hm];exact hs.room)
  have hptr:rd t.M 5000=toWord sp :=
    (hk' 5000 (by decide) (by decide) (Bounds.apart (Bounds.step hb)) (by lia)).trans h0
  have hz0:rd t.M 3015=0:=(hk' 3015 (by decide) (by decide) (Bounds.apart (Bounds.step hb))
    (by lia)).trans hp.zero
  have hv:=inv_sem I (P:=endX) (s:=t) (by simp [endX,WF,Prim.dst]) hi
  have keep (v:Nat) (h₄:v≠4) (h₀:v≠5000) (h₃:v≠5003) (h₅:v≠5004)
      (h₆:v≠6012) (h₇:v≠sp+9) (h₈:v≠sp+10) :
      rd (semXIR I endX t).M v=rd s.M v :=
    (hf v h₅).trans ((hk' v h₄ h₅ h₇ h₈).trans (hk v h₀ h₃ h₅ h₆))
  refine ⟨⟨hv,he.symm ▸ hs.room,?_,(hf _ (by decide)).trans hz0,?_,
    (hf _ (by decide)).trans ((hk' 6012 (by decide) (by decide) (Bounds.apart (Bounds.step hb)) (by lia)).trans h2),
    (hf _ (by decide)).trans hptr,hb,hs.upper⟩,he,?_,(hf _ (Bounds.above (Bounds.step hb))).trans hr,
    (hf _ (Bounds.above (Bounds.step hb))).trans hc,keep⟩
  · exact (keep 3006 (by decide) (by decide) (by decide) (by decide) (by decide)
      (Bounds.apart (Bounds.step hb)) (Bounds.apart (Bounds.step hb))).trans hs.one
  · exact (keep 5264 (by decide) (by decide) (by decide) (by decide) (by decide)
      (Bounds.apart (Bounds.step hb)) (Bounds.apart (Bounds.step hb))).trans hs.size64
  · rw [hptr,hz0,word_xor_zero] at hx
    exact hx
theorem started_turns (I:Array Word) (hs:Entry s.M sp) (ho:rd s.M 6011≠0) (n:Nat) :
    turns I (n+1) s=turns I (n+1) (beginRun I s):=by
  have hr:=start_reset I hs
  have hv:=hs.base
  have ht:rd (beginRun I s).M 6011≠0:=by
    rw [hr.keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (Bounds.apart (Bounds.step hv)) (Bounds.apart (Bounds.step hv))]
    exact ho
  rw [turns_succ,turns_succ,turn_eq I s ho (by rw [hs.start];decide),
    turn_eq I (beginRun I s) ht (by rw [hr.stack.active];decide),
    redundant I hr.stack hr.ptr,dispatch_eq]
  rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateKick
section SourceSeparateStart
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p a d b h c g n w:Nat} {small:Bool}
structure StartLeaf (M:Mem) (sp:Nat) (small:Bool):Prop extends Entry M sp where
  on:rd M 6011≠0
  two:rd M 5202=2
  five:rd M 5205=5
  eight:rd M 5208=8
  twelve:rd M 5212=12
  mode:rd M (sp+6)=kind small
  phase:rd M (sp+8)=0
theorem Started.low (h:Started M N sp) (v:Nat) (hv:2560≤v) (hu:v < 6400)
    (h₀:v≠5000) (h₃:v≠5003) (h₄:v≠5004) (h₆:v≠6012) :
    rd N v=rd M v :=
  h.keep _ (Bounds.above hv) h₀ h₃ h₄ h₆ (by have:=h.stack.base;lia) (by have:=h.stack.base;lia)
theorem Started.cell (h:Started M N sp) (v:Nat) (hv:v < 9) :
    rd N (sp+v)=rd M (sp+v):=by
  have:=h.stack.base
  exact h.keep _ (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)
theorem Started.same (h:Started M N sp):Same M N:=by
  intro v hv
  have:=h.stack.upper
  exact h.keep _ (Bounds.above hv) (Bounds.above hv) (Bounds.above hv) (Bounds.above hv) (Bounds.above hv) (by lia) (by lia)
theorem Started.args (h₀:Started M N sp) (ha:Args M sp a d b h c g) :
    Args N sp a d b h c g :=
  ⟨(h₀.cell 0 (by decide)).trans ha.regA,(h₀.cell 1 (by decide)).trans ha.regB,
    (h₀.cell 2 (by decide)).trans ha.regC,(h₀.cell 3 (by decide)).trans ha.regD,
    (h₀.cell 4 (by decide)).trans ha.regH,(h₀.cell 5 (by decide)).trans ha.regG⟩
theorem Started.atLeaf (h:Started M N sp) (he:StartLeaf M sp small) :
    AtLeaf N sp small 0:=by
  refine ⟨⟨h.stack,?_,?_,?_,?_,?_⟩,(h.cell 6 (by decide)).trans he.mode,
    (h.cell 8 (by decide)).trans he.phase,by decide⟩
  all_goals simp (disch:=decide) only [h.low,he.two,he.five,he.eight,he.nine,he.twelve]
theorem Started.on (h:Started M N sp) (ho:rd M 6011≠0):rd N 6011≠0:=by
  rw [h.low 6011 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact ho
theorem Same.value (hh:Same M N) (ha:65536≤a):coeff N a d=coeff M a d:=by
  funext i j;unfold coeff lane;rw [hh _ (Nat.le_trans (Bounds.step ha) (Nat.le_add_right _ _))]
theorem MulAdd.before (he:MulAdd N P a d b h c g n 64 w) (hs:Same M N)
    (ha:65536≤a) (hb:65536≤b) (hc:65536≤c) :
    MulAdd M P a d b h c g n 64 w:=by
  refine ⟨fun v hv ho => (he.keep v hv ho).trans (hs v hv),?_⟩
  intro i hi j hj
  rw [he.out i hi j hj,hs.value hc,hs.value ha,hs.value hb]
structure InitialProduct (M N:Mem) (sp a d b h c g n w:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  keep : ∀ v,Protected sp v→v≠sp+9→v≠sp+10→ rd N v=rd M v
  done:rd N 6012=0
  stack:rd N 5000=toWord sp
  value:MulAdd M N a d b h c g n 64 w
theorem Started.complete (hr:Started M N sp) (hs:Entry M sp)
    (he:LeafProduct N P sp a d b h c g n w)
    (ha:65536≤a) (hb:65536≤b) (hc:65536≤c) :
    InitialProduct M P sp a d b h c g n w:=by
  have h₁:=(hr.low 5001 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hs.ptr
  have hh:=he.exit
  rw [ite_eq_left (hr.stack.ptr.trans h₁.symm)] at hh
  refine ⟨he.inv,he.size.trans hr.size,?_,hh.1,hh.2.trans hr.stack.ptr,
    he.value.before hr.same ha hb hc⟩
  intro v hv h₉ h₁₀
  have hp:=hv.1
  unfold Stable Active at hp
  exact (he.keep v hv).trans (hr.keep v (Bounds.above hp.1.1) (by omega) hv.2.1 hv.2.2.1
    (hp.2.2.2.2.1) h₉ h₁₀)
attribute [local irreducible] turns turn beginRun
theorem initialHalf (I:Array Word) (hh:StartLeaf s.M sp true)
    (hs:Space s.M a d c g 32) (ha:Args s.M sp a d b h c g)
    (hb:65536≤b) (hr:b+63*h+16≤2^64) :
    InitialProduct s.M (turns I 3 s).M sp a d b h c g 32 16:=by
  rw [started_turns I hh.toEntry hh.on 2]
  have h:=start_reset I hh.toEntry
  exact h.complete hh.toEntry (halfProduct (s:=beginRun I s) I (h.on hh.on) (h.atLeaf hh)
    (hs.transfer h.size) (h.args ha) hb hr) hs.lowerA hb hs.lowerC
theorem initialFull (I:Array Word) (hh:StartLeaf s.M sp false)
    (hs:Space s.M a d c g 64) (hs':Space s.M a d (c+16) g 64)
    (ha:Args s.M sp a d b h c g) (hb:65536≤b) (hr:b+63*h+32≤2^64)
    (hg:32≤g)
    (hA : ∀ i < 64,∀ j < 64,a+i*d+32≤c+j*g∨c+j*g+16≤a+i*d)
    (hB : ∀ i < 64,∀ j < 64,b+i*h+32≤c+j*g∨c+j*g≤b+i*h) :
    InitialProduct s.M (turns I 10 s).M sp a d b h c g 64 32:=by
  rw [started_turns I hh.toEntry hh.on 9]
  have h:=start_reset I hh.toEntry
  exact h.complete hh.toEntry (fullProduct (s:=beginRun I s) I (h.on hh.on) (h.atLeaf hh)
    (hs.transfer h.size) (hs'.transfer h.size) (h.args ha) hb hr hg hA hB) hs.lowerA hb hs.lowerC
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateStart
section SourceSeparateWord
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {r a b c:Nat}
def readX (r:Nat):XIR := .seq (.seq (.load 6069 r) (.load 5031 (r+1)))
    (.blk [.op .xor 6069 6069 5031])
def next (r:Nat):XIR := .blk [.op .add r r 3006,.op .add (r+1) (r+1) 3006,
  .op .add (r+2) (r+2) 3006]
def rowInc (r:Nat):XIR := .blk [.op .add r r (r+3),.op .add (r+1) (r+1) (r+4),
  .op .add (r+2) (r+2) (r+5)]
def word (r:Nat):XIR := .seq (readX r) (.seq (.store (r+2) 6069) (next r))
structure Address (M:Mem) (r a b c:Nat):Prop where
  inv:Inv M
  room:65536≤M.size
  one:rd M 3006=1
  lo:5080≤r
  hi:r≤5094
  left:rd M r=toWord a
  right:rd M (r+1)=toWord b
  dst:rd M (r+2)=toWord c
theorem read_ok (I:Array Word) (h:Address s.M r a b c) (ha:a < 2^64) (hb:b < 2^64) (hb₀:65536≤b) :
    let t:=semXIR I (readX r) s
    Address t.M r a b c∧t.M.size=s.M.size ∧
    rd t.M 6069=rd s.M a ^^^ rd s.M b ∧
    ∀ v,v≠6069→v≠5031→ rd t.M v=rd s.M v:=by
  have hr:=h.room
  have hl:=h.lo
  have hu:=h.hi
  have hv:=inv_sem I (P:=readX r) (s:=s)
    (by simp [readX,WF,Prim.dst]) h.inv
  have hz:=size_sem I (readX r) s
  refine ⟨⟨hv,hz.symm ▸ hr,?_,hl,hu,?_,?_,?_⟩,hz,?_,fun v h₁ h₂ => ?_⟩ <;>
    simp (disch:= first | decide | ((try simp only [size_set]);omega))
      only [readX,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
        rd_set_self,rd_set_ne,h.one,h.left,h.right,h.dst,toNat_toWord ha,toNat_toWord hb]
def Frame (r v:Nat):Prop:=v≠4∧v≠201∧v≠6069∧v≠5031∧(v < r∨r+2 < v)
theorem step_next (I:Array Word) (h:Address s.M r a b c) :
    let t:=semXIR I (next r) s
    Address t.M r (a+1) (b+1) (c+1)∧t.M.size=s.M.size ∧
    ∀ v,(v < r∨r+2 < v)→ rd t.M v=rd s.M v:=by
  have hr:=h.room
  have hl:=h.lo
  have hu:=h.hi
  have hv:=inv_sem I (P:=next r) (s:=s) (by simp [next,WF,Prim.dst];lia) h.inv
  have hz:=size_sem I (next r) s
  refine ⟨⟨hv,hz.symm ▸ hr,?_,hl,hu,?_,?_,?_⟩,hz,fun v h₁ => ?_⟩ <;>
    simp (disch:= first | decide | ((try simp only [size_set]);omega))
      only [next,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
        rd_set_self,rd_set_ne,h.one,h.left,h.right,h.dst] <;> exact toWord_add _ _
theorem word_ok (I:Array Word) (h:Address s.M r a b c)
    (ha:a < 2^64) (hb:b < 2^64) (hb₀:65536≤b) (hc:65536≤c) (hc':c < 2^64) (hf:c < s.M.size) :
    let t:=semXIR I (word r) s
    Address t.M r (a+1) (b+1) (c+1)∧t.M.size=s.M.size ∧
    rd t.M c=rd s.M a ^^^ rd s.M b ∧
    ∀ v,Frame r v→v≠c→ rd t.M v=rd s.M v:=by
  let t:=semXIR I (readX r) s
  let u:=semXIR I (.store (r+2) 6069) t
  obtain ⟨ht,hz,hv,hk⟩:=read_ok (s:=s) I h ha hb hb₀
  have hr:=h.room
  have hl:=h.lo
  have hu:=h.hi
  obtain ⟨hw,hs,hi⟩:=store_sem I t ht.inv (p:=r+2) (v:=6069)
    (by unfold cTmp;exact Bounds.above (Bounds.step hl)) (by decide) ht.dst (by unfold regs;exact Nat.le_trans (by decide) hc) hc' (hz.symm ▸ hf)
  have hz':u.M.size=s.M.size:=(size_sem I _ _).trans hz
  have hst:Address u.M r a b c :=
    ⟨hi,hz'.symm ▸ hr,(hs _ (Bounds.apart hc) (by decide)).trans ht.one,hl,hu,
      (hs _ (by lia) (by unfold cTmp;exact Bounds.above hl)).trans ht.left,
      (hs _ (by lia) (by unfold cTmp;exact Bounds.above (Bounds.step hl))).trans ht.right,
      (hs _ (by lia) (by unfold cTmp;exact Bounds.above (Bounds.step hl))).trans ht.dst⟩
  obtain ⟨hnext,hnz,hn⟩:=step_next (s:=u) I hst
  rw [word,semXIR_seq,semXIR_seq]
  exact ⟨hnext,hnz.trans hz',(hn _ (by lia)).trans (hw.trans hv),
    fun v hv hx => (hn v hv.2.2.2.2).trans
      ((hs _ hx hv.1).trans (hk _ hv.2.2.1 hv.2.2.2.1))⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateWord
section SourceSeparateXorSpan
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {r a b c d h g n:Nat}
def steps (I:Array Word) (r:Nat) (s:St):Nat→St
  | 0 => s
  | n+1 => semXIR I (word r) (steps I r s n)
structure Line (M:Mem) (a b c:Nat):Prop where
  loA:65536≤a
  loB:65536≤b
  loC:65536≤c
  hiA:a+32≤2^64
  hiB:b+32≤2^64
  hiC:c+32≤2^64
  fits:c+32≤M.size
  sepA : ∀ i<32,a+i < c∨c+i≤a+i
  sepB : ∀ i<32,b+i < c∨c+i≤b+i
structure Written (M N:Mem) (r a b c n:Nat):Prop where
  addr:Address N r (a+n) (b+n) (c+n)
  size:N.size=M.size
  keep : ∀ v,Frame r v→(v < c∨c+n≤v)→ rd N v=rd M v
  out : ∀ i<n,rd N (c+i)=rd M (a+i) ^^^ rd M (b+i)
theorem heap_frame (hr:r≤5094) {v:Nat} (hv:65536≤v):Frame r v:=by
  unfold Frame;omega
attribute [local irreducible] semXIR
theorem Written.more (I:Array Word) (h:Written M s.M r a b c n)
    (hl:Line M a b c) (hn:n < 32) :
    Written M (semXIR I (word r) s).M r a b c (n+1):=by
  have hd:=h.addr.hi
  have ha:=hl.loA
  have hb:=hl.loB
  have hc:=hl.loC
  obtain ⟨ht,hz,hv,hk⟩:=word_ok (s:=s) I h.addr (by have:=hl.hiA;lia)
    (by have:=hl.hiB;lia) (Bounds.step hb) (Bounds.step hc) (by have:=hl.hiC;lia)
    (by rw [h.size];have:=hl.fits;lia)
  refine ⟨ht,hz.trans h.size,fun v hf hm =>
    (hk _ hf (by lia)).trans (h.keep v hf (by lia)),?_⟩
  intro i hi
  by_cases he:i=n
  · subst i
    rw [hv,h.keep (a+n) (heap_frame hd (Bounds.step ha)) (hl.sepA n hn),
      h.keep (b+n) (heap_frame hd (Bounds.step hb)) (hl.sepB n hn)]
  · exact (hk _ (heap_frame hd (Bounds.step hc)) (by lia)).trans (h.out i (by lia))
theorem write_n (I:Array Word) (h:Address s.M r a b c) (hl:Line s.M a b c)
    (hn:n≤32):Written s.M (steps I r s n).M r a b c n:=by
  induction n with
  | zero => exact ⟨h,rfl,fun _ _ _ => rfl,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih => exact (ih (by lia)).more I hl hn
structure Stride (M:Mem) (r d h g:Nat):Prop where
  regD:rd M (r+3)=toWord (d-32)
  regH:rd M (r+4)=toWord (h-32)
  regG:rd M (r+5)=toWord (g-32)
  loD:32≤d
  loH:32≤h
  loG:32≤g
theorem Stride.keep (hs:Stride M r d h g) (hk : ∀ v,r+3≤v→v≤r+5→ rd N v=rd M v) :
    Stride N r d h g :=
  ⟨(hk _ (Nat.le_refl _) (by lia)).trans hs.regD,(hk _ (by lia) (by lia)).trans hs.regH,
    (hk _ (by lia) (Nat.le_refl _)).trans hs.regG,hs.loD,hs.loH,hs.loG⟩
theorem skip (I:Array Word) (ha:Address s.M r (a+32) (b+32) (c+32))
    (hs:Stride s.M r d h g) :
    let t:=semXIR I (rowInc r) s
    Address t.M r (a+d) (b+h) (c+g)∧t.M.size=s.M.size ∧
    ∀ v,(v < r∨r+2 < v)→ rd t.M v=rd s.M v:=by
  have hr:=ha.room
  have hl:=ha.lo
  have hu:=ha.hi
  have hv:=inv_sem I (P:=rowInc r) (s:=s) (by simp [rowInc,WF,Prim.dst];lia) ha.inv
  have hz:=size_sem I (rowInc r) s
  refine ⟨⟨hv,hz.symm ▸ hr,?_,hl,hu,?_,?_,?_⟩,hz,fun v h₁ => ?_⟩ <;>
    simp (disch:= first | decide | ((try simp only [size_set]);omega))
      only [rowInc,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
        rd_set_self,rd_set_ne,ha.one,ha.left,ha.right,ha.dst,hs.regD,hs.regH,hs.regG,toWord_add] <;>
      congr 1 <;> have:=hs.loD <;> have:=hs.loH <;> have:=hs.loG <;> lia
def pass (I:Array Word) (r:Nat) (s:St):St :=
  semXIR I (rowInc r) (steps I r s 32)
structure Advance (M N:Mem) (r a d b h c g:Nat):Prop where
  addr:Address N r (a+d) (b+h) (c+g)
  stride:Stride N r d h g
  size:N.size=M.size
  keep : ∀ v,Frame r v→(v < c∨c+32≤v)→ rd N v=rd M v
  out : ∀ i<32,rd N (c+i)=rd M (a+i) ^^^ rd M (b+i)
theorem pass_ok (I:Array Word) (hh:Address s.M r a b c) (hl:Line s.M a b c)
    (hs:Stride s.M r d h g):Advance s.M (pass I r s).M r a d b h c g:=by
  have ht:=write_n (n:=32) I hh hl (by decide)
  have h₀:=hh.lo
  have h₁:=hh.hi
  have h₂:=hl.loC
  have hx:Stride (steps I r s 32).M r d h g :=
    hs.keep (fun v hv hw => ht.keep _ (by unfold Frame;lia) (by lia))
  obtain ⟨ha,hz,hk⟩:=skip (s:=steps I r s 32) I ht.addr hx
  exact ⟨ha,hx.keep (fun v hv _ => hk v (by lia)),hz.trans ht.size,
    fun v hv hw => (hk _ hv.2.2.2.2).trans (ht.keep _ hv hw),
    fun i hi => (hk _ (by lia)).trans (ht.out i hi)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateXorSpan
section SourceSeparateXorTile
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {r a b c d h g n:Nat}
structure Tile (M:Mem) (a d b h c g:Nat):Prop where
  line : ∀ i < 64,Line M (a+i*d) (b+i*h) (c+i*g)
  earlyA : ∀ i < 64,∀ j < 32,Beyond c g i 32 (a+i*d+j)
  earlyB : ∀ i < 64,∀ j < 32,Beyond c g i 32 (b+i*h+j)
structure Table (M N:Mem) (r a d b h c g n:Nat):Prop where
  addr:Address N r (a+n*d) (b+n*h) (c+n*g)
  stride:Stride N r d h g
  size:N.size=M.size
  keep : ∀ v,Frame r v→Beyond c g n 32 v→ rd N v=rd M v
  out : ∀ i<n,∀ j<32,
    rd N (c+i*g+j)=rd M (a+i*d+j) ^^^ rd M (b+i*h+j)
theorem Address.retain (ha:Address M r a b c) (hi:Inv N) (hz:N.size=M.size)
    (hf : ∀ v,2560≤v→ rd N v=rd M v):Address N r a b c:=by
  have:=ha.lo
  exact ⟨hi,hz.symm ▸ ha.room,(hf _ (by decide)).trans ha.one,ha.lo,ha.hi,
    (hf _ (Nat.le_trans (by decide) this)).trans ha.left,(hf _ (Nat.le_trans (by decide) (Bounds.step this))).trans ha.right,(hf _ (Nat.le_trans (by decide) (Bounds.step this))).trans ha.dst⟩
theorem Line.transfer (hl:Line M a b c) (hz:N.size=M.size):Line N a b c :=
  ⟨hl.loA,hl.loB,hl.loC,hl.hiA,hl.hiB,hl.hiC,by rw [hz];exact hl.fits,hl.sepA,hl.sepB⟩
theorem Table.extend (ht:Table M N r a d b h c g n)
    (ha:Advance N P r (a+n*d) d (b+n*h) h (c+n*g) g)
    (hs:Tile M a d b h c g) (hn:n<64) :
    Table M P r a d b h c g (n+1):=by
  have hl:=hs.line n hn
  have hu:=ht.addr.hi
  refine ⟨?_,ha.stride,ha.size.trans ht.size,?_,?_⟩
  · simp only [Nat.succ_mul,← Nat.add_assoc];exact ha.addr
  · intro v hv ho
    exact (ha.keep _ hv (ho n (Nat.lt_succ_self _))).trans (ht.keep _ hv (fun i hi => ho i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))))
  · intro i hi j hj
    by_cases he:i=n
    · subst i
      rw [ha.out j hj,ht.keep _ (heap_frame hu (by have:=hl.loA;exact Bounds.step this)) (hs.earlyA n hn j hj),
        ht.keep _ (heap_frame hu (by have:=hl.loB;exact Bounds.step this)) (hs.earlyB n hn j hj)]
    · have hi':i<n:=by lia
      have hlow:=(hs.line i (Nat.lt_trans hi' hn)).loC
      have hm:=Nat.mul_le_mul_right g hi'
      rw [Nat.succ_mul] at hm
      exact (ha.keep _ (heap_frame hu (Bounds.step hlow))
        (by have:=ht.stride.loG;lia)).trans (ht.out i hi' j hj)
theorem Table.dec (ht:Table M s.M r a d b h c g n) (hs:Tile M a d b h c g)
    (hn:n≤64):Table M (decS 201 s).M r a d b h c g n:=by
  have hv (v:Nat) (hv:2560≤v):rd (decS 201 s).M v=rd s.M v :=
    rd_decS (Bounds.apart hv) s
  refine ⟨ht.addr.retain (inv_decS ht.addr.inv (by decide)) (size_decS ..) hv,
    ht.stride.keep (fun v hl _ => hv _ (by have:=ht.addr.lo;lia)),
    (size_decS ..).trans ht.size,
    fun v hf ho => (rd_decS (Ne.symm hf.2.1) s).trans (ht.keep v hf ho),?_⟩
  intro i hi j hj
  exact (hv _ (by have:=(hs.line i (Nat.lt_of_lt_of_le hi hn)).loC;exact Nat.le_trans (by decide) (Bounds.step this))).trans (ht.out i hi j hj)
theorem table (I:Array Word) (body:XIR)
    (hb : ∀ t,semXIR I body t=pass I r t) (ha:Address s.M r a b c)
    (hd:Stride s.M r d h g) (hs:Tile s.M a d b h c g)
    (h64:rd s.M 5264=64) :
    Table s.M (semXIR I (.loopK 201 5264 (toWord 64) body) s).M r a d b h c g 64:=by
  apply count_limit (c:=201) (n:=5264) (m:=64) (k:=64) I body
    (fun n t => Table s.M t.M r a d b h c g n) s ha.inv
    (by decide) (by decide) (by decide) (by decide) h64 (by decide) (by decide)
  · have hf (v:Nat) (hv:2560≤v):rd (entryK 201 5264 (toWord 64) s.M) v=rd s.M v :=
      entryK_frame _ (Bounds.apart hv) (by unfold cTmp;exact Bounds.apart hv)
    refine ⟨?_,hd.keep (fun v hv _ => hf _ (by have:=ha.lo;lia)),size_entryK ..,
      fun v hv _ => entryK_frame _ (Ne.symm hv.2.1) (Ne.symm hv.1),fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    simp only [Nat.zero_mul,Nat.add_zero]
    exact ha.retain (inv_entryK ha.inv (by decide)) (size_entryK ..) hf
  · intro i t hi ht
    rw [hb]
    have hz:=pass_ok (s:=t) I ht.addr ((hs.line i hi).transfer ht.size) ht.stride
    exact (ht.extend hz hs hi).dec hs hi
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateXorTile
section SourceSeparateChain
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 160000
set_option maxRecDepth 4000
noncomputable section
variable {M N P:Mem} {s:St} {r a b c d h g n:Nat}
def chain (z e:Op):Op := .seq (.seq (.seq (.seq (.seq z z) (.seq z z)) (.seq (.seq z z) (.seq z z))) (.seq (.seq (.seq z z) (.seq z z)) (.seq (.seq z z) (.seq z z)))) (.seq (.seq (.seq (.seq z z) (.seq z z)) (.seq (.seq z z) (.seq z z))) (.seq (.seq (.seq z z) (.seq z z)) (.seq (.seq z z) (.seq z (.seq z e)))))
def times (f:St→St) (s:St):Nat→St
  | 0 => s
  | n+1 => f (times f s n)
attribute [local irreducible] semXIR
theorem chain_sem (I:Array Word) (z e:Op) (s:St) :
    semXIR I (chain z e).ir s=semXIR I e.ir (times (semXIR I z.ir) s 32):=by
  simp only [chain,Op.ir,semXIR_seq]
  rfl
theorem times_eq (I:Array Word) (r:Nat) (s:St) (n:Nat) :
    times (semXIR I (word r)) s n=steps I r s n:=by
  induction n with
  | zero => rfl
  | succ n ih => rw [times,steps,ih]
def jump (r:Nat):Op := .block [.op .add r r (r+3),.op .add (r+1) (r+1) (r+4),
  .op .add (r+2) (r+2) (r+5)]
theorem pass_sem (I:Array Word) (z:Op) (hw:semXIR I z.ir=semXIR I (word r))
    (s:St):semXIR I (chain z (jump r)).ir s=pass I r s:=by
  rw [chain_sem,hw,times_eq]
  rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateChain
section SourceSeparateXorCalls
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 200000
set_option maxRecDepth 9000
noncomputable section
variable {M N P:Mem} {s:St} {r a b c d h g n:Nat}
attribute [local irreducible] semXIR
theorem z15_eq (I:Array Word) (t:St) :
    semXIR I z15.ir t=pass I 5080 t:=by
  have h:z15=chain z14 (jump 5080):=rfl
  rw [h]
  apply pass_sem
  funext u
  simp only [z14,Op.ir,semXIR_seq,word,readX,next]
theorem z16_ok (I:Array Word) (ha:Address s.M 5080 a b c)
    (hd:Stride s.M 5080 d h g) (hs:Tile s.M a d b h c g)
    (h64:rd s.M 5264=64) :
    Table s.M (semXIR I z16.ir s).M 5080 a d b h c g 64 :=
  table I z15.ir (z15_eq I) ha hd hs h64
theorem z18_eq (I:Array Word) (t:St) :
    semXIR I z18.ir t=pass I 5087 t:=by
  have h:z18=chain z17 (jump 5087):=rfl
  rw [h]
  apply pass_sem
  funext u
  simp only [z17,Op.ir,semXIR_seq,word,readX,next]
theorem z19_ok (I:Array Word) (ha:Address s.M 5087 a b c)
    (hd:Stride s.M 5087 d h g) (hs:Tile s.M a d b h c g)
    (h64:rd s.M 5264=64) :
    Table s.M (semXIR I z19.ir s).M 5087 a d b h c g 64 :=
  table I z18.ir (z18_eq I) ha hd hs h64
theorem z21_eq (I:Array Word) (t:St) :
    semXIR I z21.ir t=pass I 5094 t:=by
  have h:z21=chain z20 (jump 5094):=rfl
  rw [h]
  apply pass_sem
  funext u
  simp only [z20,Op.ir,semXIR_seq,word,readX,next]
theorem z22_ok (I:Array Word) (ha:Address s.M 5094 a b c)
    (hd:Stride s.M 5094 d h g) (hs:Tile s.M a d b h c g)
    (h64:rd s.M 5264=64) :
    Table s.M (semXIR I z22.ir s).M 5094 a d b h c g 64 :=
  table I z21.ir (z21_eq I) ha hd hs h64
theorem Table.value (ht:Table M N r a d b h c g n)
    (i:Nat) (hi:i < n) (j:Nat) (hj:j < 64) :
    coeff N c g i j=coeff M a d i j + coeff M b h i j:=by
  unfold coeff lane
  rw [ht.out i hi (j/2) (by lia)]
  exact (congrArg eval32 (half_xor _ _ _)).trans (eval32_xor _ _)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateXorCalls
section SourceSeparateBox
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
structure Box where
  base:Nat
  stride:Nat
namespace Box
variable {M N P:Mem} {s:St} {A B C:Box} {r a b c d h g n w m k i j:Nat}
def atWord (A:Box) (i j:Nat):=A.base+i*A.stride+j
def shift (A:Box) (i j:Nat):Box:=⟨A.atWord i j,A.stride⟩
def get (A:Box) (M:Mem) (i j:Nat):=coeff M A.base A.stride i j
def Aligned (A:Box) (n w:Nat) (z:Nat) := ∃ i<n,∃ j<w,z=A.atWord i j
def Disjoint (A B:Box) (n w:Nat):Prop :=
  ∀ i<n,∀ j<n,A.atWord i w≤B.atWord j 0∨B.atWord j w≤A.atWord i 0
structure Range (A:Box) (n w cap:Nat):Prop where
  lo:65536≤A.base
  stride:w≤A.stride
  hi : ∀ i<n,A.atWord i w≤2^64
  size : ∀ i<n,A.atWord i w≤cap
theorem shift_at (A:Box) (i j a b:Nat) :
    (A.shift i j).atWord a b=A.atWord (i+a) (j+b):=by
  unfold shift atWord
  simp only [Nat.add_mul]
  lia
theorem shift_get (A:Box) (M:Mem) (i j a b:Nat) :
    (A.shift i j).get M a b=A.get M (i+a) (2*j+b):=by
  unfold shift atWord get coeff lane
  simp only [Nat.add_mul]
  rw [show (2*j+b)/2=j+b/2 by lia,show (2*j+b)%2=b%2 by lia]
  rw [show A.base + i*A.stride + j + a*A.stride + b/2 =
    A.base + (i*A.stride+a*A.stride) + (j+b/2) by lia]
theorem Range.shift {cap:Nat} (h:Range A n w cap) (hi:i+m≤n) (hj:j+k≤w) :
    Range (A.shift i j) m k cap:=by
  refine ⟨?_,?_,?_,?_⟩
  · change 65536≤A.atWord i j
    unfold atWord;have:=h.lo;omega
  · change k≤A.stride
    have:=h.stride;omega
  · intro a ha
    rw [shift_at]
    have hv:=h.hi (i+a) (by omega)
    unfold atWord at *;omega
  · intro a ha
    rw [shift_at]
    have hv:=h.size (i+a) (by omega)
    unfold atWord at *;omega
theorem Disjoint.shift (h:Disjoint A B n w) (hi:i+m≤n) (hj:j+k≤w) :
    Disjoint (A.shift i j) (B.shift i j) m k:=by
  intro a ha b hb
  simp only [shift_at]
  have ht:=h (i+a) (by omega) (i+b) (by omega)
  unfold atWord at *
  omega
theorem Range.before {cap:Nat} (h:Range A n w cap) (hij:i<j) :
    A.atWord i w≤A.atWord j 0:=by
  have hm:=Nat.mul_le_mul_right A.stride hij
  rw [Nat.succ_mul] at hm
  unfold atWord;have:=h.stride;omega
theorem Range.alias_safe {cap:Nat} (hc:Range C 64 32 cap)
    (h:Disjoint A C 64 32∨A=C) (hi:i<64) (hj:j<32) :
    Beyond C.base C.stride i 32 (A.atWord i j) ∧
    (A.atWord i j < C.atWord i 0∨C.atWord i j≤A.atWord i j):=by
  constructor
  · intro t ht
    rcases h with h|rfl
    · have hz:=h i hi t (by omega)
      unfold atWord at *;omega
    · have hz:=hc.before ht
      unfold atWord at *;omega
  · rcases h with h|rfl
    · have hz:=h i hi i hi
      unfold atWord at *;omega
    · exact Or.inr le_rfl
theorem tile (ha:Range A 64 32 M.size) (hb:Range B 64 32 M.size)
    (hc:Range C 64 32 M.size) (hx:Disjoint A C 64 32∨A=C)
    (hy:Disjoint B C 64 32∨B=C) :
    Xor.Tile M A.base A.stride B.base B.stride C.base C.stride:=by
  refine ⟨?_,fun _ hi _ hj => (hc.alias_safe hx hi hj).1,
    fun _ hi _ hj => (hc.alias_safe hy hi hj).1⟩
  intro i hi
  exact ⟨by have:=ha.lo;lia,by have:=hb.lo;lia,by have:=hc.lo;lia,
    ha.hi i hi,hb.hi i hi,hc.hi i hi,hc.size i hi,
    fun _ hj => (hc.alias_safe hx hi hj).2,fun _ hj => (hc.alias_safe hy hi hj).2⟩
end Box
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateBox
section SourceSeparatePlan
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {r r' a b c d h g n:Nat}
structure Add where
  left:Box
  right:Box
  dst:Box
namespace Add
def shift (a:Add) (i j:Nat):Add :=
  ⟨a.left.shift i j,a.right.shift i j,a.dst.shift i j⟩
structure Valid (a:Add) (cap:Nat):Prop where
  left:a.left.Range 64 32 cap
  right:a.right.Range 64 32 cap
  dst:a.dst.Range 64 32 cap
  l:a.left.Disjoint a.dst 64 32∨a.left=a.dst
  r:a.right.Disjoint a.dst 64 32∨a.right=a.dst
structure Config (a:Add) (M:Mem) (r:Nat):Prop where
  flag:rd M (r+6)=1
  baseL:rd M r=toWord a.left.base
  baseR:rd M (r+1)=toWord a.right.base
  baseD:rd M (r+2)=toWord a.dst.base
  stepL:rd M (r+3)=toWord (a.left.stride-32)
  stepR:rd M (r+4)=toWord (a.right.stride-32)
  stepD:rd M (r+5)=toWord (a.dst.stride-32)
structure Result (a:Add) (M N:Mem):Prop where
  keep : ∀ v,65536≤v → ¬a.dst.Aligned 64 32 v→ rd N v=rd M v
  update : ∀ i<64,∀ j<64,a.dst.get N i j=a.left.get M i j + a.right.get M i j
theorem Config.keep {a:Add} (hc:a.Config M r)
    (hk : ∀ v,r≤v→v≤r+6→ rd N v=rd M v):a.Config N r :=
  ⟨(hk _ (by lia) (by lia)).trans hc.flag,(hk _ (by lia) (by lia)).trans hc.baseL,
    (hk _ (by lia) (by lia)).trans hc.baseR,(hk _ (by lia) (by lia)).trans hc.baseD,
    (hk _ (by lia) (by lia)).trans hc.stepL,(hk _ (by lia) (by lia)).trans hc.stepR,
    (hk _ (by lia) (by lia)).trans hc.stepD⟩
end Add
def BlockOK (q:Op) (r:Nat) :=
  ∀ (I:Array Word) (s:St) (a d b h c g:Nat),
    Address s.M r a b c→Stride s.M r d h g→Tile s.M a d b h c g →
    rd s.M 5264=64→Table s.M (semXIR I q.ir s).M r a d b h c g 64
theorem first_ok:BlockOK z16 5080:=fun I _ _ _ _ _ _ _ => z16_ok I
theorem second_ok:BlockOK z19 5087:=fun I _ _ _ _ _ _ _ => z19_ok I
theorem third_ok:BlockOK z22 5094:=fun I _ _ _ _ _ _ _ => z22_ok I
structure Live (M:Mem):Prop where
  inv:Inv M
  room:65536≤M.size
  one:rd M 3006=1
  zero:rd M 3015=0
  sixty:rd M 5264=64
structure Change (M N:Mem) (r:Nat):Prop where
  live:Live N
  size:N.size=M.size
  control : ∀ v,2560≤v→v < 65536→v≠6069→v≠5031 →
    (v < r∨r+2 < v)→ rd N v=rd M v
theorem config_ok {a:Add} (I:Array Word) {q:Op} (hq:BlockOK q r)
    (hr:5080≤r) (hu:r≤5094) (hl:Live s.M)
    (hc:a.Config s.M r) (hv:a.Valid s.M.size) :
    let t:=semXIR I q.ir s
    Change s.M t.M r∧a.Result s.M t.M:=by
  have ht:=hq I s a.left.base a.left.stride a.right.base a.right.stride a.dst.base a.dst.stride
    ⟨hl.inv,hl.room,hl.one,hr,hu,hc.baseL,hc.baseR,hc.baseD⟩
    ⟨hc.stepL,hc.stepR,hc.stepD,hv.left.stride,hv.right.stride,hv.dst.stride⟩
    (Box.tile hv.left hv.right hv.dst hv.l hv.r) hl.sixty
  have hf (v:Nat) (h₀:2560≤v) (h₁:v < 65536) (h₂:v≠6069) (h₃:v≠5031)
      (h₄:v < r∨r+2 < v):rd (semXIR I q.ir s).M v=rd s.M v :=
    ht.keep _ ⟨by lia,by lia,h₂,h₃,h₄⟩ (fun i _ => Or.inl (by have:=hv.dst.lo;lia))
  refine ⟨⟨⟨ht.addr.inv,ht.addr.room,ht.addr.one,(hf 3015 (by decide) (by decide)
    (by decide) (by decide) (by lia)).trans hl.zero,(hf 5264 (by decide) (by decide)
    (by decide) (by decide) (by lia)).trans hl.sixty⟩,ht.size,hf⟩,
    ⟨?_,fun i hi j hj => ht.value i hi j hj⟩⟩
  intro v h₀ h₁
  apply ht.keep _ (heap_frame hu h₀)
  intro i hi
  by_contra! h
  exact h₁ ⟨i,hi,v-(a.dst.base+i*a.dst.stride),by lia,by unfold Box.atWord;lia⟩
theorem idle_ok (I:Array Word) (hl:Live s.M) :
    semXIR I z1.ir s=s:=by
  have h:rd s.M 3015=0:=hl.zero
  cases s
  simp only [z1,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,h,word_xor_zero,set_rd_self]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparatePlan
section SourceSeparateTrio
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {r r':Nat} {a b:Add}
def optionalConfig (m:Option Add) (M:Mem) (r:Nat):Prop :=
  match m with
  | none => rd M (r+6)=0
  | some a => a.Config M r
def optionalValid (m:Option Add) (cap:Nat):Prop :=
  match m with
  | none => True
  | some a => a.Valid cap
def optionalResult (m:Option Add) (M N:Mem):Prop :=
  match m with
  | none => N=M
  | some a => a.Result M N
structure Trio where
  x:Add
  y:Add
  z:Option Add
namespace Trio
def Valid (t:Trio) (cap:Nat):=t.x.Valid cap∧t.y.Valid cap∧optionalValid t.z cap
def Config (t:Trio) (M:Mem) :=
  t.x.Config M 5080∧t.y.Config M 5087∧optionalConfig t.z M 5094
def Result (t:Trio) (M N:Mem):Prop :=
  ∃ X Y:Mem,t.x.Result M X∧t.y.Result X Y∧optionalResult t.z Y N
def shift (t:Trio) (i j:Nat) :=
  Trio.mk (t.x.shift i j) (t.y.shift i j) (t.z.map fun a => a.shift i j)
end Trio
theorem Change.later (h:Change M N r) (h₀:r+2<r') (h₁:5080≤r') (h₂:r'≤5094)
    (v:Nat) (h₃:r'≤v) (h₄:v≤r'+6):rd N v=rd M v :=
  h.control v (by lia) (by lia) (by lia) (by lia) (by lia)
theorem Change.optional {z:Option Add} (h:Change M N r)
    (h₀:r+2<5094) (hc:optionalConfig z M 5094):optionalConfig z N 5094:=by
  cases z with
  | none => exact (h.later (r':=5094) h₀ (by decide) (by decide)
      (5094+6) (by decide) (by decide)).trans hc
  | some a =>
    exact Add.Config.keep (a:=a) (M:=M) (r:=5094) hc (h.later h₀ (by decide) (by decide))
def action (r:Nat) (q:Op):=Op.branch (r+6) q z1
attribute [local irreducible] semXIR
theorem call {q:Op} (I:Array Word) (hq:BlockOK q r)
    (hr:5080≤r) (hu:r≤5094) (hl:Live s.M)
    (hc:a.Config s.M r) (hv:a.Valid s.M.size) :
    let t:=semXIR I (action r q).ir s
    Change s.M t.M r∧a.Result s.M t.M:=by
  rw [action,Op.ir,semXIR_ite,hc.flag,ite_eq_right (by decide:(1:Word)≠0)]
  exact config_ok I hq hr hu hl hc hv
theorem last_call (I:Array Word) (hl:Live s.M) {z:Option Add}
    (hc:optionalConfig z s.M 5094) (hv:optionalValid z s.M.size) :
    let t:=semXIR I (action 5094 z22).ir s
    Change s.M t.M 5094∧optionalResult z s.M t.M:=by
  cases z with
  | none =>
    change rd s.M (5094+6)=0 at hc
    rw [action,Op.ir,semXIR_ite,hc,ite_eq_left rfl,idle_ok I hl]
    exact ⟨⟨hl,rfl,fun _ _ _ _ _ _ => rfl⟩,rfl⟩
  | some a => exact call (a:=a) I third_ok (by decide) (by decide) hl hc hv
def perform:Op := .seq (.seq (action 5080 z16) (action 5087 z19)) (action 5094 z22)
def Saved (v:Nat):=2560≤v∧v < 65536∧v≠5031∧v≠6069∧(v<5080∨5096<v)
theorem perform_ok {t:Trio} (I:Array Word) (hl:Live s.M)
    (hc:t.Config s.M) (hv:t.Valid s.M.size) :
    let u:=semXIR I perform.ir s
    Live u.M∧u.M.size=s.M.size∧t.Result s.M u.M ∧
    ∀ v,Saved v→ rd u.M v=rd s.M v:=by
  let x:=semXIR I (action 5080 z16).ir s
  let y:=semXIR I (action 5087 z19).ir x
  obtain ⟨hx,ex⟩:=call I first_ok (by decide) (by decide) hl hc.1 hv.1
  have hcy:t.y.Config x.M 5087 :=
    hc.2.1.keep (hx.later (by decide) (by decide) (by decide))
  obtain ⟨hy,ey⟩:=call (s:=x) I second_ok (by decide) (by decide) hx.live hcy
    (by rw [show x.M.size=s.M.size from hx.size];exact hv.2.1)
  have hcz:optionalConfig t.z y.M 5094 :=
    hy.optional (by decide) (hx.optional (by decide) hc.2.2)
  have hz':y.M.size=s.M.size:=hy.size.trans hx.size
  obtain ⟨hz,ez⟩:=last_call (s:=y) I hy.live hcz (by rw [hz'];exact hv.2.2)
  rw [perform,Op.ir,Op.ir,semXIR_seq,semXIR_seq]
  refine ⟨hz.live,hz.size.trans hz',⟨x.M,y.M,ex,ey,ez⟩,?_⟩
  intro v hv
  obtain ⟨ha,hb,hc,hd,he⟩:=hv
  exact (hz.control v ha hb hd hc (by lia)).trans
    ((hy.control v ha hb hd hc (by lia)).trans (hx.control v ha hb hd hc (by lia)))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateTrio
section SourceSeparateOffsets
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 550000
set_option maxRecDepth 5200
noncomputable section
variable {M N P:Mem} {s:St} {r r' i j:Nat} {a b:Add} {u:Box}
structure Ref where
  base:Nat
  stride:Nat
def Source (v:Nat):Prop:=5005≤v∧v≤5071∨6068≤v∧v≤6072∨v=6325
structure AtRef (M:Mem) (x:Ref) (a:Box):Prop where
  base:rd M x.base=toWord a.base
  stride:rd M x.stride=toWord a.stride
  sourceL:Source x.base
  sourceR:Source x.stride
structure Anchor (M:Mem) (i j:Nat):Prop extends Live M where
  row:rd M 5070=toWord i
  col:rd M 5071=toWord j
  width:rd M 5232=32
structure Move (M N:Mem) (i j lo hi:Nat):Prop where
  ready:Anchor N i j
  size:N.size=M.size
  keep : ∀ v,(v<lo∨hi<v)→ rd N v=rd M v
structure Kept (M N:Mem) (lo hi:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  keep : ∀ v,(v<lo∨hi<v)→ rd N v=rd M v
theorem Kept.anchor (hq:Kept M N r r') (hh:Anchor M i j)
    (ha:5080≤r) (hb:r'≤5115):Move M N i j r r':=by
  refine ⟨⟨⟨hq.inv,hq.size.symm ▸ hh.room,?_,?_,?_⟩,?_,?_,?_⟩,hq.size,hq.keep⟩
  all_goals simp (disch:=omega) only [hq.keep,hh.one,hh.zero,hh.sixty,hh.row,hh.col,hh.width]
theorem Move.source (hm:Move M N i j r r') (ha:5080≤r)
    (hb:r'≤5115) (v:Nat) (hv:Source v):rd N v=rd M v :=
  hm.keep _ (by unfold Source at hv;lia)
theorem AtRef.retain {x:Ref} (hx:AtRef M x u) (hm:Move M N i j r r')
    (ha:5080≤r) (hb:r'≤5115):AtRef N x u :=
  ⟨(hm.source ha hb _ hx.sourceL).trans hx.base,(hm.source ha hb _ hx.sourceR).trans hx.stride,
    hx.sourceL,hx.sourceR⟩
def addressCode (r:Nat) (x:Ref):List Prim :=
  [.op .mul r 5070 x.stride,.op .add r r 5071,.op .add r r x.base,.op .sub (r+3) x.stride 5232]
theorem word_sub (n:Nat) (h:32≤n):toWord n - 32=toWord (n-32):=by
  have hw:=BitVec.add_sub_cancel (toWord (n-32)) (toWord 32)
  rw [toWord_add,Nat.sub_add_cancel h] at hw
  exact hw
theorem set_address {x:Ref} (ha:Anchor M i j) (hr:5080≤r) (hu:r≤5096)
    (hx:AtRef M x u) (hw:32≤u.stride) :
    let N:=runPrims (addressCode r x) M
    Move M N i j r (r+3)∧rd N r=toWord (u.atWord i j) ∧
    rd N (r+3)=toWord (u.stride-32) ∧
    ∀ v,v≠r→v≠r+3→ rd N v=rd M v:=by
  have hl:=ha.room
  have h₁:=hx.sourceL
  have h₂:=hx.sourceR
  unfold Source at h₁ h₂
  have hi:Inv (runPrims (addressCode r x) M):=by
    let s:St:=⟨M,#[]⟩
    exact inv_sem #[] (s:=s) (P:=.blk (addressCode r x))
      (by simp [WF,addressCode,Prim.dst];exact ⟨Nat.le_trans (by decide) hr,Nat.le_trans (by decide) hr⟩) ha.inv
  have hkeep (v:Nat) (h₃:v≠r) (h₄:v≠r+3) :
      rd (runPrims (addressCode r x) M) v=rd M v:=by
    simp (disch:=omega) only [addressCode,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hz:(runPrims (addressCode r x) M).size=M.size:=by
    simp only [addressCode,runPrims_cons,runPrims_nil,Prim.run,size_set]
  have hk:Kept M (runPrims (addressCode r x) M) r (r+3) :=
    ⟨hi,hz,fun v hv => hkeep _ (by lia) (by lia)⟩
  refine ⟨hk.anchor ha hr (by lia),?_,?_,hkeep⟩ <;>
    simp (disch:= first | decide | ((try simp only [size_set]);omega))
      only [addressCode,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,rd_set_self,rd_set_ne,
        ha.row,ha.col,ha.width,hx.base,hx.stride,toWord_add,toWord_mul',word_sub _ hw,Box.atWord]
  rw [show i*u.stride+j+u.base=u.base+i*u.stride+j by lia]
theorem set_flag (ha:Anchor M i j) (hr:5080≤r) (hu:r≤5100) (v:Word) :
    let N:=runPrims [.const r v] M
    Move M N i j r r∧rd N r=v:=by
  have hl:=ha.room
  have hi:Inv (runPrims [.const r v] M):=by
    let s:St:=⟨M,#[]⟩
    exact inv_sem #[] (s:=s) (P:=.blk [.const r v]) (by simp [WF,Prim.dst];exact Nat.le_trans (by decide) hr) ha.inv
  have hk:Kept M (runPrims [.const r v] M) r r :=
    ⟨hi,size_set ..,fun _ hv => rd_set_ne (by lia)⟩
  exact ⟨hk.anchor ha hr (Nat.le_trans hu (by decide)),rd_set_self (by lia)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateOffsets
section SourceSeparateRecipe
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {r r' i j cap:Nat} {a b:Add} {u:Box}
structure Recipe where
  left:Ref
  right:Ref
  dst:Ref
def Recipe.code (q:Recipe) (r:Nat):List Prim :=
  [.const (r+6) 1] ++ addressCode r q.left ++ addressCode (r+1) q.right ++
    addressCode (r+2) q.dst
def Recipe.reads (q:Recipe) (M:Mem) (a:Add) :=
  AtRef M q.left a.left∧AtRef M q.right a.right∧AtRef M q.dst a.dst
variable {q:Recipe}
theorem Recipe.retain (h:q.reads M a) (hm:Move M N i j r r')
    (ha:5080≤r) (hb:r'≤5115):q.reads N a :=
  ⟨h.1.retain hm ha hb,h.2.1.retain hm ha hb,h.2.2.retain hm ha hb⟩
attribute [local irreducible] runPrims
theorem Recipe.setup (ha:Anchor M i j) (hr:5080≤r) (hu:r≤5094)
    (hq:q.reads M a) (hv:(a.shift i j).Valid cap) :
    let N:=runPrims (q.code r) M
    Move M N i j r (r+6)∧(a.shift i j).Config N r:=by
  obtain ⟨hf,hf'⟩:=set_flag (r:=r+6) ha (Bounds.step hr) (by lia) 1
  have hq':=retain hq hf (Bounds.step hr) (by lia)
  obtain ⟨hl,h₀,h₃,kl⟩:=set_address (r:=r) hf.ready hr (Nat.le_trans hu (by decide)) hq'.1 hv.left.stride
  have hq'':=retain hq' hl hr (by lia)
  obtain ⟨hm,h₁,h₄,km⟩:=set_address (r:=r+1) hl.ready (Bounds.step hr) (by lia) hq''.2.1 hv.right.stride
  have hq''':=retain hq'' hm (Bounds.step hr) (by lia)
  obtain ⟨hd,h₂,h₅,kd⟩:=set_address (r:=r+2) hm.ready (Bounds.step hr) (by lia) hq'''.2.2 hv.dst.stride
  simp only [Recipe.code,runPrims_append]
  refine ⟨⟨hd.ready,hd.size.trans (hm.size.trans (hl.size.trans hf.size)),?_⟩,
    ⟨?_,?_,?_,h₂,?_,?_,h₅⟩⟩
  · intro v h
    exact (kd v (by lia) (by lia)).trans ((km v (by lia) (by lia)).trans
      ((kl v (by lia) (by lia)).trans (hf.keep v (by lia))))
  · exact (kd _ (by lia) (by lia)).trans ((km _ (by lia) (by lia)).trans
      ((kl _ (by lia) (by lia)).trans hf'))
  · exact (kd _ (by lia) (by lia)).trans ((km _ (Nat.ne_of_lt (Nat.lt_succ_self _)) (by lia)).trans h₀)
  · exact (kd _ (by lia) (by lia)).trans h₁
  · exact (kd _ (by lia) (by lia)).trans ((km _ (by lia) (by lia)).trans h₃)
  · exact (kd _ (by lia) (by lia)).trans h₄
def optCode (z:Option Recipe) (r:Nat):List Prim :=
  match z with
  | none => [.const (r+6) 0]
  | some q => q.code r
def optReads (z:Option Recipe) (M:Mem) (a:Option Add):Prop :=
  match z,a with
  | none,none => True
  | some q,some b => q.reads M b
  | _,_ => False
theorem opt_retain {z:Option Recipe} {a:Option Add} (h:optReads z M a)
    (hm:Move M N i j r r') (ha:5080≤r) (hb:r'≤5115):optReads z N a:=by
  cases z <;> cases a <;> simp only [optReads] at *
  · exact Recipe.retain h hm ha hb
theorem opt_setup {z:Option Recipe} {a:Option Add} (ha:Anchor M i j)
    (hq:optReads z M a) (hv:optionalValid (a.map fun x => x.shift i j) cap) :
    let N:=runPrims (optCode z 5094) M
    Move M N i j 5094 5100∧optionalConfig (a.map fun x => x.shift i j) N 5094:=by
  cases z <;> cases a
  · obtain ⟨hm,hv⟩:=set_flag (r:=5100) ha (by decide) (by decide) 0
    exact ⟨⟨hm.ready,hm.size,fun v hv => hm.keep v (by lia)⟩,hv⟩
  · exact False.elim hq
  · exact False.elim hq
  · rename_i q a
    exact Recipe.setup (q:=q) (a:=a) (cap:=cap) (r:=5094) ha (by decide) (by decide) hq hv
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateRecipe
section SourceSeparateBundle
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {r r' i j cap:Nat} {a b:Add} {u:Box}
def Recipe.copy (q:Recipe):List Prim :=
  [.op .xor 5110 q.left.base 3015,.op .xor 5111 q.right.base 3015,.op .xor 5112 q.dst.base 3015,
   .op .xor 5113 q.left.stride 3015,.op .xor 5114 q.right.stride 3015,.op .xor 5115 q.dst.stride 3015]
structure Child (M:Mem) (a:Add):Prop where
  left:rd M 5110=toWord a.left.base
  right:rd M 5111=toWord a.right.base
  dst:rd M 5112=toWord a.dst.base
  d:rd M 5113=toWord a.left.stride
  h:rd M 5114=toWord a.right.stride
  g:rd M 5115=toWord a.dst.stride
theorem blockKept (ps:List Prim) (h:Inv M) (h₄:4≤r)
    (hp : ∀ p∈ps,r≤p.dst∧p.dst≤r'):Kept M (runPrims ps M) r r':=by
  let s:St:=⟨M,#[]⟩
  have hy:WF (.blk ps):=fun p h => h₄.trans (hp p h).1
  exact ⟨inv_sem #[] (s:=s) (P:=.blk ps) hy h,
    size_sem #[] (.blk ps) s,fun v hv => rd_runPrims_of_not_writes
      (fun p hh => by have:=hp p hh;lia) M⟩
theorem copy_ok {q:Recipe} (h:Anchor M i j) (hc:q.reads M a) :
    let N:=runPrims q.copy M
    Move M N i j 5110 5115∧Child N a:=by
  have hr:=h.room
  have hl:=hc.1.sourceL
  have hl':=hc.1.sourceR
  have hm:=hc.2.1.sourceL
  have hm':=hc.2.1.sourceR
  have hd:=hc.2.2.sourceL
  have hd':=hc.2.2.sourceR
  unfold Source at hl hl' hm hm' hd hd'
  have hk:Kept M (runPrims q.copy M) 5110 5115 :=
    blockKept q.copy h.inv (by decide) (by simp [Recipe.copy,Prim.dst])
  refine ⟨hk.anchor h (by decide) (by decide),⟨?_,?_,?_,?_,?_,?_⟩⟩ <;>
    simp (disch:= first | decide | ((try simp only [size_set]);omega))
      only [Recipe.copy,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,rd_set_ne,rd_set_self,h.zero,
        word_xor_zero,hc.1.base,hc.1.stride,hc.2.1.base,hc.2.1.stride,hc.2.2.base,hc.2.2.stride]
structure Bundle where
  x:Recipe
  y:Recipe
  z:Option Recipe
  child:Recipe
structure Plan where
  work:Trio
  child:Add
def Bundle.code (q:Bundle):List Prim :=
  q.x.code 5080 ++ q.y.code 5087 ++ optCode q.z 5094 ++ q.child.copy
def Bundle.reads (q:Bundle) (M:Mem) (p:Plan):Prop :=
  q.x.reads M p.work.x∧q.y.reads M p.work.y∧optReads q.z M p.work.z∧q.child.reads M p.child
variable {q:Bundle} {p:Plan}
theorem Bundle.retain (h:q.reads M p) (hm:Move M N i j r r')
    (ha:5080≤r) (hb:r'≤5115):q.reads N p :=
  ⟨Recipe.retain h.1 hm ha hb,Recipe.retain h.2.1 hm ha hb,opt_retain h.2.2.1 hm ha hb,
    Recipe.retain h.2.2.2 hm ha hb⟩
attribute [local irreducible] runPrims
theorem Bundle.setup (ha:Anchor M i j) (hq:q.reads M p)
    (hv:(p.work.shift i j).Valid cap) :
    let N:=runPrims q.code M
    Move M N i j 5080 5115∧(p.work.shift i j).Config N∧Child N p.child:=by
  obtain ⟨hx,cx⟩:=Recipe.setup (r:=5080) ha (by decide) (by decide) hq.1 hv.1
  have hq':=retain hq hx (by decide) (by decide)
  obtain ⟨hy,cy⟩:=Recipe.setup (r:=5087) hx.ready (by decide) (by decide) hq'.2.1 hv.2.1
  have hq'':=retain hq' hy (by decide) (by decide)
  obtain ⟨hz,cz⟩:=opt_setup hy.ready hq''.2.2.1 hv.2.2
  have hq''':=retain hq'' hz (by decide) (by decide)
  obtain ⟨hw,cw⟩:=copy_ok hz.ready hq'''.2.2.2
  simp only [Bundle.code,runPrims_append]
  refine ⟨⟨hw.ready,hw.size.trans (hz.size.trans (hy.size.trans hx.size)),?_⟩,
    ⟨cx.keep ?_,cy.keep ?_,?_⟩,cw⟩
  · intro v hv
    exact (hw.keep v (by lia)).trans ((hz.keep v (by lia)).trans
      ((hy.keep v (by lia)).trans (hx.keep v (by lia))))
  · intro v hv ho
    exact (hw.keep v (.inl (Nat.lt_of_le_of_lt ho (by decide)))).trans ((hz.keep v (.inl (Nat.lt_of_le_of_lt ho (by decide)))).trans (hy.keep v (.inl (Nat.lt_of_le_of_lt ho (by decide)))))
  · intro v hv ho
    exact (hw.keep v (.inl (Nat.lt_of_le_of_lt ho (by decide)))).trans (hz.keep v (.inl (Nat.lt_of_le_of_lt ho (by decide))))
  · change optionalConfig (p.work.z.map fun x => x.shift i j) _ 5094
    cases he:p.work.z with
    | none =>
      rw [he] at cz
      exact (hw.keep 5100 (by decide)).trans cz
    | some x =>
      rw [he] at cz
      exact Add.Config.keep (a:=x.shift i j) (r:=5094) cz (fun _ h₁ h₂ => hw.keep _ (.inl (Nat.lt_of_le_of_lt h₂ (by decide))))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateBundle
section SourceSeparateSchedule
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {r r' i j cap:Nat} {a b:Add} {u:Box}
inductive Side where
  | aa | ab | ac | ad | ba | bb | bc | bd | ca | cb | cc | cd | temp | temp'
open Side
def src:Side→Ref
  | aa => ⟨5035,5008⟩ | ab => ⟨5036,5008⟩ | ac => ⟨5037,5008⟩ | ad => ⟨5038,5008⟩
  | ba => ⟨5039,6072⟩ | bb => ⟨5040,6072⟩ | bc => ⟨5041,6072⟩ | bd => ⟨5042,6072⟩
  | ca => ⟨5043,6068⟩ | cb => ⟨5044,6068⟩ | cc => ⟨6325,6068⟩ | cd => ⟨5046,6068⟩
  | temp => ⟨5012,5015⟩ | temp' => ⟨5020,5015⟩
structure Task where
  left:Side
  right:Side
  dst:Side
structure Stage where
  x:Task
  y:Task
  z:Option Task
  child:Task
def schedule:Nat→Stage
  | 0 => ⟨⟨aa,ad,temp⟩,⟨ba,bd,temp'⟩,some ⟨ca,cd,cd⟩,⟨temp,temp',ca⟩⟩
  | 1 => ⟨⟨ca,cd,cd⟩,⟨ac,ad,temp⟩,some ⟨cc,cd,cd⟩,⟨temp,ba,cc⟩⟩
  | 2 => ⟨⟨cc,cd,cd⟩,⟨bb,bd,temp'⟩,some ⟨cb,cd,cd⟩,⟨aa,temp',cb⟩⟩
  | 3 => ⟨⟨cb,cd,cd⟩,⟨bc,ba,temp'⟩,some ⟨ca,cc,cc⟩,⟨ad,temp',ca⟩⟩
  | 4 => ⟨⟨ca,cc,cc⟩,⟨aa,ab,temp⟩,some ⟨ca,cb,cb⟩,⟨temp,bd,ca⟩⟩
  | 5 => ⟨⟨ca,cb,cb⟩,⟨ac,aa,temp⟩,some ⟨ba,bb,temp'⟩,⟨temp,temp',cd⟩⟩
  | _ => ⟨⟨ab,ad,temp⟩,⟨bc,bd,temp'⟩,none,⟨temp,temp',ca⟩⟩
def Task.recipe (t:Task):Recipe:=⟨src t.left,src t.right,src t.dst⟩
def Task.add (t:Task) (v:Side→Box):Add:=⟨v t.left,v t.right,v t.dst⟩
def Stage.bundle (t:Stage):Bundle :=
  ⟨t.x.recipe,t.y.recipe,t.z.map Task.recipe,t.child.recipe⟩
def Stage.atBoxes (t:Stage) (v:Side→Box):Plan :=
  ⟨⟨t.x.add v,t.y.add v,t.z.map fun a => a.add v⟩,t.child.add v⟩
def Holds (M:Mem) (v:Side→Box) := ∀ s,AtRef M (src s) (v s)
theorem Holds.task {v:Side→Box} (h:Holds M v) (t:Task) :
    t.recipe.reads M (t.add v):=⟨h _,h _,h _⟩
theorem Holds.stage {v:Side→Box} (h:Holds M v) (t:Stage) :
    t.bundle.reads M (t.atBoxes v):=by
  refine ⟨h.task t.x,h.task t.y,?_,h.task t.child⟩
  simp only [Stage.bundle,Stage.atBoxes]
  cases t.z with
  | none => exact True.intro
  | some u => exact h.task u
def command (p:Nat):=Op.block (schedule p).bundle.code
theorem cmd0:z2=command 0:=rfl
theorem cmd1:z3=command 1:=rfl
theorem cmd2:z4=command 2:=rfl
theorem cmd3:z5=command 3:=rfl
theorem cmd4:z6=command 4:=rfl
theorem cmd5:z7=command 5:=rfl
theorem cmd6:z8=command 6:=rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateSchedule
section SourceSeparateChoose
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s t:St} {i j cap p b n:Nat}
def pick (b:Nat):Nat→Op
  | 0 => command b
  | n+1 => .seq (.block [.op .eq 5003 5013 (5200+b)]) (.branch 5003 (command b) (pick (b+1) n))
theorem pick_tail:z13=pick 1 5:=rfl
structure Choice (M:Mem) (i j p:Nat):Prop where
  anchor:Anchor M i j
  phase:rd M 5013=toWord p
  constants : ∀ b < 6,rd M (5200+b)=toWord b
theorem Choice.transfer (h:Choice M i j p) (hi:Inv N) (hz:N.size=M.size)
    (hf : ∀ v,v≠5003→ rd N v=rd M v):Choice N i j p:=by
  refine ⟨⟨⟨hi,hz.symm ▸ h.anchor.room,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩
  all_goals try simp (disch:=decide) only [hf,h.anchor.one,h.anchor.zero,h.anchor.sixty,
    h.anchor.row,h.anchor.col,h.anchor.width,h.phase]
  intro k hk
  exact (hf _ (Bounds.after (by decide))).trans (h.constants k hk)
def flag (b:Nat):=XIR.blk [.op .eq 5003 5013 (5200+b)]
theorem flag_ok (I:Array Word) (h:Choice s.M i j p) (hp:p≤6) (hb:b<6) :
    let t:=semXIR I (flag b) s
    Choice t.M i j p∧t.M.size=s.M.size ∧
    (∀ v,v≠5003→ rd t.M v=rd s.M v) ∧
    rd t.M 5003=if p=b then 1 else 0:=by
  let t:=semXIR I (flag b) s
  have he:toWord p=toWord b↔p=b:=by
    constructor
    · intro h
      have hx:=congrArg BitVec.toNat h
      rw [toNat_toWord (Nat.lt_of_le_of_lt hp (by decide)),toNat_toWord (Nat.lt_trans hb (by decide))] at hx
      exact hx
    · exact congrArg toWord
  have hf (v:Nat) (hv:v≠5003):rd t.M v=rd s.M v:=rd_set_ne (Ne.symm hv)
  have hi:=inv_sem I (P:=flag b) (s:=s) (by simp [flag,WF,Prim.dst]) h.anchor.inv
  have hz:=size_sem I (flag b) s
  have h5:rd t.M 5003=XOp.eq.eval (rd s.M 5013) (rd s.M (5200+b)) :=
    rd_set_self (by have:=h.anchor.room;exact Bounds.below this)
  rw [h.phase,h.constants _ hb,XOp.eval] at h5
  simp only [he] at h5
  exact ⟨h.transfer hi hz hf,hz,hf,h5⟩
attribute [local irreducible] semXIR command
theorem pick_ok (I:Array Word) (h:Choice s.M i j p) (hl:b≤p) (hu:p≤b+n)
    (hn:b+n≤6) :
    ∃ t:St,Choice t.M i j p∧t.M.size=s.M.size ∧
      (∀ v,v≠5003→ rd t.M v=rd s.M v) ∧
      semXIR I (pick b n).ir s=semXIR I (command p).ir t:=by
  induction n generalizing s b with
  | zero =>
    have hp:p=b:=by lia
    exact ⟨s,h,rfl,fun _ _ => rfl,by rw [hp,pick]⟩
  | succ n ih =>
    let u:=semXIR I (flag b) s
    obtain ⟨hc,hz,hf,h5⟩:=flag_ok (b:=b) I h (Nat.le_trans hu hn) (by lia)
    rw [pick,Op.ir,Op.ir,Op.ir,semXIR_seq,semXIR_ite]
    unfold flag at h5
    rw [h5]
    by_cases hp:p=b
    · exact ⟨u,hc,hz,hf,by rw [ite_eq_left hp,ite_eq_right (by decide:(1:Word)≠0),hp];rfl⟩
    · obtain ⟨t,ht,hk,hm,he⟩:=ih (s:=u) (b:=b+1) hc (by lia) (by lia) (by lia)
      exact ⟨t,ht,hk.trans hz,fun v hv => (hm _ hv).trans (hf _ hv),
        by rw [ite_eq_right hp,ite_eq_left rfl];exact he⟩
theorem Holds.keep {v:Side→Box} (h:Holds M v)
    (hf : ∀ z,z≠5003→ rd N z=rd M z):Holds N v:=by
  intro s
  obtain ⟨hb,hs,h₁,h₂⟩:=h s
  exact ⟨(hf _ (by unfold Source at h₁;lia)).trans hb,
    (hf _ (by unfold Source at h₂;lia)).trans hs,h₁,h₂⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateChoose
section SourceSeparatePrepared
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s t:St} {i j cap p b n:Nat} {v:Side→Box}
def plan (v:Side→Box) (p:Nat):=(schedule p).atBoxes v
def actionCode:=Op.seq (pick 0 6) perform
def Reserved (z:Nat):Prop:=z≠5003∧(z<5080∨5115<z)
structure Chosen (M N:Mem) (i j p:Nat) (v:Side→Box):Prop where
  anchor:Anchor N i j
  size:N.size=M.size
  config:((plan v p).work.shift i j).Config N
  child:Child N (plan v p).child
  keep : ∀ z,Reserved z→ rd N z=rd M z
theorem block_run (I:Array Word) (ps:List Prim) (s:St) :
    (semXIR I (Op.block ps).ir s).M=runPrims ps s.M:=rfl
attribute [local irreducible] semXIR runPrims
theorem chosen_ok (I:Array Word) (h:Choice s.M i j p) (hp:p≤6)
    (hv:Holds s.M v) (ht:((plan v p).work.shift i j).Valid s.M.size) :
    Chosen s.M (semXIR I (pick 0 6).ir s).M i j p v:=by
  obtain ⟨t,hc,hz,hf,he⟩:=pick_ok (n:=6) (b:=0) I h (Nat.zero_le _) hp (by decide)
  obtain ⟨hmove,hconf,hchild⟩:=Bundle.setup hc.anchor ((hv.keep hf).stage (schedule p)) ht
  rw [he,command,block_run]
  exact ⟨hmove.ready,hmove.size.trans hz,hconf,hchild,
    fun z he => (hmove.keep z he.2).trans (hf z he.1)⟩
def Intact (z:Nat):=Saved z∧Reserved z
structure Action (M N:Mem) (i j p:Nat) (v:Side→Box):Prop where
  live:Live N
  size:N.size=M.size
  child:Child N (plan v p).child
  result:((plan v p).work.shift i j).Result M N
  keep : ∀ z,Intact z→ rd N z=rd M z
theorem Child.keep {a:Add} (hc:Child M a)
    (hk : ∀ z,5110≤z→z≤5115→ rd N z=rd M z):Child N a :=
  ⟨(hk _ (by decide) (by decide)).trans hc.left,(hk _ (by decide) (by decide)).trans hc.right,
    (hk _ (by decide) (by decide)).trans hc.dst,(hk _ (by decide) (by decide)).trans hc.d,
    (hk _ (by decide) (by decide)).trans hc.h,(hk _ (by decide) (by decide)).trans hc.g⟩
theorem Add.Result.before {a:Add} (h:a.Result N P) (hm:Same M N) (hv:a.Valid cap) :
    a.Result M P:=by
  have hval {A:Box} (ha:65536≤A.base):A.get N=A.get M:=hm.value ha
  refine ⟨fun z hz ho => (h.keep z hz ho).trans (hm z hz),?_⟩
  intro r hr t ht
  rw [h.update r hr t ht,hval hv.left.lo,hval hv.right.lo]
theorem Trio.Result.before {t:Trio} (h:t.Result N P) (hm:Same M N) (hv:t.Valid cap) :
    t.Result M P:=by
  obtain ⟨X,Y,hx,hy,hz⟩:=h
  exact ⟨X,Y,hx.before hm hv.1,hy,hz⟩
theorem action_ok (I:Array Word) (h:Choice s.M i j p) (hp:p≤6)
    (hv:Holds s.M v) (ht:((plan v p).work.shift i j).Valid s.M.size) :
    Action s.M (semXIR I actionCode.ir s).M i j p v:=by
  let t:=semXIR I (pick 0 6).ir s
  have hc:=chosen_ok I h hp hv ht
  have hm:Same s.M t.M:=fun z hz => hc.keep z (by unfold Reserved;lia)
  obtain ⟨hl,hz,ho,hk⟩:=perform_ok (s:=t) I hc.anchor.toLive hc.config
    (by rw [show t.M.size=s.M.size from hc.size];exact ht)
  rw [actionCode,Op.ir,semXIR_seq]
  exact ⟨hl,hz.trans hc.size,hc.child.keep (fun z hz hu => hk z (by unfold Saved;lia)),
    Trio.Result.before ho hm ht,fun z hv => (hk z hv.1).trans (hc.keep z hv.2)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparatePrepared
section SourceSeparateHalve
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen Side
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {i j k n p t u:Nat} {A B C:Box}
def pool (A B C:Box) (k t:Nat):Side→Box
  | aa => A | ab => A.shift 0 k | ac => A.shift (2*k) 0 | ad => A.shift (2*k) k
  | ba => B | bb => B.shift 0 k | bc => B.shift (2*k) 0 | bd => B.shift (2*k) k
  | ca => C | cb => C.shift 0 k | cc => C.shift (2*k) 0 | cd => C.shift (2*k) k
  | temp => ⟨t,k⟩ | temp' => ⟨t+k*(2*k),k⟩
def childScratch (k t:Nat):=t+k*(2*k)+k*(2*k)
def halving:List Prim:=[.op .shr 5014 5011 3006,.op .shr 5015 5014 3006,
  .op .mul 5016 5015 5014,.op .add 5020 5012 5016,.op .add 5021 5020 5016]
structure Reduced (M:Mem) (k t:Nat):Prop where
  half:rd M 5014=toWord (2*k)
  quarter:rd M 5015=toWord k
  tmp:rd M 5012=toWord t
  tmp':rd M 5020=toWord (t+k*(2*k))
  next:rd M 5021=toWord (childScratch k t)
theorem halve (hv:Live M) (hn:rd M 5011=toWord (4*k)) (hk:4*k < 2^64)
    (ht:rd M 5012=toWord t) :
    let N:=runPrims halving M
    Kept M N 5014 5021∧Reduced N k t:=by
  have h₂:XOp.shr.eval (toWord (4*k)) 1=toWord (2*k):=by
    rw [show (1:Word)=toWord 1 from rfl,shr_toWord hk (by decide),show 4*k/2^1=2*k by lia]
  have h₁:XOp.shr.eval (toWord (2*k)) 1=toWord k:=by
    rw [show (1:Word)=toWord 1 from rfl,shr_toWord (by lia) (by decide),show 2*k/2^1=k by lia]
  have hf:Kept M (runPrims halving M) 5014 5021 :=
    blockKept _ hv.inv (by decide) (by simp [halving,Prim.dst])
  have hr:=hv.room
  have mul (a b:Word):XOp.mul.eval a b=a*b:=rfl
  have add (a b:Word):XOp.add.eval a b=a+b:=rfl
  refine ⟨hf,⟨?_,?_,?_,?_,?_⟩⟩ <;>
    simp (disch:= first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hr;decide)))
      only [halving,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
        hv.one,hn,ht,h₂,h₁,mul,add,toWord_mul',toWord_add,childScratch]
structure Section where
  base:Nat
  stride:Nat
  ul:Nat
  ur:Nat
  ll:Nat
  lr:Nat
def firstSection:Section:=⟨5005,5008,5035,5036,5037,5038⟩
def secondSection:Section:=⟨5006,6072,5039,5040,5041,5042⟩
def thirdSection:Section:=⟨5007,6068,5043,5044,6325,5046⟩
namespace Section
def code (q:Section):List Prim :=
  [.op .xor q.ul q.base 3015,.op .add q.ur q.base 5015,.op .mul 5016 q.stride 5014,
   .op .add q.ll q.base 5016,.op .add q.lr q.ll 5015]
def Target (v:Nat):=(5035≤v∧v≤5046)∨v=6325
def valid (q:Section):=5005≤q.base∧q.base≤5007 ∧
  (q.stride=5008∨q.stride=6068∨q.stride=6072) ∧
  Target q.ul∧Target q.ur∧Target q.ll∧Target q.lr ∧
  q.ul≠q.ur∧q.ul≠q.ll∧q.ul≠q.lr∧q.ur≠q.ll∧q.ur≠q.lr∧q.ll≠q.lr
def away (q:Section) (z:Nat):=z≠q.ul∧z≠q.ur∧z≠q.ll∧z≠q.lr∧z≠5016
structure Stored (q:Section) (M:Mem) (A:Box) (k:Nat):Prop where
  ul:rd M q.ul=toWord A.base
  ur:rd M q.ur=toWord (A.base+k)
  ll:rd M q.ll=toWord (A.base+A.stride*(2*k))
  lr:rd M q.lr=toWord (A.base+A.stride*(2*k)+k)
structure Change (q:Section) (M N:Mem):Prop where
  inv:Inv N
  size:N.size=M.size
  keep : ∀ z,q.away z→ rd N z=rd M z
variable {q:Section}
theorem Target.range (h:Target i):5016≤ i ∧ i≤6325:=by unfold Target at h;lia
theorem Target.fits (h:Target i) (hr:65536≤M.size):i<M.size:=
  Nat.lt_of_le_of_lt h.range.2 (Bounds.below hr (i:=6325))
theorem Target.misses (h:Target i) (hj:¬Target j):i≠j:=fun e => hj (e ▸ h)
theorem valid.away_of_not_target (hq:q.valid) (hi:¬Target i) (h16:i≠5016) : q.away i:=by
  obtain ⟨_,_,_,hu,hv,hl,hr,_⟩:=hq
  exact ⟨(hu.misses hi).symm,(hv.misses hi).symm,(hl.misses hi).symm,(hr.misses hi).symm,h16⟩
theorem split (hv:Live M) (hq:q.valid) (h₁:rd M q.base=toWord A.base)
    (h₂:rd M q.stride=toWord A.stride) (h₃:rd M 5014=toWord (2*k))
    (h₄:rd M 5015=toWord k) :
    let N:=runPrims q.code M
    q.Change M N∧q.Stored N A k:=by
  have hr:=hv.room
  obtain ⟨_,hb,hs,hul,hur,hll,hlr,h₁₂,h₁₃,h₁₄,h₂₃,h₂₄,h₃₄⟩:=hq
  have hbase:¬Target q.base:=by unfold Target;clear * - hb;lia
  have hstride:¬Target q.stride:=by unfold Target;clear * - hs;lia
  have hc:5016≠q.base:=(Nat.lt_of_le_of_lt hb (by decide : 5007<5016)).ne'
  have hk:Kept M (runPrims q.code M) 5016 6325 :=
    blockKept _ hv.inv (by decide) (by
      simp [code,Prim.dst];exact ⟨hul.range,hur.range,hll.range,hlr.range⟩)
  refine ⟨⟨hk.inv,hk.size,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · intro v hx
    obtain ⟨a,b,c,d,e⟩:=hx
    apply rd_runPrims_of_not_writes
    simp [code,Prim.dst];exact ⟨a.symm,b.symm,e.symm,c.symm,d.symm⟩
  all_goals
    simp (disch:= first
      | decide | assumption | (apply Ne.symm;assumption)
      | (apply Target.misses;assumption;first | assumption | unfold Target;decide)
      | (apply Ne.symm;apply Target.misses;assumption;unfold Target;decide)
      | ((try simp only [size_set]);first | refine Bounds.below hr ?_;decide | refine Target.fits ?_ hr;assumption))
      only [code,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,XOp.eval,
        hv.zero,h₁,h₂,h₃,h₄,word_xor_zero,toWord_add,toWord_mul']
end Section
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateHalve
section SourceSeparateMap
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen Side
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {i j k n p t u:Nat} {A B C:Box}
def Avoid (z:Nat):Prop:=(z < 5014∨5021 < z)∧(z < 5035∨5046 < z)∧z≠6325
structure FrameData (M:Mem) (A B C:Box) (k t:Nat):Prop where
  live:Live M
  a:rd M 5005=toWord A.base
  b:rd M 5006=toWord B.base
  c:rd M 5007=toWord C.base
  d:rd M 5008=toWord A.stride
  h:rd M 6072=toWord B.stride
  g:rd M 6068=toWord C.stride
  scratch:rd M 5012=toWord t
  width:rd M 5011=toWord (4*k)
structure Area (M N:Mem):Prop where
  inv:Inv N
  size:N.size=M.size
  keep : ∀ v,Avoid v→ rd N v=rd M v
theorem Area.compose (h₁:Area M N) (h₂:Area N P):Area M P :=
  ⟨h₂.inv,h₂.size.trans h₁.size,fun v hv => (h₂.keep v hv).trans (h₁.keep v hv)⟩
theorem Area.live (h₁:Area M N) (h₂:Live M):Live N:=by
  refine ⟨h₁.inv,h₁.size.symm ▸ h₂.room,?_,?_,?_⟩
  all_goals simp (disch:=unfold Avoid;decide) only [h₁.keep,h₂.one,h₂.zero,h₂.sixty]
theorem Area.push (h:Area M N) (hf:FrameData M A B C k t):FrameData N A B C k t:=by
  refine ⟨h.live hf.live,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch:=unfold Avoid;decide) only [h.keep,hf.a,hf.b,hf.c,hf.d,hf.h,hf.g,hf.scratch,hf.width]
theorem Area.choice (h:Area M N) (hc:Choice M i j p):Choice N i j p:=by
  refine ⟨⟨h.live hc.anchor.toLive,?_,?_,?_⟩,?_,?_⟩
  all_goals try simp (disch:=unfold Avoid;decide) only [h.keep,hc.anchor.row,hc.anchor.col,
    hc.anchor.width,hc.phase]
  intro z hz
  exact (h.keep _ (by unfold Avoid;omega)).trans (hc.constants z hz)
theorem Section.Change.area {q:Section} (h:q.Change M N) (hq:q.valid):Area M N:=by
  refine ⟨h.inv,h.size,fun v hv => h.keep _ ?_⟩
  unfold Avoid at hv
  exact hq.away_of_not_target (by unfold Section.Target;lia) (by lia)
theorem Section.Change.reduce {q:Section} (h:q.Change M N) (hq:q.valid)
    (hr:Reduced M k t):Reduced N k t:=by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals simp (disch:=apply hq.away_of_not_target;unfold Section.Target;decide;decide) only
    [h.keep,hr.half,hr.quarter,hr.tmp,hr.tmp',hr.next]
theorem Section.Stored.keep {q q':Section} (h:q.Stored M A k) (hc:q'.Change M N)
    (h₀:q'.away q.ul) (h₁:q'.away q.ur) (h₂:q'.away q.ll) (h₃:q'.away q.lr) :
    q.Stored N A k :=
  ⟨(hc.keep _ h₀).trans h.ul,(hc.keep _ h₁).trans h.ur,
    (hc.keep _ h₂).trans h.ll,(hc.keep _ h₃).trans h.lr⟩
theorem holds_of_store (h:FrameData M A B C k t) (hr:Reduced M k t)
    (ha:firstSection.Stored M A k) (hb:secondSection.Stored M B k)
    (hc:thirdSection.Stored M C k):Holds M (pool A B C k t):=by
  have h₁:=ha.ul;have h₂:=ha.ur;have h₃:=ha.ll;have h₄:=ha.lr
  have h₅:=hb.ul;have h₆:=hb.ur;have h₇:=hb.ll;have h₈:=hb.lr
  have h₉:=hc.ul;have h₁₀:=hc.ur;have h₁₁:=hc.ll;have h₁₂:=hc.lr
  simp only [firstSection,secondSection,thirdSection] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  intro u
  cases u <;> refine ⟨?_,?_,by unfold Source;simp only [src];decide,
    by unfold Source;simp only [src];decide⟩ <;>
    simp only [pool,src,Box.shift,Box.atWord,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.mul_comm,
      h.d,h.h,h.g,hr.tmp,hr.tmp',hr.quarter,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂]
def mapCode:=halving ++ firstSection.code ++ secondSection.code ++ thirdSection.code
attribute [local irreducible] runPrims
theorem map_ok (h:FrameData M A B C k t) (hk:4*k < 2^64) :
    let N:=runPrims mapCode M
    Area M N∧Reduced N k t∧Holds N (pool A B C k t):=by
  have va:firstSection.valid:=by unfold firstSection Section.valid Section.Target;decide
  have vb:secondSection.valid:=by unfold secondSection Section.valid Section.Target;decide
  have vc:thirdSection.valid:=by unfold thirdSection Section.valid Section.Target;decide
  obtain ⟨hg,hg'⟩:=halve h.live h.width hk h.scratch
  have h₀:Area M (runPrims halving M):=⟨hg.inv,hg.size,fun v hv => hg.keep v hv.1⟩
  have h':=h₀.push h
  obtain ⟨hx,sa⟩:=Section.split (A:=A) h'.live va h'.a h'.d hg'.half hg'.quarter
  have hr:=hx.reduce va hg'
  have h₁:=h₀.compose (hx.area va)
  have hy:=h₁.push h
  obtain ⟨hy',sb⟩:=Section.split (A:=B) hy.live vb hy.b hy.h hr.half hr.quarter
  have hr':=hy'.reduce vb hr
  have h₂:=h₁.compose (hy'.area vb)
  have hz:=h₂.push h
  obtain ⟨hz',sc⟩:=Section.split (A:=C) hz.live vc hz.c hz.g hr'.half hr'.quarter
  have h₃:=h₂.compose (hz'.area vc)
  have hr'':=hz'.reduce vc hr'
  simp only [mapCode,runPrims_append]
  refine ⟨h₃,hr'',holds_of_store (h₃.push h) hr'' ?_ ?_ sc⟩
  · refine Section.Stored.keep ?_ hz' ?_ ?_ ?_ ?_
    · apply sa.keep hy' <;> unfold Section.away firstSection secondSection <;> decide
    all_goals unfold Section.away firstSection thirdSection;decide
  · apply sb.keep hz' <;> unfold Section.away secondSection thirdSection <;> decide
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateMap
section SourceSeparateAct
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen Side
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {i j k n p t u:Nat} {A B C:Box}
def post:Op := .seq (.block [.op .add 5071 5071 5232,.op .eq 5003 5071 5015])
  (.seq (.branch 5003 z23 z1) (.seq (.block [.op .eq 5003 5070 5014]) (.branch 5003 z25 z26)))
def operate (I:Array Word) (s:St) :=
  semXIR I actionCode.ir (semXIR I (.blk mapCode) s)
theorem blk_end (I:Array Word) (s:St) (ps qs:List Prim) :
    semXIR I (.blk (ps ++ qs)) s=semXIR I (.blk qs) (semXIR I (.blk ps) s):=by
  simp only [semXIR,runPrims_append]
def preRaw:Op := .seq (.seq (.seq (.block (mapCode ++ [.op .eq 5003 5013 5200]))
  (.branch 5003 z2 z13)) (.seq (.branch 5086 z16 z1) (.branch 5093 z19 z1)))
  (.seq (.seq (.branch 5100 z22 z1) (.block [.op .add 5071 5071 5232,.op .eq 5003 5071 5015]))
    (.seq (.branch 5003 z23 z1) (.seq (.block [.op .eq 5003 5070 5014]) (.branch 5003 z25 z26))))
theorem split_repr:z27=preRaw:=rfl
attribute [local irreducible] semXIR runPrims
theorem split_eq (I:Array Word) (s:St) :
    semXIR I z27.ir s=semXIR I post.ir (operate I s):=by
  rw [split_repr,preRaw,operate,actionCode,pick,cmd0,pick_tail]
  simp only [post,perform,action,Op.ir,semXIR_seq,blk_end]
def WorkReg (v:Nat):Prop:=Intact v∧Avoid v
structure Operated (M N:Mem) (i j p k t:Nat) (A B C:Box):Prop where
  live:Live N
  size:N.size=M.size
  reduced:Reduced N k t
  child:Child N (plan (pool A B C k t) p).child
  result:((plan (pool A B C k t) p).work.shift i j).Result M N
  keep : ∀ z,WorkReg z→ rd N z=rd M z
theorem operated (I:Array Word) (h:FrameData s.M A B C k t) (hk:4*k < 2^64)
    (hc:Choice s.M i j p) (hp:p≤6)
    (hv:((plan (pool A B C k t) p).work.shift i j).Valid s.M.size) :
    Operated s.M (operate I s).M i j p k t A B C:=by
  let u:=semXIR I (.blk mapCode) s
  have he:u.M=runPrims mapCode s.M:=block_run I mapCode s
  have hm:Area s.M u.M∧Reduced u.M k t∧Holds u.M (pool A B C k t):=by
    rw [he];exact map_ok h hk
  have hr:=hm.2.1
  have ho:=action_ok (s:=u) I (hm.1.choice hc) hp hm.2.2 (by rw [hm.1.size];exact hv)
  have hs:Same s.M u.M:=fun z hz => hm.1.keep z (by unfold Avoid;omega)
  refine ⟨ho.live,ho.size.trans hm.1.size,?_,ho.child,ho.result.before hs hv,
    fun z hz => (ho.keep z hz.1).trans (hm.1.keep z hz.2)⟩
  change Reduced (semXIR I actionCode.ir u).M k t
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals simp (disch:= unfold Intact Saved Reserved;decide) only [ho.keep,
    hr.half,hr.quarter,hr.tmp,hr.tmp',hr.next]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateAct
section SourceSeparateSave
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {i j p v:Nat} {xs:List Nat}
def Sender (v:Nat):=2560≤v∧v≤6399∧v≠5004
def write (I:Array Word) (s:St) (v:Nat):=semXIR I (.store 5004 v) s
def advWrite (I:Array Word) (s:St) (v:Nat):=semXIR I adv (write I s v)
def save (I:Array Word):List Nat→St→St
  | [],s => s
  | v::xs,s => save I xs (advWrite I s v)
structure Stored (M N:Mem) (p v:Nat):Prop where
  ptr:Ptr N p
  size:N.size=M.size
  value:rd N p=rd M v
  keep : ∀ z,z≠4→z≠p→ rd N z=rd M z
theorem write_ok (I:Array Word) (hp:Ptr s.M p) (hv:Sender v) (hh:p < 65536) :
    Stored s.M (write I s v).M p v:=by
  have hm:=hp.room
  have hl:=hp.base
  obtain ⟨hw,hk,hi⟩:=store_sem I s hp.inv (p:=5004) (v:=v) (by decide)
    (by unfold Sender at hv;unfold cTmp;exact Bounds.above hv.1) hp.ptr (by unfold regs;exact Nat.le_trans (by decide) hl) (Nat.lt_trans hh (by decide)) (Nat.lt_of_lt_of_le hh hm)
  have hz:=size_sem I (.store 5004 v) s
  exact ⟨⟨hi,hz.symm ▸ hm,(hk _ (Bounds.apart hl) (by decide)).trans hp.one,
    (hk _ (Bounds.apart hl) (by decide)).trans hp.ptr,hl⟩,hz,hw,fun z hv hz => hk _ hz hv⟩
theorem plus_ptr (I:Array Word) (hp:Ptr s.M p) :
    let t:=semXIR I adv s
    Ptr t.M (p+1)∧t.M.size=s.M.size ∧ ∀ z,z≠5004→ rd t.M z=rd s.M z:=by
  have hm:=hp.room
  have hz:=size_sem I adv s
  have hi:=inv_sem I (s:=s) (P:=adv) (by simp [adv,WF,Prim.dst]) hp.inv
  have hf (z:Nat) (hv:z≠5004):rd (semXIR I adv s).M z=rd s.M z :=
    rd_set_ne (Ne.symm hv)
  have ht:rd (semXIR I adv s).M 5004=rd s.M 5004 + rd s.M 3006:=rd_set_self (Bounds.below hm)
  rw [hp.ptr,hp.one] at ht
  exact ⟨⟨hi,hz.symm ▸ hm,(hf _ (by decide)).trans hp.one,ht.trans (toWord_add p 1),
    by have:=hp.base;exact Bounds.step this⟩,hz,hf⟩
structure SavedList (M N:Mem) (p:Nat) (xs:List Nat):Prop where
  ptr:Ptr N (p+xs.length)
  size:N.size=M.size
  values : ∀ i (hi:i < xs.length),rd N (p+i)=rd M xs[i]
  keep : ∀ z,z≠4→z≠5004→(z < p∨p+xs.length≤z)→ rd N z=rd M z
attribute [local irreducible] semXIR write advWrite
theorem save_ok (I:Array Word) (hp:Ptr s.M p) (hh:p+xs.length≤65536)
    (hv : ∀ v∈xs,Sender v):SavedList s.M (save I xs s).M p xs:=by
  induction xs generalizing p s with
  | nil => exact ⟨hp,rfl,fun i hi => absurd hi (Nat.not_lt_zero i),fun _ _ _ _ => rfl⟩
  | cons v xs ih =>
    have hb:=hp.base
    rw [List.length_cons] at hh
    have hw:=write_ok I hp (hv v List.mem_cons_self) (by lia)
    obtain ⟨hq,hz,hk⟩:=plus_ptr (s:=write I s v) I hw.ptr
    let u:=semXIR I adv (write I s v)
    have hs:=ih (s:=u) hq (by lia) (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    rw [save,advWrite]
    refine ⟨by rw [List.length_cons,show p+(xs.length+1)=p+1+xs.length by lia];exact hs.ptr,
      hs.size.trans (hz.trans hw.size),?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        exact (hs.keep p (Bounds.above hb) (Bounds.above hb) (.inl (Nat.lt_succ_self _))).trans
          ((hk _ (Bounds.above hb)).trans hw.value)
      | succ i =>
        have hi':i < xs.length:=by simpa using hi
        have hh':=hv xs[i] (List.mem_cons_of_mem _ (List.getElem_mem hi'))
        unfold Sender at hh'
        rw [List.getElem_cons_succ,show p+(i+1)=p+1+i by lia,hs.values i hi']
        exact (hk _ hh'.2.2).trans (hw.keep _ (Bounds.above hh'.1) (by lia))
    · intro z h₄ h₅ ho
      rw [List.length_cons] at ho
      exact (hs.keep _ h₄ h₅ (by lia)).trans ((hk z h₅).trans (hw.keep _ h₄ (by lia)))
def childRegs:List Nat:=[5110,5111,5112,5113,5114,5115,5014,5021,3015,3015,3015]
theorem save_child (I:Array Word) (hp:Ptr s.M p) (hh:p+11≤65536) :
    SavedList s.M (save I childRegs s).M p childRegs :=
  save_ok I hp hh (by simp [childRegs,Sender])
def z25start:=Op.seq (.block [.op .eq 5003 5013 5206]) (.seq (.branch 5003 z1 z24)
  (.block [.op .xor 5004 5000 3015]))
theorem z25_eq (I:Array Word) (s:St) :
    semXIR I z25.ir s=save I childRegs (semXIR I z25start.ir s):=by
  simp only [z25,z25start,Op.ir,semXIR_seq,childRegs,save,advWrite,write,adv]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateSave
section SourceSeparateStackWrites
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p:Nat}
structure Pointers (M:Mem) (sp:Nat):Prop extends Live M where
  stack:rd M 5000=toWord sp
  low:6400≤sp
  fits:sp+23≤65536
  seven:rd M 5207=7
  nine:rd M 5209=9
  twelve:rd M 5212=12
def mark:XIR := .blk [.op .add 5004 5000 5207,.op .add 5004 5004 3006,.op .add 5013 5013 3006]
def bump:XIR := .blk [.op .add 5000 5000 5212]
def seek:XIR := .blk [.op .add 5004 5000 5209]
theorem mark_ok (I:Array Word) (h:Pointers s.M sp) (hp:rd s.M 5013=toWord p) :
    let t:=semXIR I mark s
    Ptr t.M (sp+8)∧t.M.size=s.M.size∧rd t.M 5013=toWord (p+1) ∧
    ∀ z,z≠5004→z≠5013→ rd t.M z=rd s.M z:=by
  have hi:=inv_sem I (P:=mark) (s:=s) (by simp [mark,WF,Prim.dst]) h.inv
  have hz:=size_sem I mark s
  have hr:=h.room
  refine ⟨⟨hi,hz.symm ▸ hr,?_,?_,by have:=h.low;exact Bounds.step this⟩,hz,?_,fun z hv hw => ?_⟩ <;>
    simp (disch:= first | decide | ((try simp only [size_set]);omega))
      only [mark,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
        rd_set_ne,rd_set_self,h.one,h.seven,hp,h.stack]
  · rw [show (7:Word)=toWord 7 from rfl,show (1:Word)=toWord 1 from rfl,toWord_add,toWord_add]
  · exact toWord_add p 1
theorem bump_ok (I:Array Word) (hi:Inv s.M) (hr:65536≤s.M.size)
    (hs:rd s.M 5000=toWord sp) (h₁₂:rd s.M 5212=12) :
    let t:=semXIR I bump s
    Inv t.M∧t.M.size=s.M.size∧rd t.M 5000=toWord (sp+12) ∧
    ∀ z,z≠5000→ rd t.M z=rd s.M z:=by
  have h:rd (semXIR I bump s).M 5000=rd s.M 5000 + rd s.M 5212:=rd_set_self (Bounds.below hr)
  rw [hs,h₁₂] at h
  exact ⟨inv_sem I (s:=s) (P:=bump) (by simp [bump,WF,Prim.dst]) hi,
    size_sem I _ _,h.trans (toWord_add sp 12),fun _ hv => rd_set_ne (Ne.symm hv)⟩
theorem seek_ok (I:Array Word) (h:Pointers s.M sp) :
    let t:=semXIR I seek s
    Ptr t.M (sp+9)∧t.M.size=s.M.size ∧ ∀ z,z≠5004→ rd t.M z=rd s.M z:=by
  have hi:=inv_sem I (P:=seek) (s:=s) (by simp [seek,WF,Prim.dst]) h.inv
  have hz:=size_sem I seek s
  have hr:=h.room
  have hf (z:Nat) (hv:z≠5004):rd (semXIR I seek s).M z=rd s.M z:=rd_set_ne (Ne.symm hv)
  have hx:rd (semXIR I seek s).M 5004=rd s.M 5000 + rd s.M 5209:=rd_set_self (Bounds.below hr)
  rw [h.stack,h.nine] at hx
  exact ⟨⟨hi,hz.symm ▸ hr,(hf _ (by decide)).trans h.one,hx.trans (toWord_add sp 9),
    by have:=h.low;exact Bounds.step this⟩,hz,hf⟩
def Steady (sp z:Nat):Prop:=z≠4∧z≠5004∧z≠sp+9∧z≠sp+10
structure Resumed (M N:Mem) (sp:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  row:rd N (sp+9)=rd M 5070
  col:rd N (sp+10)=rd M 5071
  keep : ∀ z,Steady sp z→ rd N z=rd M z
structure Pushed (M N:Mem) (sp p:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  stack:rd N 5000=toWord (sp+12)
  phase:rd N (sp+8)=toWord (p+1)
  row:rd N (sp+9)=0
  col:rd N (sp+10)=0
  keep : ∀ z,Steady sp z→z≠5000→z≠5013→z≠sp+8→ rd N z=rd M z
theorem z24_eq (I:Array Word) (s:St) :
    semXIR I z24.ir s=semXIR I bump (write I (save I [5013,3015] (semXIR I mark s)) 3015):=by
  simp only [z24,Op.ir,semXIR_seq,bump,mark,write,save,advWrite,adv]
theorem z26_eq (I:Array Word) (s:St) :
    semXIR I z26.ir s=write I (save I [5070] (semXIR I seek s)) 5071:=by
  simp only [z26,Op.ir,semXIR_seq,write,save,advWrite,adv,seek]
attribute [local irreducible] semXIR save write
theorem z26_ok (I:Array Word) (h:Pointers s.M sp) :
    Resumed s.M (semXIR I z26.ir s).M sp:=by
  have hlo:=h.low
  have hhi:=h.fits
  obtain ⟨hp,hz,hk⟩:=seek_ok I h
  have ht:=save_ok (xs:=[5070]) (s:=semXIR I seek s) I hp
    (by simp;lia) (by simp [Sender])
  let u:=save I [5070] (semXIR I seek s)
  have hw:=write_ok (v:=5071) (s:=u) (p:=sp+10) I ht.ptr (by unfold Sender;decide) (by lia)
  rw [z26_eq]
  refine ⟨hw.ptr.inv,hw.size.trans (ht.size.trans hz),?_,?_,?_⟩
  · exact (hw.keep (sp+9) (Bounds.above (Bounds.step hlo)) (by lia)).trans
      ((ht.values 0 (by decide)).trans (hk _ (by decide)))
  · exact hw.value.trans ((ht.keep 5071 (by decide) (by decide) (.inl (Nat.lt_of_lt_of_le (by decide) (Bounds.step hlo)))).trans (hk _ (by decide)))
  · intro z hv
    unfold Steady at hv
    exact (hw.keep z hv.1 (hv.2.2.2)).trans ((ht.keep z hv.1 hv.2.1
      (by simp only [List.length_cons,List.length_nil];lia)).trans (hk z hv.2.1))
theorem z24_ok (I:Array Word) (h:Pointers s.M sp) (hp:rd s.M 5013=toWord p) :
    Pushed s.M (semXIR I z24.ir s).M sp p:=by
  have hlo:=h.low
  have hhi:=h.fits
  obtain ⟨hq,hz,hk,hf⟩:=mark_ok I h hp
  have ht:=save_ok (xs:=[5013,3015]) (s:=semXIR I mark s) I hq
    (by simp;lia) (by simp [Sender])
  let u:=save I [5013,3015] (semXIR I mark s)
  let v:=write I u 3015
  have hw:=write_ok (v:=3015) (s:=u) (p:=sp+10) I ht.ptr (by unfold Sender;decide) (by lia)
  have keep (z:Nat) (hv:Steady sp z) (h₁:z≠5013) (h₂:z≠sp+8):rd v.M z=rd s.M z:=by
    unfold Steady at hv
    exact (hw.keep z hv.1 (hv.2.2.2)).trans ((ht.keep z hv.1 hv.2.1
      (by simp only [List.length_cons,List.length_nil];lia)).trans (hf z hv.2.1 h₁))
  obtain ⟨hi,hz',hs,hk'⟩:=bump_ok (s:=v) I hw.ptr.inv hw.ptr.room
    ((keep 5000 (by unfold Steady;lia) (by decide) (Bounds.apart (Bounds.step hlo))).trans h.stack)
    ((keep 5212 (by unfold Steady;lia) (by decide) (Bounds.apart (Bounds.step hlo))).trans h.twelve)
  rw [z24_eq]
  refine ⟨hi,hz'.trans (hw.size.trans (ht.size.trans hz)),hs,?_,?_,?_,
    fun z h₀ h₁ h₂ h₃ => (hk' z h₁).trans (keep z h₀ h₂ h₃)⟩
  · exact (hk' (sp+8) (Bounds.above (Bounds.step hlo))).trans ((hw.keep _ (Bounds.above (Bounds.step hlo)) (by lia)).trans
      ((ht.values 0 (by decide)).trans hk))
  · exact (hk' (sp+9) (Bounds.above (Bounds.step hlo))).trans ((hw.keep _ (Bounds.above (Bounds.step hlo)) (by lia)).trans
      ((ht.values 1 (by decide)).trans ((hf _ (by decide) (by decide)).trans h.zero)))
  · exact (hk' (sp+10) (Bounds.above (Bounds.step hlo))).trans (hw.value.trans ((ht.keep _ (by decide) (by decide)
      (.inl (Nat.lt_of_lt_of_le (by decide) (Bounds.step hlo)))).trans ((hf _ (by decide) (by decide)).trans h.zero)))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateStackWrites
section SourceSeparateEnter
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p z:Nat}
def nextSp (sp p:Nat):=if p=6 then sp else sp+12
def Earlier (sp z:Nat):Prop:=Steady sp z∧z≠5000∧z≠5003∧z≠5013∧z≠sp+8
structure Jumped (M N:Mem) (sp p:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  step:rd N 5000=toWord (nextSp sp p)
  parent:p≠6→ rd N (sp+8)=toWord (p+1)∧rd N (sp+9)=0∧rd N (sp+10)=0
  keep : ∀ z,Earlier sp z→ rd N z=rd M z
theorem flag6 (I:Array Word) (h:Pointers s.M sp)
    (hp:rd s.M 5013=toWord p) (h6:rd s.M 5206=6) (hu:p≤6) :
    let t:=semXIR I (flag 6) s
    Pointers t.M sp∧t.M.size=s.M.size∧rd t.M 5013=toWord p ∧
    (∀ z,z≠5003→ rd t.M z=rd s.M z)∧rd t.M 5003=if p=6 then 1 else 0:=by
  have hi:=inv_sem I (P:=flag 6) (s:=s) (by simp [flag,WF,Prim.dst]) h.inv
  have hz:=size_sem I (flag 6) s
  have hr:=h.room
  have he:toWord p=6↔p=6:=by
    constructor
    · intro he;rw [← toNat_toWord (by exact Nat.lt_of_le_of_lt hu (by decide):p < 2^64),he];rfl
    · intro he;subst p;rfl
  have hv (z:Nat) (hz:z≠5003):rd (semXIR I (flag 6) s).M z=rd s.M z :=
    rd_set_ne (Ne.symm hz)
  have hs:rd (semXIR I (flag 6) s).M 5003=XOp.eq.eval (rd s.M 5013) (rd s.M 5206) :=
    rd_set_self (Bounds.below hr)
  simp only [hp,h6,XOp.eval,he] at hs
  exact ⟨⟨⟨hi,hz.symm ▸ hr,(hv _ (by decide)).trans h.one,(hv _ (by decide)).trans h.zero,
    (hv _ (by decide)).trans h.sixty⟩,(hv _ (by decide)).trans h.stack,h.low,h.fits,
    (hv _ (by decide)).trans h.seven,(hv _ (by decide)).trans h.nine,
    (hv _ (by decide)).trans h.twelve⟩,hz,(hv _ (by decide)).trans hp,hv,hs⟩
def jumpTo (I:Array Word) (s:St):=semXIR I (Op.branch 5003 z1 z24).ir (semXIR I (flag 6) s)
attribute [local irreducible] semXIR
theorem jumpTo_ok (I:Array Word) (h:Pointers s.M sp)
    (hp:rd s.M 5013=toWord p) (h6:rd s.M 5206=6) (hu:p≤6) :
    Jumped s.M (jumpTo I s).M sp p:=by
  obtain ⟨ht,hz,hp',hk,hf⟩:=flag6 I h hp h6 hu
  rw [jumpTo,Op.ir,semXIR_ite,hf]
  by_cases he:p=6
  · rw [ite_eq_left he,ite_eq_right (by decide:(1:Word)≠0),idle_ok I ht.toLive]
    exact ⟨ht.inv,hz,by rw [nextSp,ite_eq_left he];exact ht.stack,
      fun hx => False.elim (hx he),fun z hv => hk z hv.2.2.1⟩
  · rw [ite_eq_right he,ite_eq_left rfl]
    have hb:=z24_ok (s:=semXIR I (flag 6) s) I ht hp'
    refine ⟨hb.inv,hb.size.trans hz,by rw [nextSp,ite_eq_right he];exact hb.stack,
      fun _ => ⟨hb.phase,hb.row,hb.col⟩,?_⟩
    intro z hv
    obtain ⟨ha,hb',hc,hd,hk'⟩:=hv
    exact (hb.keep z ha hb' hd hk').trans (hk _ hc)
structure Ready (M N:Mem) (sp p:Nat):Prop extends Jumped M N sp p where
  ptr:Ptr N (nextSp sp p)
theorem z25begin_eq (I:Array Word) (s:St) :
    semXIR I z25start.ir s=semXIR I endX (jumpTo I s):=by
  simp only [jumpTo,endX,z25start,Op.ir,semXIR_seq,flag]
theorem begin_ok (I:Array Word) (h:Pointers s.M sp)
    (hp:rd s.M 5013=toWord p) (h6:rd s.M 5206=6) (hu:p≤6) :
    Ready s.M (semXIR I z25start.ir s).M sp p:=by
  let t:=jumpTo I s
  rw [z25begin_eq]
  have hr:=jumpTo_ok I h hp h6 hu
  have hm:65536≤t.M.size:=hr.size.symm ▸ h.room
  obtain ⟨ht,hk⟩:=end_ok I t hm
  have hi:=inv_sem I (P:=endX) (s:=t) (by simp [endX,WF,Prim.dst]) hr.inv
  have hz:=size_sem I endX t
  have hb:=h.low
  have hf (z:Nat) (hv:Earlier sp z):rd (semXIR I endX t).M z=rd s.M z :=
    (hk z hv.1.2.1).trans (hr.keep z hv)
  have h₀:rd t.M 3015=0:=(hr.keep _ (by unfold Earlier Steady;lia)).trans h.zero
  have h₅:rd t.M 5000=toWord (nextSp sp p):=hr.step
  rw [h₅,h₀,word_xor_zero] at ht
  refine ⟨⟨hi,hz.trans hr.size,(hk _ (by decide)).trans h₅,?_,hf⟩,
    ⟨hi,hz.symm ▸ hm,(hf 3006 (by unfold Earlier Steady;lia)).trans h.one,ht,
      by unfold nextSp;split <;> lia⟩⟩
  intro hx
  obtain ⟨h₁,h₂,h₃⟩:=hr.parent hx
  exact ⟨(hk _ (Bounds.above (Bounds.step hb))).trans h₁,(hk _ (Bounds.above (Bounds.step hb))).trans h₂,(hk _ (Bounds.above (Bounds.step hb))).trans h₃⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateEnter
section SourceSeparateEnterChild
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 560000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n:Nat} {a:Add} {A B C:Box}
structure At (M:Mem) (sp n t p i j:Nat) (A B C:Box):Prop where
  args:Args M sp A.base A.stride B.base B.stride C.base C.stride
  dim:rd M (sp+6)=toWord n
  scratch:rd M (sp+7)=toWord t
  phase:rd M (sp+8)=toWord p
  row:rd M (sp+9)=toWord i
  col:rd M (sp+10)=toWord j
structure Entered (M N:Mem) (sp p k t:Nat) (a:Add):Prop where
  inv:Inv N
  size:N.size=M.size
  stack:rd N 5000=toWord (nextSp sp p)
  child:At N (nextSp sp p) (2*k) (childScratch k t) 0 0 0 a.left a.right a.dst
  parent:p≠6→ rd N (sp+8)=toWord (p+1)∧rd N (sp+9)=0∧rd N (sp+10)=0
  keep : ∀ z,Earlier sp z→(z < nextSp sp p∨nextSp sp p + 11≤z)→ rd N z=rd M z
theorem Ready.arg (h:Ready M N sp p) (hs:6400≤sp) (z:Nat)
    (hl:2560≤z) (hu:z≤6399) (ha:z≠5000) (hb:z≠5003)
    (hc:z≠5004) (hd:z≠5013):rd N z=rd M z :=
  h.keep _ (by unfold Earlier Steady;lia)
theorem Ready.frame (h:Ready M N sp p) (hs:6400≤sp)
    (hz:rd M 3015=0) (hr:Reduced M k t) (hc:Child M a)
    (hw:SavedList N P (nextSp sp p) childRegs) :
    At P (nextSp sp p) (2*k) (childScratch k t) 0 0 0 a.left a.right a.dst:=by
  have hf:=h.arg hs
  have hzero:=(hf 3015 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hz
  refine ⟨⟨(hw.values 0 (by decide)).trans ?_,(hw.values 1 (by decide)).trans ?_,
    (hw.values 2 (by decide)).trans ?_,(hw.values 3 (by decide)).trans ?_,
    (hw.values 4 (by decide)).trans ?_,(hw.values 5 (by decide)).trans ?_⟩,
    (hw.values 6 (by decide)).trans ?_,(hw.values 7 (by decide)).trans ?_,
    (hw.values 8 (by decide)).trans hzero,(hw.values 9 (by decide)).trans hzero,
    (hw.values 10 (by decide)).trans hzero⟩
  all_goals simp (disch:=decide) only [childRegs,List.getElem_cons_zero,List.getElem_cons_succ,
    hf,hc.left,hc.right,hc.dst,hc.d,hc.h,hc.g,hr.half,hr.next]
attribute [local irreducible] semXIR save
theorem child_ok (I:Array Word) (h:Pointers s.M sp)
    (hp:rd s.M 5013=toWord p) (h6:rd s.M 5206=6) (hu:p≤6)
    (hr:Reduced s.M k t) (hc:Child s.M a) :
    Entered s.M (semXIR I z25.ir s).M sp p k t a:=by
  have hs:=h.low
  have ht:=h.fits
  have hx:=begin_ok I h hp h6 hu
  have hw:=save_child (s:=semXIR I z25start.ir s) I hx.ptr (by unfold nextSp;split <;> lia)
  rw [z25_eq]
  refine ⟨hw.ptr.inv,hw.size.trans hx.size,
    (hw.keep 5000 (by decide) (by decide) (by left;unfold nextSp;split <;> lia)).trans hx.step,
    hx.frame hs h.zero hr hc hw,?_,?_⟩
  · intro he
    obtain ⟨h₁,h₂,h₃⟩:=hx.parent he
    exact ⟨(hw.keep _ (Bounds.above (Bounds.step hs)) (Bounds.above (Bounds.step hs)) (by left;rw [nextSp,ite_eq_right he];lia)).trans h₁,
      (hw.keep _ (Bounds.above (Bounds.step hs)) (Bounds.above (Bounds.step hs)) (by left;rw [nextSp,ite_eq_right he];lia)).trans h₂,
      (hw.keep _ (Bounds.above (Bounds.step hs)) (Bounds.above (Bounds.step hs)) (by left;rw [nextSp,ite_eq_right he];lia)).trans h₃⟩
  · intro v hv hsp
    exact (hw.keep v hv.1.1 hv.1.2.1 hsp).trans (hx.keep v hv)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateEnterChild
section SourceSeparateAdvance
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n:Nat} {a:Add} {A B C:Box}
def nextI (i j k:Nat):=if j+32=k then i+64 else i
def nextJ (j k:Nat):=if j+32=k then 0 else j+32
def forward:XIR := .seq (.blk [.op .add 5071 5071 5232,.op .eq 5003 5071 5015])
   (.ite 5003 z23.ir z1.ir)
def checkDone:XIR := .blk [.op .eq 5003 5070 5014]
def advanced (I:Array Word) (s:St):=semXIR I checkDone (semXIR I forward s)
structure Counter (M:Mem) (i j k:Nat):Prop extends Live M where
  row:rd M 5070=toWord i
  col:rd M 5071=toWord j
  bound:rd M 5015=toWord k
  half:rd M 5014=toWord (2*k)
  width:rd M 5232=32
  ilt:i+64≤2*k
  jlt:j+32≤k
  fits:4*k < 2^64
def Rest (v:Nat):Prop:=v≠5003∧v≠5070∧v≠5071
structure Forward (M N:Mem) (i j k:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  row:rd N 5070=toWord (nextI i j k)
  col:rd N 5071=toWord (nextJ j k)
  keep : ∀ v,Rest v→ rd N v=rd M v
theorem word_eq {a b:Nat} (ha:a < 2^64) (hb:b < 2^64) :
    toWord a=toWord b↔a=b:=by
  constructor
  · intro he
    have h:=congrArg BitVec.toNat he
    rw [toNat_toWord ha,toNat_toWord hb] at h
    exact h
  · exact congrArg toWord
theorem forward_ok (I:Array Word) (h:Counter s.M i j k) :
    Forward s.M (semXIR I forward s).M i j k:=by
  have hi:=inv_sem I (s:=s) (P:=forward) (by simp [forward,z23,z1,Op.ir,WF,Prim.dst]) h.inv
  have hz:=size_sem I forward s
  have hr:=h.room
  have hj:=h.jlt
  have hk:=h.fits
  have he:=word_eq (a:=j+32) (b:=k) (by lia) (by lia)
  have hj':toWord j + 32=toWord (j+32):=toWord_add j 32
  have hi':toWord i + 64=toWord (i+64):=toWord_add i 64
  have hn:(1:Word)≠0:=by decide
  have hne (v:Nat) (hv:Rest v) :
      rd (semXIR I forward s).M v=rd s.M v:=by
    unfold Rest at hv
    by_cases hb:v=6017
    · subst v
      by_cases hs:j+32=k <;>
        simp (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hr;decide)))
          only [forward,z23,z1,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
            rd_set_ne,rd_set_self,h.width,h.bound,h.col,hj',he,h.zero,word_xor_zero,
            hs,ite_eq_right hn,ite_true,ite_false]
    · by_cases hs:j+32=k <;>
        simp (disch:=first | decide | ((try simp only [size_set]);omega))
          only [forward,z23,z1,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
            rd_set_ne,rd_set_self,h.width,h.bound,h.col,hj',he,hs,ite_eq_right hn,ite_true,ite_false]
  refine ⟨hi,hz,?_,?_,hne⟩ <;> by_cases hs:j+32=k <;>
    simp (disch:= first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hr;decide)))
      only [nextI,nextJ,forward,z23,z1,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
        rd_set_ne,rd_set_self,h.width,h.bound,h.col,h.row,h.sixty,hj',hi',he,hs,
        ite_eq_right hn,ite_true,ite_false] <;> rfl
structure Advanced (M N:Mem) (i j k:Nat):Prop extends Forward M N i j k where
  flag:rd N 5003=if nextI i j k=2*k then 1 else 0
theorem test (I:Array Word) (s:St) (h:65536≤s.M.size) :
    rd (semXIR I checkDone s).M 5003=XOp.eq.eval (rd s.M 5070) (rd s.M 5014) ∧
    ∀ v,v≠5003→ rd (semXIR I checkDone s).M v=rd s.M v :=
  ⟨rd_set_self (Bounds.below h),fun _ hv => rd_set_ne (Ne.symm hv)⟩
attribute [local irreducible] semXIR
theorem advance_ok (I:Array Word) (h:Counter s.M i j k) :
    Advanced s.M (advanced I s).M i j k:=by
  let t:=semXIR I forward s
  have hf:=forward_ok I h
  have hi:=inv_sem I (s:=t) (P:=checkDone) (by simp [checkDone,WF,Prim.dst]) hf.inv
  obtain ⟨ht,hk⟩:=test I t (hf.size.symm ▸ h.room)
  have hb:=(hf.keep 5014 (by unfold Rest;decide)).trans h.half
  have hx:=h.ilt
  have hy:=h.fits
  have he:=word_eq (a:=nextI i j k) (b:=2*k) (by unfold nextI;split <;> lia) (by lia)
  unfold t at ht
  simp only [hf.row,hb,XOp.eval,he] at ht
  exact ⟨⟨hi,(size_sem I checkDone t).trans hf.size,(hk _ (by decide)).trans hf.row,
    (hk _ (by decide)).trans hf.col,fun v hv => (hk _ hv.1).trans (hf.keep _ hv)⟩,ht⟩
theorem post_eq (I:Array Word) (s:St) :
    semXIR I post.ir s=if rd (advanced I s).M 5003=0 then semXIR I z26.ir (advanced I s)
      else semXIR I z25.ir (advanced I s):=by
  simp only [post,Op.ir,semXIR_seq,advanced,checkDone,forward]
  rw [semXIR_ite]
  split <;> simp_all only [ite_eq_left,ite_false]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateAdvance
section SourceSeparatePost
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 530000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n:Nat} {a:Add} {A B C:Box}
structure Closing (M:Mem) (sp p i j k t:Nat) (a:Add):Prop where
  ptr:Pointers M sp
  counters:Counter M i j k
  step:rd M 5013=toWord p
  six:rd M 5206=6
  range:p≤6
  dims:Reduced M k t
  child:Child M a
def Returned (M:Mem) (sp p i j k t:Nat) (a:Add) :=
  if nextI i j k=2*k then
    rd M 5000=toWord (nextSp sp p) ∧
    At M (nextSp sp p) (2*k) (childScratch k t) 0 0 0 a.left a.right a.dst ∧
    (p≠6→ rd M (sp+8)=toWord (p+1)∧rd M (sp+9)=0∧rd M (sp+10)=0)
  else rd M 5000=toWord sp∧rd M (sp+8)=toWord p ∧
    rd M (sp+9)=toWord (nextI i j k)∧rd M (sp+10)=toWord (nextJ j k)
def Past (sp z:Nat):=Rest z∧Earlier sp z∧(z<sp∨sp+23≤z)
structure Closed (M N:Mem) (sp p i j k t:Nat) (a:Add):Prop where
  inv:Inv N
  size:N.size=M.size
  status:Returned N sp p i j k t a
  keep : ∀ z,Past sp z→ rd N z=rd M z
  frame:nextI i j k≠2*k∨p≠6 → ∀ z,sp≤z→z < sp+8→ rd N z=rd M z
theorem Advanced.transfer (ha:Advanced M N i j k) (hc:Closing M sp p i j k t a) :
    Pointers N sp∧rd N 5013=toWord p∧rd N 5206=6∧Reduced N k t∧Child N a:=by
  have hp:=hc.ptr
  refine ⟨⟨⟨ha.inv,ha.size.symm ▸ hp.room,?_,?_,?_⟩,?_,hp.low,hp.fits,?_,?_,?_⟩,?_,?_,
    ⟨?_,?_,?_,?_,?_⟩,hc.child.keep (fun z hv hw => ha.keep _ (by unfold Rest;omega))⟩
  all_goals simp (disch:=unfold Rest;decide) only [ha.keep,hp.one,hp.zero,hp.sixty,
    hp.stack,hp.seven,hp.nine,hp.twelve,hc.step,hc.six,hc.dims.half,hc.dims.quarter,
    hc.dims.tmp,hc.dims.tmp',hc.dims.next]
structure Sealed (M N:Mem) (sp p i j k t:Nat) (a:Add):Prop extends Closed M N sp p i j k t a where
  phase:rd M (sp+8)=toWord p
attribute [local irreducible] semXIR advanced
theorem post_ok (I:Array Word) (hc:Closing s.M sp p i j k t a)
    (h₈:rd s.M (sp+8)=toWord p) :
    Closed s.M (semXIR I post.ir s).M sp p i j k t a:=by
  have ha:=advance_ok I hc.counters
  obtain ⟨hp,h₁,h₂,hd,hc'⟩:=ha.transfer hc
  have hlo:=hp.low
  rw [post_eq,ha.flag]
  by_cases hx:nextI i j k=2*k
  · rw [ite_eq_left hx,ite_eq_right (by decide:(1:Word)≠0)]
    have h:=child_ok (s:=advanced I s) I hp h₁ h₂ hc.range hd hc'
    refine ⟨h.inv,h.size.trans ha.size,?_,?_,?_⟩
    · rw [Returned,ite_eq_left hx]
      exact ⟨h.stack,h.child,h.parent⟩
    · intro z hz
      have hsp:=hz.2.2
      exact (h.keep z hz.2.1 (by unfold nextSp;split <;> lia)).trans (ha.keep z hz.1)
    · intro he z hz hz'
      have hn:p≠6:=he.resolve_left (by exact not_not.mpr hx)
      exact (h.keep z (by unfold Earlier Steady;lia)
        (by rw [nextSp,ite_eq_right hn];lia)).trans (ha.keep z (by unfold Rest;lia))
  · rw [ite_eq_right hx,ite_eq_left rfl]
    have h:=z26_ok (s:=advanced I s) I hp
    refine ⟨h.inv,h.size.trans ha.size,?_,?_,?_⟩
    · rw [Returned,ite_eq_right hx]
      exact ⟨(h.keep 5000 (by unfold Steady;lia)).trans hp.stack,
        (h.keep (sp+8) (by unfold Steady;lia)).trans
          ((ha.keep _ (by unfold Rest;lia)).trans h₈),
        h.row.trans ha.row,h.col.trans ha.col⟩
    · intro z hz
      exact (h.keep z hz.2.1.1).trans (ha.keep z hz.1)
    · intro _ z hz hz'
      exact (h.keep z (by unfold Steady;lia)).trans (ha.keep z (by unfold Rest;lia))
theorem Add.Result.after {cap:Nat} (h:a.Result M N) (hs:Same N P) (hv:a.Valid cap) :
    a.Result M P:=by
  refine ⟨fun z hz ho => (hs z hz).trans (h.keep z hz ho),?_⟩
  intro i hi j hj
  have he:a.dst.get P=a.dst.get N:=hs.value hv.dst.lo
  rw [he];exact h.update i hi j hj
theorem Trio.Result.after {cap:Nat} {q:Trio} (h:q.Result M N) (hs:Same N P)
    (hv:q.Valid cap):q.Result M P:=by
  obtain ⟨x,y,z⟩:=q
  obtain ⟨X,Y,hx,hy,hz⟩:=h
  cases z with
  | none =>
    change N=Y at hz
    subst Y
    exact ⟨X,P,hx,hy.after hs hv.2.1,rfl⟩
  | some a =>
    exact ⟨X,Y,hx,hy,Add.Result.after (a:=a) (cap:=cap) hz hs hv.2.2⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparatePost
section SourceSeparateReady
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 550000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n:Nat} {a:Add} {A B C:Box}
def Guard (sp z:Nat):Prop:=2560≤z∧z < 65536 ∧
    (z<5000∨z=5001∨5116≤z)∧z≠6012∧z≠6068∧z≠6069∧z≠6072∧z≠6325 ∧
    (z<sp∨7000≤z)
structure Mode (M:Mem) (sp:Nat):Prop extends Pointers M sp where
  on:rd M 6011≠0
  active:rd M 6012=2
  index : ∀ z<7,rd M (5200+z)=toWord z
  width:rd M 5232=32
  upper:sp+23≤7000
theorem Mode.stackData (h:Mode M sp):Stack M sp :=
  ⟨h.inv,h.room,h.one,h.zero,h.sixty,h.active,h.stack,h.low,by have:=h.fits;lia⟩
theorem Mode.activate (h:Mode M sp) (ht:At M sp n t p i j A B C) (hs:Selected M N sp) :
    FrameData N A B C (n/4) t ∨ ¬4*(n/4)=n:=by
  by_cases hx:4*(n/4)=n
  · left
    obtain ⟨ha,hb,hc,hd,hh,hg,hn,hq,_,_,_⟩:=hs.read
    refine ⟨⟨hs.inv,hs.size.symm ▸ h.room,?_,?_,?_⟩,ha.trans ht.args.regA,hb.trans ht.args.regB,
      hc.trans ht.args.regC,hd.trans ht.args.regD,hh.trans ht.args.regH,hg.trans ht.args.regG,
      hq.trans ht.scratch,by rw [hx];exact hn.trans ht.dim⟩
    all_goals simp (disch:=unfold SafeReg;decide) only [hs.keep,h.one,h.zero,h.sixty]
  · exact Or.inr hx
theorem Mode.frame (h:Mode M sp) (ht:At M sp (4*k) t p i j A B C) (hs:Selected M N sp) :
    FrameData N A B C k t:=by
  have he:=h.activate ht hs
  rw [Nat.mul_div_cancel_left _ (by decide:0<4)] at he
  exact he.resolve_right (not_not.mpr rfl)
theorem Mode.choice (h:Mode M sp) (ht:At M sp (4*k) t p i j A B C) (hs:Selected M N sp) :
    Choice N i j p:=by
  obtain ⟨_,_,_,_,_,_,_,_,hp,hi,hj⟩:=hs.read
  refine ⟨⟨(h.frame ht hs).live,hi.trans ht.row,hj.trans ht.col,
    (hs.keep _ (by unfold SafeReg;decide)).trans h.width⟩,hp.trans ht.phase,?_⟩
  intro b hb
  exact (hs.keep _ (by simp only [SafeReg,cells,List.mem_cons,List.not_mem_nil,or_false];omega)).trans
    (h.index b (Nat.lt_trans hb (by decide)))
def StepOK (k i j p:Nat):Prop :=
    64<4*k∧4*k<2^64∧i+64≤2*k∧j+32≤k∧p≤6
theorem Mode.closing (h:Mode M sp) (ht:At M sp (4*k) t p i j A B C)
    (hs:Selected M N sp) (ho:Operated N P i j p k t A B C) (hx:StepOK k i j p) :
    Closing P sp p i j k t (plan (pool A B C k t) p).child∧rd P (sp+8)=toWord p:=by
  have orig (v:Nat) (hw:WorkReg v) (hf:SafeReg v) :
      rd P v=rd M v:=(ho.keep _ hw).trans (hs.keep _ hf)
  have hc:=h.choice ht hs
  have hh:=h.low
  have hu:=h.fits
  obtain ⟨_,hk,hi,hj,hp⟩:=hx
  refine ⟨⟨⟨ho.live,?_,h.low,h.fits,?_,?_,?_⟩,
    ⟨ho.live,?_,?_,ho.reduced.quarter,ho.reduced.half,?_,hi,hj,hk⟩,
    ?_,?_,hp,ho.reduced,ho.child⟩,?_⟩
  · exact (orig _ (by unfold WorkReg Intact Saved Reserved Avoid;decide)
      (by unfold SafeReg;decide)).trans h.stack
  · exact (orig _ (by unfold WorkReg Intact Saved Reserved Avoid;decide)
      (by unfold SafeReg;decide)).trans h.seven
  · exact (orig _ (by unfold WorkReg Intact Saved Reserved Avoid;decide)
      (by unfold SafeReg;decide)).trans h.nine
  · exact (orig _ (by unfold WorkReg Intact Saved Reserved Avoid;decide)
      (by unfold SafeReg;decide)).trans h.twelve
  · exact (ho.keep _ (by unfold WorkReg Intact Saved Reserved Avoid;decide)).trans hc.anchor.row
  · exact (ho.keep _ (by unfold WorkReg Intact Saved Reserved Avoid;decide)).trans hc.anchor.col
  · exact (ho.keep _ (by unfold WorkReg Intact Saved Reserved Avoid;decide)).trans hc.anchor.width
  · exact (ho.keep _ (by unfold WorkReg Intact Saved Reserved Avoid;decide)).trans hc.phase
  · exact (orig 5206 (by unfold WorkReg Intact Saved Reserved Avoid;decide)
      (by unfold SafeReg;decide)).trans (h.index 6 (by decide))
  · exact (ho.keep _ (by unfold WorkReg Intact Saved Reserved Avoid;omega)).trans
      ((hs.high _ (Bounds.step hh)).trans ht.phase)
theorem Guard.ok {z:Nat} (h:Guard sp z) (hl:6400≤sp) (hu:sp+23≤7000) :
    Past sp z∧WorkReg z∧SafeReg z:=by
  simp only [Past,Rest,Earlier,Steady,WorkReg,Intact,Saved,Reserved,Avoid,SafeReg,cells,
    List.mem_cons,List.not_mem_nil,or_false]
  unfold Guard at h;omega
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateReady
section SourceSeparateMicro
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n:Nat} {a:Add} {A B C:Box}
def job (A B C:Box) (k t p:Nat):=plan (pool A B C k t) p
structure Micro (M N:Mem) (sp p i j k t:Nat) (w:Plan):Prop where
  inv:Inv N
  size:N.size=M.size
  active:rd N 6012=rd M 6012
  step:Returned N sp p i j k t w.child
  keep : ∀ z,Guard sp z→ rd N z=rd M z
  frame:nextI i j k≠2*k∨p≠6 → ∀ z,sp≤z→z < sp+8→ rd N z=rd M z
  result:(w.work.shift i j).Result M N
theorem Guard.const (z:Nat) (hz:6400≤z) (hu:z < 65536) :
    WorkReg z∧SafeReg z:=by
  simp only [WorkReg,Intact,Saved,Reserved,Avoid,SafeReg,cells,List.mem_cons,List.not_mem_nil,
    or_false,not_or]
  repeat' apply And.intro <;> omega
theorem close_micro (h:Mode M sp) (hs:Selected M N sp)
    (ho:Operated N P i j p k t A B C)
    (hv:(((job A B C k t p).work).shift i j).Valid M.size)
    {Q:Mem} (hc:Closed P Q sp p i j k t (job A B C k t p).child) :
    Micro M Q sp p i j k t (job A B C k t p):=by
  have hl:=h.low
  have hu:=h.upper
  have hfix (z:Nat) (hz:6400≤z) (h₁:z < 65536):rd P z=rd M z :=
    (ho.keep z (Guard.const _ hz h₁).1).trans (hs.high z hz)
  have he:Same P Q:=fun z hz => hc.keep z (by unfold Past Earlier Steady Rest;omega)
  have he':Same M N:=fun z hz => hs.high z (Nat.le_trans (by decide) hz)
  refine ⟨hc.inv,hc.size.trans (ho.size.trans hs.size),?_,hc.status,?_,?_,
    (ho.result.before he' hv).after he hv⟩
  · exact (hc.keep 6012 (by unfold Past Earlier Steady Rest;lia)).trans
      ((ho.keep _ (by unfold WorkReg Intact Saved Reserved Avoid;decide)).trans
        (hs.keep _ (by unfold SafeReg;decide)))
  · intro z hz
    obtain ⟨h₁,h₂,h₃⟩:=hz.ok hl hu
    exact (hc.keep z h₁).trans ((ho.keep z h₂).trans (hs.keep z h₃))
  · intro h₀ z h₁ h₂
    exact (hc.frame h₀ z h₁ h₂).trans (hfix z (Nat.le_trans hl h₁) (by lia))
attribute [local irreducible] semXIR select operate
theorem split_ok (I:Array Word) (h:Mode s.M sp) (hs:At s.M sp (4*k) t p i j A B C)
    (hx:StepOK k i j p) (hv:((job A B C k t p).work.shift i j).Valid s.M.size) :
    Micro s.M (semXIR I dispatch.ir s).M sp p i j k t (job A B C k t p):=by
  have hsel:=select_ok I h.stackData
  have hc:=h.frame hs hsel
  have hp:=h.choice hs hsel
  have hh:(64:Word) < rd s.M (sp+6):=by
    rw [hs.dim,show (64:Word)=toWord 64 from rfl]
    exact (toWord_lt_toWord (by decide) hx.2.1).mpr hx.1
  let u:=select I s
  have hsize:u.M.size=s.M.size:=hsel.size
  have h₀:=operated (s:=u) I hc hx.2.1 hp hx.2.2.2.2 (by rw [hsize];exact hv)
  obtain ⟨hclose,h₈⟩:=h.closing hs hsel h₀ hx
  have ht:=post_ok (s:=operate I u) I hclose h₈
  rw [dispatch_step I h.stackData,ite_eq_left hh,split_eq]
  exact close_micro h hsel h₀ hv ht
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateMicro
section SourceSeparateTurnSplit
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n:Nat} {a:Add} {A B C:Box} {w:Plan}
theorem At.retain (h:At M sp n t p i j A B C)
    (hk : ∀ z,sp≤z→z < sp+11→ rd N z=rd M z):At N sp n t p i j A B C:=by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals simp (disch:=omega) only [hk,h.args.regA,h.args.regB,h.args.regC,
    h.args.regD,h.args.regH,h.args.regG,h.dim,h.scratch,h.phase,h.row,h.col]
theorem At.advance (h:At M sp n t p i j A B C)
    (hk : ∀ z,sp≤z→z < sp+8→ rd N z=rd M z)
    {p' i' j':Nat} (hp:rd N (sp+8)=toWord p')
    (hi:rd N (sp+9)=toWord i') (hj:rd N (sp+10)=toWord j') :
    At N sp n t p' i' j' A B C:=by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,hp,hi,hj⟩
  all_goals simp (disch:=omega) only [hk,h.args.regA,h.args.regB,h.args.regC,
    h.args.regD,h.args.regH,h.args.regG,h.dim,h.scratch]
theorem Returned.dec (h:Returned s.M sp p i j k t a) (hl:6400≤sp) :
    Returned (decS 200 s).M sp p i j k t a:=by
  unfold Returned at h ⊢
  split at h
  · rename_i he
    rw [ite_eq_left he]
    have hbase:6400≤nextSp sp p:=by unfold nextSp;split <;> lia
    refine ⟨(rd_decS (by decide) s).trans h.1,
      h.2.1.retain (fun _ hv _ => rd_decS (by lia) s),?_⟩
    intro hp
    simp (disch:=omega) only [rd_decS]
    exact h.2.2 hp
  · rename_i he
    rw [ite_eq_right he]
    simp (disch:=omega) only [rd_decS]
    exact h
theorem Micro.dec (h:Micro M s.M sp p i j k t w) (hl:6400≤sp)
    (hv:(w.work.shift i j).Valid M.size) :
    Micro M (decS 200 s).M sp p i j k t w :=
  ⟨inv_decS h.inv (by decide),(size_decS ..).trans h.size,(rd_decS (by decide) s).trans h.active,
    h.step.dec hl,fun z hz => (rd_decS (by have:=hz.1;exact Bounds.apart this) s).trans (h.keep z hz),
    fun hn z h₀ h₁ => (rd_decS (by lia) s).trans (h.frame hn z h₀ h₁),
    h.result.after (fun _ hz => rd_decS (Bounds.apart hz) s) hv⟩
attribute [local irreducible] semXIR turn
theorem micro_ok (I:Array Word) (h:Mode s.M sp) (hs:At s.M sp (4*k) t p i j A B C)
    (hx:StepOK k i j p) (hv:((job A B C k t p).work.shift i j).Valid s.M.size) :
    Micro s.M (turn I s).M sp p i j k t (job A B C k t p):=by
  rw [turn_eq I s h.on (by rw [h.active];decide)]
  exact Micro.dec (s:=semXIR I dispatch.ir s) (split_ok I h hs hx hv) h.low hv
structure Remain (M N:Mem) (sp:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  active:rd N 6012=rd M 6012
  keep : ∀ z,Guard sp z→ rd N z=rd M z
theorem Micro.remain (h:Micro M N sp p i j k t w):Remain M N sp :=
  ⟨h.inv,h.size,h.active,h.keep⟩
theorem Remain.trans (h:Remain M N sp) (h':Remain N P sp):Remain M P sp :=
  ⟨h'.inv,h'.size.trans h.size,h'.active.trans h.active,
    fun z hz => (h'.keep z hz).trans (h.keep z hz)⟩
theorem Remain.mode (r:Remain M N sp) (h:Mode M sp) (hsp:rd N 5000=toWord sp')
    (hl:6400≤sp') (hu:sp'+23≤7000):Mode N sp':=by
  have h₀:=h.low
  have hkeep (z:Nat) (ha:2560≤z) (hb:z < 6400)
      (hc:z<5000∨z=5001∨5116≤z) (hd:z≠6012) (he:z≠6068)
      (hf:z≠6069) (hg:z≠6072) (hh:z≠6325):rd N z=rd M z :=
    r.keep z ⟨ha,Nat.lt_trans hb (by decide),hc,hd,he,hf,hg,hh,Or.inl (Nat.lt_of_lt_of_le hb h₀)⟩
  refine ⟨⟨⟨r.inv,r.size.symm ▸ h.room,?_,?_,?_⟩,hsp,hl,Nat.le_trans hu (by decide),?_,?_,?_⟩,
    ?_,r.active.trans h.active,?_,?_,hu⟩
  all_goals try simp (disch:=decide) only [hkeep,h.one,h.zero,h.sixty,h.seven,h.nine,h.twelve,
    h.width]
  · exact h.on
  · intro z hz
    exact (hkeep _ (Bounds.step (by decide)) (by lia) (.inr (.inr (Bounds.step (by decide)))) (by lia) (by lia)
      (by lia) (by lia) (by lia)).trans (h.index z hz)
theorem Micro.resume (hr:Micro M N sp p i j k t w) (h:Mode M sp)
    (hs:At M sp n t p i j A B C) (hx:nextI i j k≠2*k) :
    Mode N sp∧At N sp n t p (nextI i j k) (nextJ j k) A B C:=by
  have he:=hr.step
  rw [Returned,ite_eq_right hx] at he
  exact ⟨hr.remain.mode h he.1 h.low h.upper,
    hs.advance (hr.frame (Or.inl hx)) he.2.1 he.2.2.1 he.2.2.2⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateTurnSplit
section SourceSeparateGrid
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
def ri (d u:Nat):=u / d * 64
def ci (d u:Nat):=u % d * 32
theorem gridStep (hd:0<d) (hu:u<d*d) (hh:4*(32*d)<2^64) (hp:p≤6) :
    StepOK (32*d) (ri d u) (ci d u) p:=by
  have hi:=(Nat.div_lt_iff_lt_mul hd).mpr hu
  have hj:=Nat.mod_lt u hd
  unfold StepOK ri ci
  lia
theorem gridNext (hd:0<d) (u:Nat) :
    nextI (ri d u) (ci d u) (32*d)=ri d (u+1) ∧
    nextJ (ci d u) (32*d)=ci d (u+1):=by
  have h:=Nat.mod_add_div u d
  have hj:=Nat.mod_lt u hd
  unfold nextI nextJ ri ci
  by_cases he:u%d + 1=d
  · have h':(u+1)/d=u/d + 1∧(u+1)%d=0:=by
      rw [Nat.div_mod_unique hd,Nat.mul_add,Nat.mul_one];lia
    rw [ite_eq_left (by lia),ite_eq_left (by lia),h'.1,h'.2]
    lia
  · have h':(u+1)/d=u/d∧(u+1)%d=u%d+1:=by
      rw [Nat.div_mod_unique hd];lia
    rw [ite_eq_right (by lia),ite_eq_right (by lia),h'.1,h'.2]
    lia
theorem gridDone (hd:0<d) (hu:u<d*d) :
    nextI (ri d u) (ci d u) (32*d)=2*(32*d)↔u+1=d*d:=by
  rw [(gridNext hd _).1,ri]
  constructor
  · intro h
    by_contra hx
    have:=(Nat.div_lt_iff_lt_mul hd).mpr (show u+1<d*d by lia)
    lia
  · intro h
    rw [h,Nat.mul_div_cancel_left d hd]
    lia
inductive Steps (work:Trio) (d:Nat) (M:Mem):Nat→Mem→Prop
| nil:Steps work d M 0 M
| snoc {n:Nat} {N P:Mem}:Steps work d M n N →
    (work.shift (ri d n) (ci d n)).Result N P→Steps work d M (n+1) P
structure Progress (M N:Mem) (sp p t d u:Nat) (A B C:Box):Prop where
  remain:Remain M N sp
  mode:Mode N sp
  here:At N sp (4*(32*d)) t p (ri d u) (ci d u) A B C
  trace:Steps (job A B C (32*d) t p).work d M u N
structure Grid (M N:Mem) (sp p t d:Nat) (A B C:Box):Prop where
  remain:Remain M N sp
  mode:Mode N (nextSp sp p)
  here :
    let a := (job A B C (32*d) t p).child
    At N (nextSp sp p) (2*(32*d)) (childScratch (32*d) t) 0 0 0 a.left a.right a.dst
  parent:p≠6→At N sp (4*(32*d)) t (p+1) 0 0 A B C
  trace:Steps (job A B C (32*d) t p).work d M (d*d) N
def ValidGrid (a:Trio) (d cap:Nat) :=
  ∀ u<d*d,(a.shift (ri d u) (ci d u)).Valid cap
attribute [local irreducible] semXIR turns turn
theorem turns_end (I:Array Word) (s:St) (n:Nat) :
    turns I (n+1) s=turn I (turns I n s):=by
  rw [turns_add,turns_succ I _ 0,turns_zero]
theorem progress_ok (I:Array Word) (h:Mode s.M sp)
    (hs:At s.M sp (4*(32*d)) t p 0 0 A B C)
    (hd:0<d) (hh:4*(32*d)<2^64) (hp:p≤6)
    (hv:ValidGrid (job A B C (32*d) t p).work d s.M.size) (hu:u<d*d) :
    Progress s.M (turns I u s).M sp p t d u A B C:=by
  induction u with
  | zero =>
    rw [turns_zero]
    exact ⟨⟨h.inv,rfl,rfl,fun _ _ => rfl⟩,h,by simpa [ri,ci] using hs,.nil⟩
  | succ u ih =>
    have hu':u<d*d:=by omega
    have ht:=ih hu'
    have hm:=micro_ok (s:=turns I u s) I ht.mode ht.here (gridStep hd hu' hh hp)
      (by rw [ht.remain.size];exact hv u hu')
    obtain ⟨hm',hs'⟩:=hm.resume ht.mode ht.here ((gridDone hd hu').not.mpr (Nat.ne_of_lt hu))
    rw [(gridNext hd _).1,(gridNext hd _).2] at hs'
    rw [turns_end]
    exact ⟨ht.remain.trans hm.remain,hm',hs',ht.trace.snoc hm.result⟩
theorem grid_ok (I:Array Word) (h:Mode s.M sp)
    (hs:At s.M sp (4*(32*d)) t p 0 0 A B C)
    (hd:0<d) (hh:4*(32*d)<2^64) (hp:p≤6) (hu:sp+35≤7000)
    (hv:ValidGrid (job A B C (32*d) t p).work d s.M.size) :
    Grid s.M (turns I (d*d) s).M sp p t d A B C:=by
  let u:=d*d-1
  have hn:u+1=d*d:=by have:=Nat.mul_pos hd hd;unfold u;omega
  have hl:u<d*d:=by omega
  have ht:=progress_ok I h hs hd hh hp hv hl
  have hm:=micro_ok (s:=turns I u s) I ht.mode ht.here (gridStep hd hl hh hp)
    (by rw [ht.remain.size];exact hv u hl)
  have he:=hm.step
  rw [Returned,ite_eq_left ((gridDone hd hl).mpr hn)] at he
  have htr:=ht.trace.snoc hm.result
  rw [hn] at htr
  rw [← hn,turns_end]
  have h₁:=h.low
  refine ⟨ht.remain.trans hm.remain,hm.remain.mode ht.mode he.1
    (by unfold nextSp;split <;> omega) (by unfold nextSp;split <;> omega),he.2.1,?_,htr⟩
  intro hx
  obtain ⟨he₁,he₂,he₃⟩:=he.2.2 hx
  exact ht.here.advance (hm.frame (Or.inr hx)) he₁ he₂ he₃
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateGrid
section SourceSeparateGeometry
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
open Side
variable {v:Side→Box} {x y:Side} {g:Task} {q:Stage}
def Mutable:Side→Prop
| ca | cb | cc | cd | temp | temp' => True
| _ => False
structure Layout (v:Side→Box) (k cap:Nat):Prop where
  range : ∀ x,(v x).Range (2*k) k cap
  disjoint : ∀ x y,Mutable y→x≠y→(v x).Disjoint (v y) (2*k) k
structure Stage.Safe (q:Stage):Prop where
  x:Mutable q.x.dst
  y:Mutable q.y.dst
  z : ∀ g,q.z=some g→Mutable g.dst
  dest:Mutable q.child.dst
  l:q.child.left≠q.child.dst
  r:q.child.right≠q.child.dst
theorem safe (hp:p≤6):(schedule p).Safe:=by
  interval_cases p <;> constructor <;> simp [schedule,Mutable]
theorem Layout.alias (h:Layout v k cap) (hy:Mutable y)
    (hi:i+64≤2*k) (hj:j+32≤k) :
    ((v x).shift i j).Disjoint ((v y).shift i j) 64 32∨(v x).shift i j=(v y).shift i j:=by
  by_cases he:x=y
  · exact Or.inr (he ▸ rfl)
  · exact Or.inl ((h.disjoint x y hy he).shift hi hj)
theorem Layout.valid (h:Layout v k cap) (hy:Mutable g.dst)
    (hi:i+64≤2*k) (hj:j+32≤k):((g.add v).shift i j).Valid cap :=
  ⟨(h.range g.left).shift hi hj,(h.range g.right).shift hi hj,
    (h.range g.dst).shift hi hj,h.alias (x:=g.left) hy hi hj,h.alias (x:=g.right) hy hi hj⟩
theorem Layout.trio (h:Layout v k cap) (hy:q.Safe)
    (hi:i+64≤2*k) (hj:j+32≤k):((q.atBoxes v).work.shift i j).Valid cap:=by
  refine ⟨h.valid hy.x hi hj,h.valid hy.y hi hj,?_⟩
  simp only [Stage.atBoxes,Trio.shift]
  cases he:q.z with
  | none => exact True.intro
  | some g => exact h.valid (hy.z g he) hi hj
theorem Layout.grid (h:Layout v (32*d) cap) (hd:0<d) (hy:q.Safe) :
    ValidGrid (q.atBoxes v).work d cap:=by
  intro u hu
  have hi:=(Nat.div_lt_iff_lt_mul hd).mpr hu
  have hj:=Nat.mod_lt u hd
  exact h.trio hy (by unfold ri;lia) (by unfold ci;lia)
theorem before_no_eq {m n:Nat} (h:A.Range (2*k) k cap)
    (hj:j < k) (hn:n < k) (he:A.atWord i j=A.atWord m n) :
    i=m∧j=n:=by
  have hi:i=m:=by
    rcases lt_trichotomy i m with ha|ha|ha
    · have:=h.before ha;unfold Box.atWord at *;omega
    · exact ha
    · have:=h.before ha;unfold Box.atWord at *;omega
  subst m
  unfold Box.atWord at he
  exact ⟨rfl,by omega⟩
theorem disjoint_no_eq {m n:Nat} (h:A.Disjoint B (2*k) k)
    (hi:i<2*k) (hj:j<k) (hm:m<2*k) (hn:n<k) :
    A.atWord i j≠B.atWord m n:=by
  have:=h i hi m hm
  unfold Box.atWord at *
  omega
theorem same_get (h:rd N (A.atWord i (j/2))=rd M (A.atWord i (j/2))) :
    A.get N i j=A.get M i j:=by
  unfold Box.get coeff lane
  unfold Box.atWord at h
  rw [h]
def tileID (d i j:Nat):=j/64 + d*(i/64)
theorem tileID_lt (_hd:0<d) (hi:i<2*(32*d)) (hj:j<2*(32*d)) :
    tileID d i j < d*d:=by
  have hh:=Nat.mul_le_mul_left d (show i/64 + 1≤d by omega)
  rw [Nat.mul_add,Nat.mul_one] at hh
  unfold tileID
  omega
theorem tileID_eq (hd:0<d) (hj:j<2*(32*d)) :
    tileID d i j=u↔ri d u≤ i∧i < ri d u + 64 ∧
      2 * ci d u≤j∧j < 2 * ci d u + 64:=by
  have e:=Nat.div_mod_unique (a:=u) (d:=i/64) (c:=j/64) hd
  rw [tileID]
  unfold ri ci
  lia
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateGeometry
section SourceSeparateLocal
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
open Side
variable {v:Side→Box} {x y:Side} {g:Task} {q:Stage}
deriving instance DecidableEq for Side
def values (M:Mem) (v:Side→Box) (i j:Nat):Side→K:=fun x => (v x).get M i j
def Task.xadd (g:Task) (f:Side→K) (x:Side) :=
  if x=g.dst then f g.left + f g.right else f x
def optionalX (o:Option Task) (f:Side→K) :=
  match o with
  | none => f
  | some g => g.xadd f
def Stage.xadd (q:Stage) (f:Side→K):=optionalX q.z (q.y.xadd (q.x.xadd f))
def External (v:Side→Box) (k z:Nat) :=
  ∀ x,Mutable x → ¬(v x).Aligned (2*k) k z
def Preserved (v:Side→Box) (k:Nat) (M N:Mem) :=
  ∀ z,65536≤z→External v k z→ rd N z=rd M z
theorem Preserved.trans {v:Side→Box} (h:Preserved v k M N) (h':Preserved v k N P) :
    Preserved v k M P:=fun z hz h₁ => (h' z hz h₁).trans (h z hz h₁)
theorem inside_shift {m n z:Nat} (hi:i+m≤2*k) (hj:j+n≤k)
    (h:(A.shift i j).Aligned m n z):A.Aligned (2*k) k z:=by
  obtain ⟨a,ha,b,hb,he⟩:=h
  exact ⟨i+a,by lia,j+b,by lia,he.trans (A.shift_at _ _ _ _)⟩
def Applied (M N:Mem) (v:Side→Box) (d u:Nat) (fn:(Side→K)→Side→K) :=
  Preserved v (32*d) M N ∧ ∀ i<2*(32*d),∀ j<2*(32*d),values N v i j =
    if tileID d i j=u then fn (values M v i j) else values M v i j
theorem Applied.compose {fn fn':(Side→K)→Side→K}
    (h:Applied M N v d u fn) (h':Applied N P v d u fn') :
    Applied M P v d u (fun f => fn' (fn f)):=by
  refine ⟨h.1.trans h'.1,?_⟩
  intro i hi j hj
  rw [h'.2 i hi j hj,h.2 i hi j hj]
  split <;> rfl
theorem layout_same (h:Layout v (32*d) cap) (hd:0<d) (hu:u<d*d)
    (hy:Mutable g.dst) (hr:((g.add v).shift (ri d u) (ci d u)).Result M N)
    (hi:i<2*(32*d)) (hj:j<2*(32*d)) (hx:x≠g.dst∨tileID d i j≠u) :
    values N v i j x=values M v i j x:=by
  have hri:=(Nat.div_lt_iff_lt_mul hd).mpr hu
  have hci:=Nat.mod_lt u hd
  apply same_get
  apply hr.keep
  · have:=(h.range x).lo
    unfold Box.atWord;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _)
  intro hc
  change ((v g.dst).shift (ri d u) (ci d u)).Aligned 64 32 ((v x).atWord i (j/2)) at hc
  obtain ⟨a,ha,b,hb,he⟩:=hc
  rw [Box.shift_at] at he
  have ha':ri d u + a < 2*(32*d):=by unfold ri;lia
  have hb':ci d u + b < 32*d:=by unfold ci;lia
  by_cases hx':x=g.dst
  · rw [hx'] at he
    obtain ⟨h₁,h₂⟩:=before_no_eq (h.range g.dst) (by lia) hb' he
    exact (hx.resolve_left (not_not.mpr hx')) ((tileID_eq hd hj).mpr (by lia))
  · exact disjoint_no_eq (h.disjoint _ _ hy hx') hi (by lia) ha' hb' he
theorem layout_task (h:Layout v (32*d) cap) (hd:0<d) (hu:u<d*d)
    (hy:Mutable g.dst) (hr:((g.add v).shift (ri d u) (ci d u)).Result M N) :
    Applied M N v d u g.xadd:=by
  constructor
  · intro z hz he
    apply hr.keep z hz
    intro hu'
    have hri:=(Nat.div_lt_iff_lt_mul hd).mpr hu
    have hci:=Nat.mod_lt u hd
    exact he _ hy (inside_shift (i:=ri d u) (j:=ci d u) (m:=64) (n:=32)
      (by unfold ri;lia) (by unfold ci;lia) hu')
  intro i hi j hj
  funext x
  split
  · rename_i ht
    unfold Task.xadd
    split
    · rename_i hx
      subst x
      have hi':=(tileID_eq hd hj).mp ht
      obtain ⟨a,ha,ha'⟩ : ∃ a<64,ri d u+a=i:=⟨i-ri d u,by lia,by lia⟩
      obtain ⟨b,hb,hb'⟩ : ∃ b<64,2*ci d u+b=j:=⟨j-2*ci d u,by lia,by lia⟩
      have hz:=hr.update a ha b hb
      simp only [Task.add,Add.shift,Box.shift_get,ha',hb'] at hz
      exact hz
    · exact layout_same h hd hu hy hr hi hj (Or.inl ‹_›)
  · exact layout_same h hd hu hy hr hi hj (Or.inr ‹_›)
theorem layout_stage (h:Layout v (32*d) cap) (hd:0<d) (hu:u<d*d)
    (hy:q.Safe) (hr:((q.atBoxes v).work.shift (ri d u) (ci d u)).Result M N) :
    Applied M N v d u q.xadd:=by
  obtain ⟨X,Y,hx,hy',hz⟩:=hr
  have hxy:=(layout_task (M:=M) (N:=X) h hd hu hy.x hx).compose
    (layout_task (N:=Y) h hd hu hy.y hy')
  simp only [Stage.atBoxes,Trio.shift] at hz
  unfold Stage.xadd
  cases he:q.z with
  | none =>
    rw [he] at hz
    change N=Y at hz
    exact hz.symm ▸ hxy
  | some g =>
    rw [he] at hz
    exact hxy.compose (layout_task h hd hu (hy.z g he) hz)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateLocal
section SourceSeparateBatch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
variable {v:Side→Box} {q:Stage}
def Changed (M N:Mem) (v:Side→Box) (k:Nat) (q:Stage) :=
  Preserved v k M N ∧ ∀ i<2*k,∀ j<2*k,values N v i j=q.xadd (values M v i j)
theorem cumulative (h:Layout v (32*d) cap) (hd:0<d) (hy:q.Safe)
    (hr:Steps (q.atBoxes v).work d M u N) (hu:u≤d*d) :
    Preserved v (32*d) M N ∧ ∀ i<2*(32*d),∀ j<2*(32*d),values N v i j =
      if tileID d i j < u then q.xadd (values M v i j) else values M v i j:=by
  induction hr with
  | nil => exact ⟨fun _ _ _ => rfl,fun i _ j _ => by simp⟩
  | @snoc n N P _ hs ih =>
    have hh:=ih (by lia)
    have hg:=layout_stage h hd (by lia:n<d*d) hy hs
    refine ⟨hh.1.trans hg.1,?_⟩
    intro i hi j hj
    rw [hg.2 i hi j hj,hh.2 i hi j hj]
    split_ifs <;> first | rfl | lia
theorem grid_changed (h:Layout (pool A B C (32*d) t) (32*d) cap)
    (hd:0<d) (hp:p≤6) (hr:Grid M N sp p t d A B C) :
    Changed M N (pool A B C (32*d) t) (32*d) (schedule p):=by
  have ht:=cumulative h hd (safe hp) hr.trace le_rfl
  exact ⟨ht.1,fun i hi j hj => (ht.2 i hi j hj).trans (ite_eq_left (tileID_lt hd hi hj))⟩
theorem grid_full (I:Array Word) (h:Mode s.M sp)
    (hs:At s.M sp (4*(32*d)) t p 0 0 A B C)
    (hd:0<d) (hh:4*(32*d)<2^64) (hp:p≤6) (hu:sp+35≤7000)
    (hv:Layout (pool A B C (32*d) t) (32*d) s.M.size) :
    Grid s.M (turns I (d*d) s).M sp p t d A B C ∧
    Changed s.M (turns I (d*d) s).M (pool A B C (32*d) t) (32*d) (schedule p):=by
  have hr:=grid_ok I h hs hd hh hp hu (hv.grid hd (safe hp))
  exact ⟨hr,grid_changed hv hd hp hr⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateBatch
section SourceSeparateRoom
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
open Side
variable {e m z:Nat}
def Avoids (A:Box) (k t e:Nat) :=
  ∀ z,t≤z→z < t+e → ¬A.Aligned (2*k) k z
structure Room (A B C:Box) (k t cap e:Nat):Prop where
  left:A.Range (2*k) k cap
  right:B.Range (2*k) k cap
  dst:C.Range (2*k) k cap
  l:A.Disjoint C (2*k) k
  r:B.Disjoint C (2*k) k
  lo:65536≤t
  hi:t+e≤2^64
  size:t+e≤cap
  a:Avoids A k t e
  b:Avoids B k t e
  c:Avoids C k t e
def area (k:Nat):=k*(2*k)
theorem separated (hk:0<k)
    (h : ∀ z,A.Aligned (2*k) k z→B.Aligned (2*k) k z→False) :
    A.Disjoint B (2*k) k:=by
  intro i hi j hj
  by_contra hc
  let z:=max (A.atWord i 0) (B.atWord j 0)
  apply h z
  · refine ⟨i,hi,z-A.atWord i 0,?_,?_⟩ <;> unfold z Box.atWord at * <;> omega
  · refine ⟨j,hj,z-B.atWord j 0,?_,?_⟩ <;> unfold z Box.atWord at * <;> omega
theorem different (h:A.Disjoint B (2*k) k)
    (ha:A.Aligned (2*k) k z) (hb:B.Aligned (2*k) k z):False:=by
  obtain ⟨i,hi,j,hj,he⟩:=ha
  obtain ⟨u,hu,v,hv,hf⟩:=hb
  exact disjoint_no_eq h hi hj hu hv (he.symm.trans hf)
def tmp (k t:Nat):Box:=⟨t,k⟩
theorem tmp_bounds (h:(tmp k t).Aligned (2*k) k z):t≤z∧z<t+area k:=by
  obtain ⟨i,hi,j,hj,he⟩:=h
  have h₁:=Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul,Nat.mul_comm (2*k)] at h₁
  simp only [tmp,Box.atWord] at he
  unfold area
  omega
theorem tmp_range (hl:65536≤t) (hu:t+area k≤2^64) (hc:t+area k≤cap) :
    (tmp k t).Range (2*k) k cap:=by
  refine ⟨hl,le_rfl,?_,?_⟩ <;> intro i hi <;> have h₁:=Nat.mul_le_mul_right k hi <;>
    rw [Nat.succ_mul,Nat.mul_comm (2*k)] at h₁ <;>
    simp only [tmp,Box.atWord,area] at * <;> omega
inductive Piece (A:Box) (k:Nat):Box→Prop
  | ul:Piece A k A
  | ur:Piece A k (A.shift 0 k)
  | ll:Piece A k (A.shift (2*k) 0)
  | lr:Piece A k (A.shift (2*k) k)
theorem subrange (h:A.Range (2*(2*k)) (2*k) cap):A.Range (2*k) k cap:=by
  refine ⟨h.lo,by have:=h.stride;lia,?_,?_⟩
  · intro i hi
    have:=h.hi i (by lia)
    unfold Box.atWord at *;lia
  · intro i hi
    have:=h.size i (by lia)
    unfold Box.atWord at *;lia
theorem Piece.range (h:Piece A k B) (hc:A.Range (2*(2*k)) (2*k) cap) :
    B.Range (2*k) k cap:=by
  cases h
  · exact subrange hc
  all_goals exact hc.shift (by lia) (by lia)
theorem Piece.inside (h:Piece A k B) (hc:B.Aligned (2*k) k z) :
    A.Aligned (2*(2*k)) (2*k) z:=by
  cases h
  · obtain ⟨i,hi,j,hj,he⟩:=hc
    exact ⟨i,by lia,j,by lia,he⟩
  all_goals exact inside_shift (k:=2*k) (by lia) (by lia) hc
theorem Piece.unique (h:A.Range (2*(2*k)) (2*k) cap)
    (hb:Piece A k B) (hc:Piece A k C)
    (hu:B.Aligned (2*k) k z) (hv:C.Aligned (2*k) k z):B=C:=by
  obtain ⟨a,ha,b,hb',he⟩:=hu
  obtain ⟨i,hi,j,hj,hf⟩:=hv
  have hx:=he.symm.trans hf
  cases hb <;> cases hc <;> first | rfl | (
    simp only [Box.shift_at] at hx
    have he':=before_no_eq h (by lia) (by lia) hx
    lia)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateRoom
section SourceSeparatePartition
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
open Side
variable {e m z:Nat} {x y:Side}
inductive Output:Side→Prop
  | nw:Output ca
  | ne:Output cb
  | sw:Output cc
  | se:Output cd
theorem output_piece (h:Output x):Piece C k (pool A B C k t x):=by
  cases h
  · exact .ul
  · exact .ur
  · exact .ll
  · exact .lr
theorem output_unique (h:C.Range (2*(2*k)) (2*k) cap) (hk:0<k)
    (ha:Output x) (hb:Output y) (he:pool A B C k t x=pool A B C k t y):x=y:=by
  have hz:=congrArg Box.base he
  have hu:2*k≤(2*k)*C.stride:=Nat.le_mul_of_pos_right _ (by have:=h.stride;lia)
  cases ha <;> cases hb <;> first | rfl | (simp only [pool,Box.shift,Box.atWord,zero_mul] at hz;lia)
theorem origin (A B C:Box) (k t:Nat) (x:Side) :
    (Piece A k (pool A B C k t x) ∧ ¬ Mutable x) ∨
    (Piece B k (pool A B C k t x) ∧ ¬ Mutable x) ∨
    Output x∨x=temp∨x=temp':=by
  cases x
  · exact Or.inl ⟨.ul,id⟩
  · exact Or.inl ⟨.ur,id⟩
  · exact Or.inl ⟨.ll,id⟩
  · exact Or.inl ⟨.lr,id⟩
  · exact Or.inr (Or.inl ⟨.ul,id⟩)
  · exact Or.inr (Or.inl ⟨.ur,id⟩)
  · exact Or.inr (Or.inl ⟨.ll,id⟩)
  · exact Or.inr (Or.inl ⟨.lr,id⟩)
  · exact Or.inr (Or.inr (Or.inl .nw))
  · exact Or.inr (Or.inr (Or.inl .ne))
  · exact Or.inr (Or.inr (Or.inl .sw))
  · exact Or.inr (Or.inr (Or.inl .se))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
def volume (k e:Nat):=area k + area k + e
theorem Room.parts (h:Room A B C (2*k) t cap (volume k e)) (x:Side) :
    (pool A B C k t x).Range (2*k) k cap:=by
  have hlo:=h.lo
  have hhi:=h.hi
  have hsize:=h.size
  unfold volume at *
  rcases origin A B C k t x with ⟨a,_⟩|⟨b,_⟩|c|rfl|rfl
  · exact a.range h.left
  · exact b.range h.right
  · exact (output_piece c).range h.dst
  · exact tmp_range hlo (by omega) (by omega)
  · exact tmp_range (t:=t+area k) (Bounds.step hlo) (by omega) (by omega)
theorem Room.track (h:Room A B C (2*k) t cap (volume k e))
    (hx:(pool A B C k t x).Aligned (2*k) k z)
    (hl:t≤z) (hu:z<t+volume k e) :
    (x=temp∧z<t+area k)∨(x=temp'∧t+area k≤z∧z<t+area k+area k):=by
  rcases origin A B C k t x with ⟨a,_⟩|⟨b,_⟩|c|rfl|rfl
  · exact (h.a z hl hu (a.inside hx)).elim
  · exact (h.b z hl hu (b.inside hx)).elim
  · exact (h.c z hl hu ((output_piece c).inside hx)).elim
  · exact Or.inl ⟨rfl,(tmp_bounds (t:=t) hx).2⟩
  · exact Or.inr ⟨rfl,tmp_bounds (t:=t+area k) hx⟩
theorem Room.layout (h:Room A B C (2*k) t cap (volume k e)) (hk:0<k) :
    Layout (pool A B C k t) k cap:=by
  refine ⟨h.parts,?_⟩
  intro x y hy hxy
  apply separated hk
  intro z hz hz'
  have outside : ¬ (t≤z∧z<t+area k+area k):=by
    rintro ⟨hl,hu⟩
    have hb:z<t+volume k e:=by unfold volume;lia
    rcases h.track hz hl hb with ⟨rfl,ha⟩|⟨rfl,ha,_⟩ <;>
      rcases h.track hz' hl hb with ⟨rfl,hb'⟩|⟨rfl,hb',_⟩ <;> first | exact hxy rfl | lia
  have hy':Output y:=by
    rcases origin A B C k t y with ⟨_,a⟩|⟨_,b⟩|c|rfl|rfl
    · exact (a hy).elim
    · exact (b hy).elim
    · exact c
    · have:=tmp_bounds (t:=t) hz';exfalso;lia
    · have:=tmp_bounds (t:=t+area k) hz';exfalso;lia
  have he:=(output_piece hy').inside hz'
  rcases origin A B C k t x with ⟨a,_⟩|⟨b,_⟩|c|rfl|rfl
  · exact different h.l (a.inside hz) he
  · exact different h.r (b.inside hz) he
  · exact hxy (output_unique h.dst hk c hy'
      (Piece.unique h.dst (output_piece c) (output_piece hy') hz hz'))
  · have:=tmp_bounds (t:=t) hz;lia
  · have:=tmp_bounds (t:=t+area k) hz;lia
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparatePartition
section SourceSeparateSeven
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
structure Blocks where
  p:K
  q:K
  r:K
  s:K
def first (v:Blocks) (z:K):=Blocks.mk (v.p+z) v.q v.r (v.p+v.s)
def second (v:Blocks) (z:K):=Blocks.mk v.p v.q (v.r+z) (v.r+(v.p+v.s))
def third (v:Blocks) (z:K):=Blocks.mk v.p (v.q+z) v.r (v.q+(v.r+v.s))
def fourth (v:Blocks) (z:K):=Blocks.mk (v.p+z) v.q (v.p+v.r) (v.q+v.s)
def fifth (v:Blocks) (z:K):=Blocks.mk (v.p+z) (v.p+v.q) (v.p+v.r) v.s
def sixth (v:Blocks) (z:K):=Blocks.mk v.p (v.p+v.q) v.r (v.s+z)
def seventh (v:Blocks) (z:K):=Blocks.mk (v.p+z) v.q v.r v.s
def seven (v:Blocks) (a b c d e f g:K) :=
  seventh (sixth (fifth (fourth (third (second (first v a) b) c) d) e) f) g
theorem seven_effect (v:Blocks) (a b c d e f g:K) :
    seven v a b c d e f g =
      ⟨v.p+(a+d+e+g),v.q+(c+e),v.r+(b+d),v.s+(a+b+c+f)⟩:=by
  have h2:(2:K)=0:=CharTwo.two_eq_zero
  have h4:(4:K)=0:=by rw [show (4:K)=2+2 by ring,h2,zero_add]
  unfold seven seventh sixth fifth fourth third second first
  dsimp only
  congr 1 <;> ring_nf <;> simp [h2,h4]
theorem products (a b c d e f g h:K) :
    let z₁:=(a+d)*(e+h)
    let z₂:=(c+d)*e
    let z₃:=a*(f+h)
    let z₄:=d*(g+e)
    let z₅:=(a+b)*h
    let z₆:=(c+a)*(e+f)
    let z₇:=(b+d)*(g+h)
    z₁+z₄+z₅+z₇=a*e+b*g∧z₃+z₅=a*f+b*h ∧
    z₂+z₄=c*e+d*g∧z₁+z₂+z₃+z₆=c*f+d*h:=by
  have h2:(2:K)=0:=CharTwo.two_eq_zero
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> simp [h2]
abbrev Mat:=Nat→Nat→K
def mul (n:Nat) (A B:Mat) (i j:Nat) :=
  ∑ t:Fin n,A i t.val * B t.val j
def quad (n:Nat) (A:Mat) (i j:Nat) :=
  Blocks.mk (A i j) (A i (n+j)) (A (n+i) j) (A (n+i) (n+j))
def nw (A:Mat):=A
def ne (n:Nat) (A:Mat):Mat:=fun i j => A i (n+j)
def sw (n:Nat) (A:Mat):Mat:=fun i j => A (n+i) j
def se (n:Nat) (A:Mat):Mat:=fun i j => A (n+i) (n+j)
theorem divide (n:Nat) (A B:Mat) (i j:Nat) :
    mul (n+n) A B i j = ∑ t:Fin n,
      (A i t.val * B t.val j + A i (n+t.val)*B (n+t.val) j):=by
  rw [mul,Fin.sum_univ_add,Finset.sum_add_distrib];rfl
theorem strassen (n:Nat) (A B C:Mat) (i j:Nat) :
    seven (quad n C i j)
      (mul n (A + se n A) (B + se n B) i j)
      (mul n (sw n A + se n A) B i j)
      (mul n A (ne n B + se n B) i j)
      (mul n (se n A) (sw n B + B) i j)
      (mul n (A + ne n A) (se n B) i j)
      (mul n (sw n A + A) (B + ne n B) i j)
      (mul n (ne n A + se n A) (sw n B + se n B) i j) =
    quad n (C + mul (n+n) A B) i j:=by
  rw [seven_effect]
  simp only [quad,Pi.add_apply,divide]
  congr 1 <;> apply congrArg (_ + ·) <;> unfold mul <;>
    simp only [← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro t _
  all_goals
    have h:=products (A i t.val) (A i (n+t.val)) (A (n+i) t.val) (A (n+i) (n+t.val))
      (B t.val j) (B t.val (n+j)) (B (n+t.val) j) (B (n+t.val) (n+j))
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateSeven
section SourceSeparateRoomChild
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
open Side
variable {e m z:Nat} {x y:Side} {q:Stage}
theorem child_eq (k t:Nat):childScratch k t=t+area k+area k:=rfl
theorem Room.avoid (h:Room A B C (2*k) t cap (volume k e)) (x:Side) :
    Avoids (pool A B C k t x) k (childScratch k t) e:=by
  intro z hl hu hz
  rw [child_eq] at hl hu
  rcases h.track hz (by omega) (by unfold volume;omega) with ⟨_,ha⟩|⟨_,_,ha⟩ <;> omega
theorem Room.child (h:Room A B C (2*k) t cap (volume k e)) (hk:0<k) (hs:q.Safe) :
    let v:=pool A B C k t
    Room (v q.child.left) (v q.child.right) (v q.child.dst) k (childScratch k t) cap e:=by
  have hh:=h.layout hk
  refine ⟨h.parts _,h.parts _,h.parts _,hh.disjoint _ _ hs.dest hs.l,hh.disjoint _ _ hs.dest hs.r,
    ?_,?_,?_,h.avoid _,h.avoid _,h.avoid _⟩
  · rw [child_eq];have:=h.lo;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _)
  · have:=h.hi;unfold volume at this;rw [child_eq];omega
  · have:=h.size;unfold volume at this;rw [child_eq];omega
def OutsideWork (C:Box) (k t e z:Nat) :=
  ¬C.Aligned (2*k) k z∧(z<t∨t+e≤z)
theorem OutsideWork.external (h:OutsideWork C (2*k) t (volume k e) z) :
    External (pool A B C k t) k z:=by
  intro x hx hz
  have hs:=h.2
  unfold volume at hs
  rcases origin A B C k t x with ⟨_,a⟩|⟨_,b⟩|c|rfl|rfl
  · exact a hx
  · exact b hx
  · exact h.1 ((output_piece c).inside hz)
  · have:=tmp_bounds (t:=t) hz;omega
  · have:=tmp_bounds (t:=t+area k) hz;omega
theorem OutsideWork.child (h:OutsideWork C (2*k) t (volume k e) z) (hy:Mutable y) :
    OutsideWork (pool A B C k t y) k (childScratch k t) e z:=by
  have hs:=h.2
  unfold volume at hs
  exact ⟨h.external y hy,by rw [child_eq];omega⟩
def Keep (M N:Mem) (C:Box) (k t e:Nat) :=
  ∀ z,65536≤z→OutsideWork C k t e z→ rd N z=rd M z
theorem Keep.trans (h:Keep M N C k t e) (h':Keep N P C k t e) :
    Keep M P C k t e:=fun z hz hu => (h' z hz hu).trans (h z hz hu)
structure Product (M N:Mem) (A B C:Box) (k t e:Nat):Prop where
  keep:Keep M N C k t e
  out : ∀ i<2*k,∀ j<2*k,C.get N i j=C.get M i j + mul (2*k) (A.get M) (B.get M) i j
theorem outside_tile (h:Room A B C (2*k) t cap (volume k e)) (hk:0<k)
    (hy:Mutable y) (hx:x≠y)
    (hz:(pool A B C k t x).Aligned (2*k) k z) :
    OutsideWork (pool A B C k t y) k (childScratch k t) e z:=by
  refine ⟨different ((h.layout hk).disjoint x y hy hx) hz,?_⟩
  by_contra ha
  exact h.avoid x z (by omega) (by omega) hz
theorem outside_box (h:Room A B C (2*k) t cap (volume k e)) (hk:0<k)
    (hy:Mutable y) (hx:x≠y)
    (hkeep:Keep M N (pool A B C k t y) k (childScratch k t) e)
    (hi:i<2*k) (hj:j<2*k) :
    values N (pool A B C k t) i j x=values M (pool A B C k t) i j x:=by
  apply same_get
  apply hkeep
  · have:=(h.parts x).lo
    unfold Box.atWord;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _)
  · exact outside_tile h hk hy hx (x:=x) ⟨i,hi,j/2,by lia,rfl⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateRoomChild
section SourceSeparateFactors
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
open Side
def leftFactor (n:Nat) (D:Mat):Nat→Mat
  | 0 => D + se n D
  | 1 => sw n D + se n D
  | 2 => D
  | 3 => se n D
  | 4 => D + ne n D
  | 5 => sw n D + D
  | _ => ne n D + se n D
def rightFactor (n:Nat) (D:Mat):Nat→Mat
  | 0 => D + se n D
  | 1 => D
  | 2 => ne n D + se n D
  | 3 => sw n D + D
  | 4 => se n D
  | 5 => D + ne n D
  | _ => sw n D + se n D
def move:Nat→Blocks→K→Blocks
  | 0 => first
  | 1 => second
  | 2 => third
  | 3 => fourth
  | 4 => fifth
  | 5 => sixth
  | _ => seventh
def cBlocks (f:Side→K):=Blocks.mk (f ca) (f cb) (f cc) (f cd)
def accum (q:Stage) (z:K) (f:Side→K) (x:Side) :=
  if x=q.child.dst then f x + z else f x
theorem move_eq (hp:p≤6) (f:Side→K) (z:K) :
    cBlocks (accum (schedule p) z ((schedule p).xadd f))=move p (cBlocks f) z:=by
  interval_cases p <;> rfl
theorem cBlocks_quad (A B C:Box) (k t:Nat) (M:Mem) (i j:Nat) :
    cBlocks (values M (pool A B C k t) i j)=quad (2*k) (C.get M) i j:=by
  simp only [cBlocks,values,pool,Box.shift_get,quad,zero_add,mul_zero]
theorem left_eq (hp:p≤6) (f:Side→K) (D:Mat) (n i j:Nat)
    (ha:f aa=D i j) (hb:f ab=D i (n+j)) (hc:f ac=D (n+i) j)
    (hd:f ad=D (n+i) (n+j)) :
    (schedule p).xadd f (schedule p).child.left=leftFactor n D p i j:=by
  interval_cases p
  · exact congrArg₂ (·+·) ha hd
  · exact congrArg₂ (·+·) hc hd
  · exact ha
  · exact hd
  · exact congrArg₂ (·+·) ha hb
  · exact congrArg₂ (·+·) hc ha
  · exact congrArg₂ (·+·) hb hd
theorem right_eq (hp:p≤6) (f:Side→K) (D:Mat) (n i j:Nat)
    (ha:f ba=D i j) (hb:f bb=D i (n+j)) (hc:f bc=D (n+i) j)
    (hd:f bd=D (n+i) (n+j)) :
    (schedule p).xadd f (schedule p).child.right=rightFactor n D p i j:=by
  interval_cases p
  · exact congrArg₂ (·+·) ha hd
  · exact ha
  · exact congrArg₂ (·+·) hb hd
  · exact congrArg₂ (·+·) hc ha
  · exact hd
  · exact congrArg₂ (·+·) ha hb
  · exact congrArg₂ (·+·) hc hd
variable {e:Nat}
theorem same_input (ha:A.Range (2*k) k cap) (hc:A.Disjoint C (2*k) k)
    (ht:Avoids A k t e) (hs:Keep M N C k t e)
    (hi:i<2*k) (hj:j<2*k):A.get N i j=A.get M i j:=by
  apply same_get
  apply hs
  · have:=ha.lo
    unfold Box.atWord;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _)
  have he:A.Aligned (2*k) k (A.atWord i (j/2)):=⟨i,hi,j/2,by lia,rfl⟩
  refine ⟨different hc he,?_⟩
  by_contra h
  exact ht _ (by lia) (by lia) he
theorem factor_eval (h:Room A B C (2*k) t cap e) (hp:p≤6) (hs:Keep M N C (2*k) t e)
    (hx:Changed N P (pool A B C k t) k (schedule p))
    (hi:i<2*k) (hj:j<2*k) :
    let v:=pool A B C k t
    let g:=(schedule p).child
    (v g.left).get P i j=leftFactor (2*k) (A.get M) p i j ∧
    (v g.right).get P i j=rightFactor (2*k) (B.get M) p i j:=by
  have he:=hx.2 i hi j hj
  constructor
  · refine (congrFun he _).trans (left_eq hp _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals simp only [values,pool,Box.shift_get,mul_zero,zero_add]
    all_goals exact same_input h.left h.l h.a hs (by lia) (by lia)
  · refine (congrFun he _).trans (right_eq hp _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals simp only [values,pool,Box.shift_get,mul_zero,zero_add]
    all_goals exact same_input h.right h.r h.b hs (by lia) (by lia)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateFactors
section SourceSeparateDelta
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
open Side
variable {e:Nat} {S:Mem}
def term (k:Nat) (A B:Mat) (p i j:Nat) :=
  mul (2*k) (leftFactor (2*k) A p) (rightFactor (2*k) B p) i j
structure Delta (M N:Mem) (A B C:Box) (k t e p:Nat):Prop where
  keep:Keep M N C (2*k) t (volume k e)
  update : ∀ S,Keep S M C (2*k) t (volume k e) → ∀ i<2*k,∀ j<2*k,
    quad (2*k) (C.get N) i j=move p (quad (2*k) (C.get M) i j) (term k (A.get S) (B.get S) p i j)
def ChildProduct (N P:Mem) (A B C:Box) (k t e p:Nat) :=
    let v:=pool A B C k t
    let g:=(schedule p).child
    Product N P (v g.left) (v g.right) (v g.dst) k (childScratch k t) e
theorem actual_term (h:Room A B C (2*k) t cap (volume k e))
    (hp:p≤6) (hs:Keep S M C (2*k) t (volume k e))
    (hx:Changed M N (pool A B C k t) k (schedule p))
    (hi:i<2*k) (hj:j<2*k) :
    let v:=pool A B C k t
    let g:=(schedule p).child
    mul (2*k) ((v g.left).get N) ((v g.right).get N) i j =
      term k (A.get S) (B.get S) p i j:=by
  dsimp only [term,mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [(factor_eval h hp hs hx hi u.isLt).1,(factor_eval h hp hs hx u.isLt hj).2]
theorem scalar_action (h:Room A B C (2*k) t cap (volume k e))
    (hk:0<k) (hp:p≤6) (hs:Keep S M C (2*k) t (volume k e))
    (hx:Changed M N (pool A B C k t) k (schedule p))
    (hy:ChildProduct N P A B C k t e p) (hi:i<2*k) (hj:j<2*k) :
    values P (pool A B C k t) i j =
      accum (schedule p) (term k (A.get S) (B.get S) p i j)
        (values N (pool A B C k t) i j):=by
  funext x
  unfold accum
  split
  · rename_i he
    subst x
    dsimp only [ChildProduct] at hy
    exact (hy.out i hi j hj).trans (congrArg (_ + ·) (actual_term h hp hs hx hi hj))
  · rename_i he
    dsimp only [ChildProduct] at hy
    exact outside_box h hk (safe hp).dest he hy.keep hi hj
theorem delta (h:Room A B C (2*k) t cap (volume k e))
    (hk:0<k) (hp:p≤6)
    (hx:Changed M N (pool A B C k t) k (schedule p))
    (hy:ChildProduct N P A B C k t e p) :
    Delta M P A B C k t e p:=by
  constructor
  · intro z hz ha
    dsimp only [ChildProduct] at hy
    exact (hy.keep z hz (ha.child (safe hp).dest)).trans (hx.1 z hz ha.external)
  intro S hs i hi j hj
  rw [← cBlocks_quad A B C k t P,← cBlocks_quad A B C k t M,
    scalar_action h hk hp hs hx hy hi hj,hx.2 i hi j hj,move_eq hp]
theorem of_quads {D E:Mat}
    (h : ∀ i<2*k,∀ j<2*k,quad (2*k) D i j=quad (2*k) E i j)
    (hi:i<2*(2*k)) (hj:j<2*(2*k)):D i j=E i j:=by
  by_cases ha:i<2*k
  · by_cases hb:j<2*k
    · exact congrArg Blocks.p (h i ha j hb)
    · have hu:=congrArg Blocks.q (h i ha (j-2*k) (by omega))
      simp only [quad,show 2*k+(j-2*k)=j by omega] at hu
      exact hu
  · by_cases hb:j<2*k
    · have hu:=congrArg Blocks.r (h (i-2*k) (by omega) j hb)
      simp only [quad,show 2*k+(i-2*k)=i by omega] at hu
      exact hu
    · have hu:=congrArg Blocks.s (h (i-2*k) (by omega) (j-2*k) (by omega))
      simp only [quad,show 2*k+(i-2*k)=i by omega,show 2*k+(j-2*k)=j by omega] at hu
      exact hu
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateDelta
