import PackedSeparateDelta
section SourceSeparateAllDelta
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
variable {e:Nat} {M₁ M₂ M₃ M₄ M₅ M₆:Mem}
theorem combined_eq (k:Nat) (A B C:Mat) (i j:Nat) :
    move 6 (move 5 (move 4 (move 3 (move 2 (move 1 (move 0 (quad (2*k) C i j)
      (term k A B 0 i j)) (term k A B 1 i j)) (term k A B 2 i j))
      (term k A B 3 i j)) (term k A B 4 i j)) (term k A B 5 i j)) (term k A B 6 i j) =
      quad (2*k) (C + mul (2*(2*k)) A B) i j:=by
  rw [show 2*(2*k)=2*k+2*k by lia]
  exact strassen (2*k) A B C i j
theorem allDelta (h₀:Delta M M₁ A B C k t e 0) (h₁:Delta M₁ M₂ A B C k t e 1)
    (h₂:Delta M₂ M₃ A B C k t e 2) (h₃:Delta M₃ M₄ A B C k t e 3)
    (h₄:Delta M₄ M₅ A B C k t e 4) (h₅:Delta M₅ M₆ A B C k t e 5)
    (h₆:Delta M₆ N A B C k t e 6) :
    Product M N A B C (2*k) t (volume k e):=by
  have a:=h₀.keep
  have b:=a.trans h₁.keep
  have c:=b.trans h₂.keep
  have d':=c.trans h₃.keep
  have e':=d'.trans h₄.keep
  have f:=e'.trans h₅.keep
  refine ⟨f.trans h₆.keep,?_⟩
  intro i hi j hj
  apply of_quads (D:=C.get N) (E:=C.get M + mul (2*(2*k)) (A.get M) (B.get M)) _ hi hj
  intro u hu v hv
  rw [h₆.update M f u hu v hv,h₅.update M e' u hu v hv,h₄.update M d' u hu v hv,
    h₃.update M c u hu v hv,h₂.update M b u hu v hv,h₁.update M a u hu v hv,
    h₀.update M (fun _ _ _ => rfl) u hu v hv,combined_eq]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateAllDelta
section SourceSeparateLeaves
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
variable {base e:Nat}
structure EntryMode (M:Mem) (sp base:Nat):Prop extends Mode M sp where
  eight:rd M 5208=8
  root:rd M 5001=toWord base
  floor:base≤sp
structure Done (M N:Mem) (sp:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  keep : ∀ z,Guard sp z→ rd N z=rd M z
  exit:if rd M 5000=rd M 5001 then rd N 6012=0∧rd N 5000=rd M 5000
      else rd N 6012=rd M 6012∧rd N 5000=rd M 5000 - 12
theorem Guard.protected {z:Nat} (h:Guard sp z) (hl:6400≤sp) (hu:sp+23≤7000) :
    Protected sp z:=by
  unfold Guard at h
  simp only [Protected,Stable,Active,Work.Saved,SafeReg,cells,List.mem_cons,List.not_mem_nil,
    or_false,not_or]
  repeat' apply And.intro <;> omega
theorem EntryMode.leaf (h:EntryMode M sp base) (hs:At M sp 64 t 0 0 0 A B C) :
    AtLeaf M sp false 0 :=
  ⟨⟨h.stackData,h.index 2 (by decide),h.index 5 (by decide),h.eight,h.nine,h.twelve⟩,
    hs.dim,hs.phase,by decide⟩
theorem Room.space (h:Room A B C 32 t M.size e) (hu:u≤16) :
    Space M A.base A.stride (C.base+u) C.stride 64:=by
  refine ⟨⟨h.left.lo,by have:=h.dst.lo;exact Bounds.step this,by have:=h.dst.stride;exact Nat.le_trans (by decide) this,?_⟩,
    h.left.hi,?_,?_⟩
  · intro i hi j hj
    have hz:=h.l i hi j (by omega)
    unfold Box.atWord at hz;omega
  · intro i hi
    have hz:=h.dst.hi i hi
    unfold Box.atWord at hz;omega
  · intro i hi
    have hz:=h.dst.size i hi
    unfold Box.atWord at hz;omega
theorem keep_full {z:Nat} (h : ¬C.Aligned (2*k) k z) :
    Beyond C.base C.stride (2*k) k z:=by
  intro i hi
  by_contra ht
  exact h ⟨i,hi,z-(C.base+i*C.stride),by omega,by unfold Box.atWord;omega⟩
attribute [local irreducible] semXIR turns turn
theorem at_leaf (I:Array Word) (h:EntryMode s.M sp base)
    (hs:At s.M sp 64 t 0 0 0 A B C) (hr:Room A B C 32 t s.M.size e) :
    Done s.M (turns I 10 s).M sp∧Product s.M (turns I 10 s).M A B C 32 t e:=by
  have hl:=hr.space (u:=0) (by decide)
  rw [Nat.add_zero] at hl
  have h₀:=fullProduct I h.on (h.leaf hs) hl (hr.space (u:=16) le_rfl) hs.args
    hr.right.lo (hr.right.hi 63 (by decide)) hr.dst.stride
    (by
      intro i hi j hj
      have:=hr.l i hi j hj
      unfold Box.atWord at this;omega)
    (by
      intro i hi j hj
      have:=hr.r i hi j hj
      unfold Box.atWord at this;omega)
  exact ⟨⟨h₀.inv,h₀.size,fun z hz => h₀.keep z (hz.protected h.low h.upper),h₀.exit⟩,
    ⟨fun z hz ho => h₀.value.keep z hz (keep_full ho.1),h₀.value.out⟩⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateLeaves
section SourceSeparateReturns
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
variable {base e z:Nat}
theorem guard_root (hl:6400≤sp):Guard sp 5001:=by unfold Guard;lia
theorem guard_eight (hl:6400≤sp):Guard sp 5208:=by unfold Guard;lia
theorem guard_push (h:Guard sp z):Guard (sp+12) z:=by
  unfold Guard at *;lia
theorem guard_below (hl:6400≤sp) (hu:sp+23≤7000) (ha:sp≤z) (hb:z<sp+11) :
    Guard (sp+12) z:=by unfold Guard;omega
theorem Done.before (h:Done N P sp) (hr:Remain M N sp) (ha:Mode M sp)
    (hs:rd N 5000=toWord sp):Done M P sp:=by
  have he:=h.exit
  rw [hs,← ha.stack,hr.keep _ (guard_root ha.low),hr.active] at he
  exact ⟨h.inv,h.size.trans hr.size,fun z hz => (h.keep _ hz).trans (hr.keep _ hz),he⟩
theorem Remain.ready (hr:Remain M N sp) (h:EntryMode M sp base) (hn:Mode N sp')
    (hh:sp≤sp'):EntryMode N sp' base :=
  ⟨hn,(hr.keep _ (guard_eight h.low)).trans h.eight,(hr.keep _ (guard_root h.low)).trans h.root,
    h.floor.trans hh⟩
theorem Done.back (h:Done N P (sp+12)) (hr:Remain M N sp)
    (ha:EntryMode M sp base) (hs:rd N 5000=toWord (sp+12)) :
    Remain M P sp∧EntryMode P sp base:=by
  have he:=h.exit
  have hm:=ha.upper
  have hl:=ha.floor
  have hne:toWord (sp+12)≠toWord base:=by
    intro h'
    have:=congrArg (fun a:Word => a.toNat) h'
    rw [toNat_toWord (by lia),toNat_toWord (by lia)] at this
    lia
  rw [hs,hr.keep _ (guard_root ha.low),ha.root,ite_eq_right hne,hr.active] at he
  have hs':rd P 5000=toWord sp:=by
    rw [he.2,← toWord_add]
    exact BitVec.add_sub_cancel (toWord sp) (toWord 12)
  have hr':Remain M P sp:=⟨h.inv,h.size.trans hr.size,he.1,
    fun z hz => (h.keep _ (guard_push hz)).trans (hr.keep _ hz)⟩
  exact ⟨hr',hr'.ready ha (hr'.mode ha.toMode hs' ha.low ha.upper) le_rfl⟩
def Resumes (M P:Mem) (sp base p n t:Nat) (A B C:Box):Prop :=
    if p=6 then Done M P sp else
      Remain M P sp∧EntryMode P sp base∧At P sp n t (p+1) 0 0 A B C
theorem Grid.resumes (h:Grid M N sp p t d A B C) (ha:EntryMode M sp base)
    (hr:Done N P (nextSp sp p)) :
    Resumes M P sp base p (4*(32*d)) t A B C:=by
  have hs:=h.mode.stack
  unfold Resumes
  split
  · rename_i he
    rw [nextSp,ite_eq_left he] at hr hs
    exact hr.before h.remain ha.toMode hs
  · rename_i he
    rw [nextSp,ite_eq_right he] at hr hs
    obtain ⟨hk,hu⟩:=hr.back h.remain ha hs
    exact ⟨hk,hu,(h.parent he).retain fun z hz hu =>
      hr.keep z (guard_below ha.low ha.upper hz hu)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateReturns
section SourceSeparateRecStage
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
variable {base e z m:Nat} {I:Array Word}
def Computes (I:Array Word) (k e n m:Nat) :=
  ∀ {s:St} {sp base t:Nat} {A B C:Box},EntryMode s.M sp base →
    At s.M sp (2*k) t 0 0 0 A B C→Room A B C k t s.M.size e →
    2*k<2^64→sp+m+23≤7000 →
    Done s.M (turns I n s).M sp∧Product s.M (turns I n s).M A B C k t e
theorem computes_base (I:Array Word):Computes I 32 0 10 0:=by
  intro s sp base t A B C h hs hr _ _
  exact at_leaf I h hs hr
structure AtRound (M:Mem) (sp base p k t e:Nat) (A B C:Box):Prop where
  mode:EntryMode M sp base
  here:At M sp (4*k) t p 0 0 A B C
  room:Room A B C (2*k) t M.size (volume k e)
attribute [local irreducible] semXIR turn turns
theorem Computes.stage (h:Computes I (32*d) e n m) (hd:0<d)
    (hsize:4*(32*d)<2^64) (hsp:sp+(m+12)+23≤7000) (hp:p≤6)
    (h₀:AtRound s.M sp base p (32*d) t e A B C) :
    Resumes s.M (turns I (d*d+n) s).M sp base p (4*(32*d)) t A B C ∧
    Delta s.M (turns I (d*d+n) s).M A B C (32*d) t e p:=by
  have hk:0<32*d:=by lia
  have h₁:=h₀.mode
  obtain ⟨hg,hx⟩:=grid_full I h₁.toMode h₀.here hd hsize hp (by lia) (h₀.room.layout hk)
  have hl:sp≤nextSp sp p:=by unfold nextSp;split <;> lia
  have hm:=hg.remain.ready h₁ hg.mode hl
  have hv:=h₀.room.child hk (safe hp)
  rw [← hg.remain.size] at hv
  obtain ⟨hr,hy⟩:=h (s:=turns I (d*d) s) hm hg.here hv (by lia)
    (by unfold nextSp;split <;> lia)
  rw [turns_add]
  exact ⟨hg.resumes h₁ hr,delta h₀.room hk hp hx hy⟩
theorem Computes.forward (h:Computes I (32*d) e n m) (hd:0<d)
    (hsize:4*(32*d)<2^64) (hsp:sp+(m+12)+23≤7000) (hp:p<6)
    (h₀:AtRound s.M sp base p (32*d) t e A B C) :
    let N:=(turns I (d*d+n) s).M
    AtRound N sp base (p+1) (32*d) t e A B C ∧
    Remain s.M N sp∧Delta s.M N A B C (32*d) t e p:=by
  obtain ⟨hr,hv⟩:=h.stage hd hsize hsp hp.le h₀
  rw [Resumes,ite_eq_right hp.ne] at hr
  exact ⟨⟨hr.2.1,hr.2.2,hr.1.size.symm ▸ h₀.room⟩,hr.1,hv⟩
theorem Computes.final (h:Computes I (32*d) e n m) (hd:0<d)
    (hsize:4*(32*d)<2^64) (hsp:sp+(m+12)+23≤7000)
    (h₀:AtRound s.M sp base 6 (32*d) t e A B C) :
    let N:=(turns I (d*d+n) s).M
    Done s.M N sp∧Delta s.M N A B C (32*d) t e 6:=by
  obtain ⟨hr,hv⟩:=h.stage hd hsize hsp le_rfl h₀
  rw [Resumes,ite_eq_left rfl] at hr
  exact ⟨hr,hv⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateRecStage
section SourceSeparateRecursive
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
variable {base e z m:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
theorem seven_turns (I:Array Word) (n:Nat) (s:St) :
    turns I (7*n) s=turns I n (turns I n (turns I n (turns I n
      (turns I n (turns I n (turns I n s)))))):=by
  rw [show 7*n=n+n+n+n+n+n+n by lia,turns_add,turns_add,turns_add,turns_add,turns_add,
    turns_add]
theorem Computes.double (h:Computes I (32*d) e n m) (hd:0<d) :
    Computes I (2*(32*d)) (volume (32*d) e) (7*(d*d+n)) (m+12):=by
  intro s sp base t A B C hm hs hr hsize hsp
  rw [show 2*(2*(32*d))=4*(32*d) by lia] at hs hsize
  have h₀:AtRound s.M sp base 0 (32*d) t e A B C:=⟨hm,hs,hr⟩
  obtain ⟨h₁,r₀,g₀⟩:=h.forward hd hsize hsp (by decide:0<6) h₀
  obtain ⟨h₂,r₁,g₁⟩:=h.forward hd hsize hsp (by decide:1<6) h₁
  obtain ⟨h₃,r₂,g₂⟩:=h.forward hd hsize hsp (by decide:2<6) h₂
  obtain ⟨h₄,r₃,g₃⟩:=h.forward hd hsize hsp (by decide:3<6) h₃
  obtain ⟨h₅,r₄,g₄⟩:=h.forward hd hsize hsp (by decide:4<6) h₄
  obtain ⟨h₆,r₅,g₅⟩:=h.forward hd hsize hsp (by decide:5<6) h₅
  obtain ⟨r₆,g₆⟩:=h.final hd hsize hsp h₆
  have ht:=((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).trans r₅
  rw [seven_turns]
  exact ⟨r₆.before ht hm.toMode h₆.mode.stack,allDelta g₀ g₁ g₂ g₃ g₄ g₅ g₆⟩
def effort:Nat→Nat
  | 0 => 10
  | l+1 => 7*((2^l)*(2^l)+effort l)
def scratch:Nat→Nat
  | 0 => 0
  | l+1 => volume (32*(2^l)) (scratch l)
theorem computed (I:Array Word) (l:Nat) :
    Computes I (32*(2^l)) (scratch l) (effort l) (12*l):=by
  induction l with
  | zero => exact computes_base I
  | succ l ih =>
    rw [scratch,effort,pow_succ,Nat.mul_succ 12 l,show 32*(2^l*2)=2*(32*(2^l)) by lia]
    exact ih.double (by positivity)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateRecursive
section SourceSeparateLaunch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp sp' p i j k t n d u cap:Nat} {a:Add} {A B C:Box} {w:Plan}
variable {e l:Nat}
structure Launch (M:Mem) (sp:Nat):Prop extends Entry M sp where
  on:rd M 6011≠0
  phase:rd M (sp+8)=0
  index : ∀ z<7,rd M (5200+z)=toWord z
  seven:rd M 5207=7
  eight:rd M 5208=8
  twelve:rd M 5212=12
  width:rd M 5232=32
structure Finished (M N:Mem) (sp:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  keep : ∀ z,Guard sp z→ rd N z=rd M z
  done:rd N 6012=0
  stack:rd N 5000=toWord sp
theorem Launch.ready (h:Launch M sp) (hr:Started M N sp) (hu:sp+23≤7000) :
    EntryMode N sp sp:=by
  have hs:=hr.stack
  refine ⟨⟨⟨⟨hs.inv,hs.room,hs.one,hs.zero,hs.size64⟩,hs.ptr,hs.base,Nat.le_trans hu (by decide),?_,?_,?_⟩,
    hr.on h.on,hs.active,?_,?_,hu⟩,?_,?_,le_rfl⟩
  all_goals try simp (disch:=decide) only [hr.low,h.seven,h.nine,h.twelve,h.eight,h.width,h.ptr]
  intro z hz
  exact (hr.low _ (Bounds.step (by decide)) (by lia) (Bounds.after (by decide)) (Bounds.after (by decide)) (Bounds.after (by decide)) (by lia)).trans
    (h.index z hz)
theorem Launch.here (h:Launch M sp) (hr:Started M N sp)
    (ha:Args M sp A.base A.stride B.base B.stride C.base C.stride)
    (hh:rd M (sp+6)=toWord (2*k)) (ht:rd M (sp+7)=toWord t) :
    At N sp (2*k) t 0 0 0 A B C :=
  ⟨hr.args ha,(hr.cell 6 (by decide)).trans hh,(hr.cell 7 (by decide)).trans ht,
    (hr.cell 8 (by decide)).trans h.phase,hr.row,hr.col⟩
theorem Launch.finished (h:Launch M sp) (hr:Started M N sp) (hu:sp+23≤7000)
    (he:Done N P sp):Finished M P sp:=by
  have hx:=h.ready hr hu
  have hf:=he.exit
  rw [hx.stack,hx.root,ite_eq_left rfl] at hf
  refine ⟨he.inv,he.size.trans hr.size,?_,hf.1,hf.2⟩
  intro z hz
  have hk:=he.keep _ hz
  unfold Guard at hz
  exact hk.trans (hr.keep z (Bounds.above hz.1) (by lia) (by lia) (by lia) (hz.2.2.2.1)
    (by lia) (by lia))
theorem Product.before (h:Product N P A B C k t e) (hr:Room A B C k t M.size e)
    (hs:Same M N):Product M P A B C k t e:=by
  refine ⟨fun z hz hx => (h.keep _ hz hx).trans (hs _ hz),?_⟩
  intro i hi j hj
  rw [h.out i hi j hj]
  unfold Box.get
  rw [hs.value hr.left.lo,hs.value hr.right.lo,hs.value hr.dst.lo]
theorem effort_pos (l:Nat):0<effort l:=by
  induction l with
  | zero => exact Nat.zero_lt_succ _
  | succ l ih => rw [effort];omega
attribute [local irreducible] semXIR turn turns beginRun
theorem launched (I:Array Word) (h:Launch s.M sp)
    (ha:Args s.M sp A.base A.stride B.base B.stride C.base C.stride)
    (hh:rd s.M (sp+6)=toWord (2*(32*2^l))) (ht:rd s.M (sp+7)=toWord t)
    (hs:Room A B C (32*2^l) t s.M.size (scratch l))
    (hz:2*(32*2^l)<2^64) (hu:sp+12*l+23≤7000) :
    Finished s.M (turns I (effort l) s).M sp ∧
    Product s.M (turns I (effort l) s).M A B C (32*2^l) t (scratch l):=by
  have hr:=start_reset I h.toEntry
  have hm:=h.ready hr (by lia)
  have hv:=h.here hr ha hh ht
  have hs':=hs
  rw [← hr.size] at hs'
  obtain ⟨he,hp⟩:=computed I l (s:=beginRun I s) hm hv hs' hz hu
  have hw:turns I (effort l) s=turns I (effort l) (beginRun I s):=by
    obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (effort_pos l).ne'
    rw [hn]
    exact started_turns I h.toEntry h.on n
  rw [hw]
  exact ⟨h.finished hr (by lia) he,hp.before hs hr.same⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Xor
end SourceSeparateLaunch
section SourceSeparateTriLoad
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
def atRow (i c:Nat):=matrixBase + 32768*i + c
def cell (M:Mem) (i j:Nat):=eval32 (lane M (atRow i 0) j)
def addHead:Op := .seq (.load 6062 6047) (.block [
  .op .shr 6062 6062 6043,.op .and 6062 6062 3017,.op .xor 6060 6046 3015,
  .op .xor 6061 6057 3015,.const 6063 0,.const 6073 64])
def addTail:List Prim:=[.op .add 6057 6057 6040,.op .add 6047 6047 6040,
    .op .sub 6048 6048 3006]
structure Config (M:Mem) (j i c n:Nat):Prop where
  ready:Tiny.Ready M
  stride:rd M 6040=toWord 32768
  shift:rd M 6043=Tiny.shift j
  pivot:rd M 6046=toWord (atRow j c)
  src:rd M 6047=toWord (atRow i (j/2))
  dst:rd M 6057=toWord (atRow i c)
  count:rd M 6048=toWord n
structure Loaded (M N:Mem) (j i c:Nat):Prop where
  ready:Tiny.Ready N
  val:rd N 6062=lane M (atRow i 0) j
  start:rd N 6060=toWord (atRow j c)
  target:rd N 6061=toWord (atRow i c)
  shift:rd N 6063=Tiny.shift 0
  count:rd N 6073=toWord 64
  keep : ∀ z,Tiny.away z→ rd N z=rd M z
theorem add_head (I:Array Word) (h:Config s.M j i c n) (hi:i<65536) (hj:j < i) :
    Loaded s.M (semXIR I addHead.ir s).M j i c:=by
  have hs:=h.ready.size
  have hb:atRow i (j/2)<2^64:=by unfold atRow matrixBase;lia
  simp only [addHead,Op.ir,semXIR]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply Tiny.Ready.block (h.ready.set (by decide) (by unfold Tiny.frozen;decide))
    simp +decide [Prim.dst,Tiny.frozen]
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.src,toNat_toWord hb,
        h.shift,h.ready.mask,read_shr]
    rfl
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.pivot,h.ready.zero]
    exact BitVec.xor_zero
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.dst,h.ready.zero]
    exact BitVec.xor_zero
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
    rfl
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
    rfl
  · intro z hz
    unfold Tiny.away at hz
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem atRow_next (i c:Nat):atRow i c + 32768=atRow (i+1) c:=by
  unfold atRow;lia
theorem add_tail (h:Config M j i c n) (hl:0<n) (hu:n<2^64) :
    Config (runPrims addTail M) j (i+1) c (n-1) ∧
    ∀ z,z≠6047→z≠6057→z≠6048→ rd (runPrims addTail M) z=rd M z:=by
  have hs:2^34≤M.size:=h.ready.size
  have keep (z:Nat) (h₁:z≠6047) (h₂:z≠6057) (h₃:z≠6048) :
      rd (runPrims addTail M) z=rd M z:=by
    simp only [addTail,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h₁),rd_set_ne (Ne.symm h₂),rd_set_ne (Ne.symm h₃)]
  refine ⟨⟨h.ready.block (by simp +decide [addTail,Prim.dst,Tiny.frozen]),
    (keep 6040 (by decide) (by decide) (by decide)).trans h.stride,
    (keep 6043 (by decide) (by decide) (by decide)).trans h.shift,
    (keep 6046 (by decide) (by decide) (by decide)).trans h.pivot,?_,?_,?_⟩,keep⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);apply lt_of_lt_of_le _ hs;decide)) only
      [addTail,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
    rw [h.src,h.stride]
    exact (toWord_add _ _).trans (congrArg toWord (atRow_next _ _))
  · simp (disch:=first | decide | ((try simp only [size_set]);apply lt_of_lt_of_le _ hs;decide)) only
      [addTail,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
    rw [h.dst,h.stride]
    exact (toWord_add _ _).trans (congrArg toWord (atRow_next _ _))
  · simp (disch:=first | decide | ((try simp only [size_set]);apply lt_of_lt_of_le _ hs;decide)) only
      [addTail,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
    rw [h.count,h.ready.one]
    exact sub_toWord hu hl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriLoad
section SourceSeparateTriRow
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
def side (M:Mem) (i c j:Nat):=eval32 (lane M (atRow i c) j)
def untouched (z:Nat):=Tiny.away z∧z≠6057∧z≠6047∧z≠6048
def Outside (i c z:Nat):=z < atRow i c∨atRow i c + 32≤z
structure Added (M N:Mem) (j i c n:Nat):Prop where
  config:Config N j (i+1) c (n-1)
  keep : ∀ z,untouched z→Outside i c z→ rd N z=rd M z
  changed : ∀ k<64,side N i c k=side M i c k + cell M i j * side M j c k
theorem Config.move (h:Config M j i c n) (hr:Tiny.Ready N)
    (hf : ∀ z,Tiny.away z→z < 65536→ rd N z=rd M z) :
    Config N j i c n:=by
  refine ⟨hr,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [hf _ (by unfold Tiny.away;decide) (by decide)]
  · exact h.stride
  · exact h.shift
  · exact h.pivot
  · exact h.src
  · exact h.dst
  · exact h.count
theorem add_result (h:Config M j i c n) (hp:Loaded M N j i c)
    (hl:0<n) (hu:n<2^64) (hr:Tiny.Ready P)
    (ht:Track true N (atRow i c) (atRow j c) 0 (rd N 6062) 64 P) :
    Added M (runPrims addTail P) j i c n:=by
  have hk (z:Nat) (hz:Tiny.away z) (ho:Outside i c z):rd P z=rd M z :=
    (ht.frame z hz (by unfold Tiny.outside;unfold Outside at ho;lia)).trans (hp.keep z hz)
  have hc:=h.move hr (fun z hz hb => hk z hz (by unfold Outside atRow matrixBase;lia))
  obtain ⟨hc',hf⟩:=add_tail hc hl hu
  refine ⟨hc',fun z hz ho => (hf z hz.2.2.1 hz.2.1 hz.2.2.2).trans (hk z hz.1 ho),?_⟩
  intro k hk
  have hs (a:Nat):lane N (atRow a c) k=lane M (atRow a c) k:=by
    unfold lane
    rw [hp.keep _ (by unfold Tiny.away atRow matrixBase;lia)]
  have hq (a:Nat):lane (runPrims addTail P) (atRow a c) k=lane P (atRow a c) k:=by
    unfold lane
    rw [hf _ (by unfold atRow matrixBase;lia) (by unfold atRow matrixBase;lia)
      (by unfold atRow matrixBase;lia)]
  unfold side cell
  rw [hq,ht.changed k (Nat.zero_le _) (hk),Tiny.result,ite_eq_left rfl,hs,hs,hp.val]
attribute [local irreducible] semXIR entryK
theorem step (I:Array Word) (h:Config s.M j i c n) (hi:i<65536)
    (hj:j < i) (hc:c+32≤32768) (hl:0<n) (hu:n<2^64) :
    Added s.M (semXIR I Solve.z107.ir s).M j i c n:=by
  let t:=semXIR I addHead.ir s
  have hp:=add_head I h hi hj
  have hz:(rd t.M 6062).toNat < 2^32:=by
    unfold t;rw [hp.val];exact half_lt _ _
  obtain ⟨hr,ht⟩:=Tiny.axpy (s:=t) I hp.ready (by decide:200≤202) (by decide)
    (le_refl 64) (by decide) hp.count (a:=atRow i c) (b:=atRow j c) (j:=0)
    (by unfold Tiny.room atRow matrixBase;lia) (by unfold Tiny.room atRow matrixBase;lia)
    (by unfold Tiny.apart atRow;lia) hp.target hp.start hp.shift hz
  have hr':=add_result h hp hl hu hr ht
  have eq:(semXIR I Solve.z107.ir s).M =
      runPrims addTail (semXIR I (Op.repeatK 202 6073 64 Dual.z8).ir t).M:=by
    rw [show Solve.z107=Op.seq addHead (.seq (.repeatK 202 6073 64 Dual.z8) (.block addTail)) from rfl,
      Op.ir,semXIR_seq,Op.ir,semXIR_seq,Op.ir,semXIR]
  rw [eq]
  exact hr'
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriRow
section SourceHybridDecoderPivots
namespace Quad.Eliminate
open Finset
set_option maxHeartbeats 500000
set_option maxRecDepth 4500
variable {E:Type} [Field E] [DecidableEq E] {n k:Nat}
theorem dormant (r:Fin n→Row E k) (i:Fin n) (hi : ∀ j,(r i).a j=0) :
    i∉pivots r:=by
  induction k with
  | zero => simp [pivots]
  | succ k ih =>
    rw [pivots,mem_union]
    refine not_or.mpr ⟨?_,ih _ ?_⟩
    · intro h
      have hm:mark r=some i:=by simpa using h
      exact mark_some hm (hi 0)
    intro j; simp [substitute,hi]
def rest (r:Fin n→Row E (k+1)):Fin n→Row E k:=fun i => substitute (leading r) (r i)
theorem leading_at (r:Fin n→Row E (k+1)) {i:Fin n} (h:mark r=some i) :
    leading r=r i:=by simp [leading,h]
theorem used (r:Fin n→Row E (k+1)) {i:Fin n} (h:mark r=some i) (j:Fin k) :
    (rest r i).a j=0:=by
  have hm:=mark_some h
  simp [rest,substitute,leading_at r h,hm]
theorem pivot_count (r:Fin n→Row E (k+1)) :
    (pivots r).card=(pivots (rest r)).card + if mark r=none then 0 else 1:=by
  rw [pivots]
  cases h:mark r with
  | none => simp; rfl
  | some i =>
    have hn:=dormant (rest r) i (used r h)
    rw [Option.toFinset_some,singleton_union]
    exact card_insert_of_notMem hn
def missed:{k:Nat}→(Fin n→Row E k)→Nat
  | 0,_ => 0
  | _+1,r => (if mark r=none then 1 else 0) + missed (rest r)
theorem exhausted (r:Fin n→Row E k):missed r + (pivots r).card=k:=by
  induction k with
  | zero => simp [pivots,missed]
  | succ k ih =>
    have:=ih (rest r)
    rw [missed,pivot_count]
    split <;> lia
theorem spare_available (r:Fin n→Row E (k+1)) (b:Nat)
    (h:k+1≤(pivots r).card+b) :
    (mark r=none→0 < b)∧k≤(pivots (rest r)).card+(b-(if mark r=none then 1 else 0)):=by
  have:=exhausted r
  have:=exhausted (rest r)
  rw [pivot_count] at h
  rw [missed] at *
  split <;> simp_all <;> omega
theorem failure_budget (M:Matrix E k n) (b:Nat)
    (h:k≤(basisSet M).card + b) :
    missed (homogeneous M)≤b:=by
  unfold basisSet at h
  have:=exhausted (homogeneous M);omega
def First (r:Fin n→Row E (k+1)) (z:Option (Fin n)) :=
  match z with
  | none => ∀ i,(r i).a 0=0
  | some i => (r i).a 0≠0 ∧ ∀ j < i,(r j).a 0=0
theorem first_mark (r:Fin n→Row E (k+1)):First r (mark r):=by
  cases hm:mark r with
  | none =>
    exact mark_none hm
  | some i =>
    exact ⟨mark_some hm,mark_first r hm⟩
theorem mark_unique (r:Fin n→Row E (k+1)) {z:Option (Fin n)}
    (h:First r z):mark r=z:=by
  have h':=first_mark r
  cases z with
  | none =>
    cases hm:mark r with
    | none => rfl
    | some i =>
      rw [hm] at h'
      exact False.elim (h'.1 (h i))
  | some i =>
    cases hm:mark r with
    | none => rw [hm] at h';exact False.elim (h.1 (h' i))
    | some j =>
      rw [hm] at h'
      rcases lt_trichotomy i j with hlt|he|hgt
      · exact False.elim (h.1 (h'.2 i hlt))
      · rw [he]
      · exact False.elim (h'.1 (h.2 j hgt))
theorem first_by_scan (r:Fin n→Row E (k+1)) {m:Nat}
    (label:Fin m→Option (Fin n)) (nonzero:Fin m→Prop)
    (ok : ∀ a,nonzero a ↔ ∃ i,label a=some i∧(r i).a 0≠0)
    (cover : ∀ i,(r i).a 0≠0 → ∃ a,label a=some i)
    (sel:Option (Fin m))
    (best:match sel with
      | none => ∀ a,¬nonzero a
      | some a => nonzero a ∧ ∀ b,nonzero b→(label a).map Fin.val≤(label b).map Fin.val) :
    mark r=sel.bind label:=by
  apply mark_unique
  cases sel with
  | none =>
    intro i
    by_contra he
    obtain ⟨a,ha⟩:=cover i he
    exact best a ((ok a).mpr ⟨i,ha,he⟩)
  | some a =>
    obtain ⟨i,hlabel,hz⟩:=(ok a).mp best.1
    rw [Option.bind_some,hlabel]
    refine ⟨hz,fun j hj => ?_⟩
    by_contra he
    obtain ⟨b,hb⟩:=cover j he
    have hh:=best.2 b ((ok b).mpr ⟨j,hb,he⟩)
    simp only [hlabel,hb,Option.map_some,Option.some_le_some] at hh
    omega
end Quad.Eliminate
end SourceHybridDecoderPivots
section SourceHybridDecoderProbe
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Scan
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b:Nat}
def pre:=Op.seq
  (.seq (.load 6018 6047) (.seq (.block [.op .shr 6018 6018 6043,.op .and 6018 6018 3017]) (.load 5123 5122)))
  (.block [.op .ltu 5124 5123 5120])
def choose:=Op.branch 6018 Solve.z80 Solve.z5
def post:=Op.block [.op .add 5122 5122 3006,.op .add 6049 6049 3006,.op .add 6047 6047 6040,
                       .op .sub 6048 6048 3006]
theorem probe_split (I:Array Word) (s:St) :
    semXIR I Solve.z81.ir s=semXIR I post.ir (semXIR I choose.ir (semXIR I pre.ir s)):=by
  simp only [pre,choose,post,Solve.z81,Op.ir,semXIR_seq]
def idAddr (j:Nat):=9672065024+j
def cell (j c:Nat):=matrixBase+32768*j+c/2
def shift (c:Nat):=32*(c%2)
def scalar (M:Mem) (j c:Nat):=lane M (matrixBase+32768*j) c
def valid (M:Mem) (j c:Nat):=scalar M j c≠0
def Index (M:Mem) (j:Nat):=rd M (idAddr j)
structure Active (M:Mem) (c j:Nat):Prop where
  p:rd M 6047=toWord (cell j c)
  i:rd M 5122=toWord (idAddr j)
  index:rd M 6049=toWord j
  left:rd M 6048=toWord (68096-j)
  sh:rd M 6043=toWord (shift c)
  mask:rd M 3017=0xffffffff
  stride:rd M 6040=toWord 32768
  one:rd M 3006=1
  zero:rd M 3015=0
theorem Active.copy {c j:Nat} (h:Active M c j)
    (hf : ∀ i,i=6047∨i=5122∨i=6049∨i=6048∨i=6043 ∨
      i=3017∨i=6040∨i=3006∨i=3015→ rd N i=rd M i) :
    Active N c j:=by
  constructor
  all_goals rw [hf _ (by decide)]
  all_goals first | exact h.p | exact h.i | exact h.index | exact h.left | exact h.sh | exact h.mask | exact h.stride | exact h.one | exact h.zero
theorem pre_ok (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (h:Active s.M c j) (hc:c < 65536) (hj:j < 68096) :
    let u:=semXIR I pre.ir s
    Inv u.M ∧
    (∀ i,i≠6018→i≠5123→i≠5124→ rd u.M i=rd s.M i) ∧
    rd u.M 6018=scalar s.M j c ∧
    rd u.M 5123=Index s.M j ∧
    rd u.M 5124=if Index s.M j < rd s.M 5120 then 1 else 0:=by
  have ha:(rd s.M 6047).toNat=cell j c:=by rw [h.p,toNat_toWord (by unfold cell matrixBase;lia)]
  have hb:(rd s.M 5122).toNat=idAddr j:=by rw [h.i,toNat_toWord (by unfold idAddr;lia)]
  have hc':(rd s.M 6043).toNat=shift c:=by rw [h.sh,toNat_toWord (by unfold shift;lia)]
  have h0:XOp.shr.eval (rd s.M (cell j c)) (rd s.M 6043) =
      rd s.M (cell j c) >>> shift c:=by simp [XOp.eval,hc',Nat.mod_eq_of_lt (show shift c < 64 by unfold shift;lia)]
  refine ⟨inv_sem _ (by simp +decide [pre,Op.ir,WF]) hi,?_,?_,?_,?_⟩
  · intro i h1 h2 h3
    simp only [pre,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h1),
      rd_set_ne (Ne.symm h2),rd_set_ne (Ne.symm h3)]
  all_goals
    simp (disch:=first | decide | ((try simp only [size_set]);(try unfold idAddr);omega)) only
      [pre,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,ha,hb,h0,h.mask]
    rfl
theorem word_xor (v:Word):v ^^^ (0:Word)=v:=BitVec.xor_zero
theorem choice_ok (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (h:rd s.M 3015=0) :
    let u:=semXIR I choose.ir s
    let win:=rd s.M 6018≠0∧rd s.M 5124≠0
    Inv u.M ∧
    (∀ i,i≠5120→i≠5121→ rd u.M i=rd s.M i) ∧
    rd u.M 5120=(if win then rd s.M 5123 else rd s.M 5120) ∧
    rd u.M 5121=(if win then rd s.M 6049 else rd s.M 5121):=by
  have he:semXIR I Solve.z5.ir s=s:=by
    simp only [Solve.z5,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,h,XOp.eval,word_xor]
    congr 1
    exact set_rd_self ..
  refine ⟨inv_sem _ (by simp +decide [choose,Solve.z80,Solve.z79,Solve.z5,Op.ir,WF]) hi,?_⟩
  have ht:semXIR I choose.ir s =
      if rd s.M 6018≠0∧rd s.M 5124≠0 then semXIR I Solve.z79.ir s else s:=by
    rw [choose,Op.ir,semXIR]
    by_cases hh:rd s.M 6018=0
    · simp [hh,he]
    rw [ite_eq_right hh,Solve.z80,Op.ir,semXIR]
    by_cases h':rd s.M 5124=0 <;> simp only [hh,h',he,ite_true,ite_false,ne_eq,not_true_eq_false,not_false_eq_true,and_self,and_false]
  rw [ht]
  split
  · refine ⟨?_,?_,?_⟩
    · intro i h0 h1
      simp only [Solve.z79,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h0),rd_set_ne (Ne.symm h1)]
    all_goals
      simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
        [Solve.z79,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h,XOp.eval,word_xor]
  · exact ⟨fun _ _ _ => rfl,rfl,rfl⟩
theorem readSum {a b x y:Nat} (ha:rd M x=toWord a) (hb:rd M y=toWord b) :
    XOp.add.eval (rd M x) (rd M y)=toWord (a+b) :=
  (congrArg₂ XOp.add.eval ha hb).trans (add_toWord a b)
theorem nextCell {x y:Nat} (ha:rd M x=toWord (cell j c)) (hb:rd M y=toWord 32768) :
    XOp.add.eval (rd M x) (rd M y)=toWord (cell (j+1) c) :=
  (readSum ha hb).trans (congrArg toWord (by unfold cell;lia))
theorem post_ok (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (h:Active s.M c j) (hj:j < 68096) :
    let u:=semXIR I post.ir s
    Inv u.M∧Active u.M c (j+1) ∧
    ∀ i,i≠5122→i≠6049→i≠6047→i≠6048→ rd u.M i=rd s.M i:=by
  have hf (i:Nat) (h1:i≠5122) (h2:i≠6049) (h3:i≠6047) (h4:i≠6048) :
      rd (semXIR I post.ir s).M i=rd s.M i:=by
    simp only [post,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h1),
      rd_set_ne (Ne.symm h2),rd_set_ne (Ne.symm h3),rd_set_ne (Ne.symm h4)]
  refine ⟨inv_sem _ (by simp +decide [post,Op.ir,WF]) hi,?_,hf⟩
  constructor
  · refine Eq.trans ?_ (nextCell h.p h.stride)
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [post,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [post,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.i,h.one]
    exact toWord_add _ 1
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [post,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.index,h.one]
    exact toWord_add _ 1
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [post,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.left,h.one]
    rw [show (1:Word)=toWord 1 by rfl,sub_toWord (Bounds.diff (by decide)) (by lia),Nat.sub_sub]
  all_goals rw [hf _ (by decide) (by decide) (by decide) (by decide)]
  all_goals first | exact h.sh | exact h.mask | exact h.stride | exact h.one | exact h.zero
def wins (M:Mem) (j c:Nat):=scalar M j c≠0∧Index M j < rd M 5120
instance (M:Mem) (j c:Nat):Decidable (wins M j c):=by unfold wins;infer_instance
def Free (i:Nat):=i≠6018∧i≠5120∧i≠5121∧i≠5122∧i≠5123 ∧
  i≠5124∧i≠6047∧i≠6048∧i≠6049∧i≠201∧i≠4
theorem probe_ok (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (h:Active s.M c j) (hc:c < 65536) (hj:j < 68096) :
    let u:=semXIR I Solve.z81.ir s
    Inv u.M∧Active u.M c (j+1)∧(∀ i,Free i→ rd u.M i=rd s.M i) ∧
      rd u.M 5120=(if wins s.M j c then Index s.M j else rd s.M 5120) ∧
      rd u.M 5121=(if wins s.M j c then toWord j else rd s.M 5121):=by
  let x:=semXIR I pre.ir s
  let y:=semXIR I choose.ir x
  have hx:2^34≤x.M.size:=(size_sem ..).symm ▸ hs
  have hy:2^34≤y.M.size:=(size_sem ..).symm ▸ hx
  obtain ⟨hi',hf,hu,hv,hr⟩:=pre_ok I hi hs h hc hj
  have h1:Active x.M c j:=h.copy (fun i hi => hf _ (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide))
  obtain ⟨hiv,hfv,h0,h2⟩:=choice_ok I hi' hx h1.zero
  have h2':Active y.M c j:=h1.copy (fun i hi => hfv _ (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide))
  obtain ⟨hiz,hz,hfz⟩:=post_ok I hiv hy h2' hj
  rw [probe_split]
  refine ⟨hiz,hz,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h18,h20,h21,h22,h23,h24,h47,h48,h49,_⟩:=hi
    exact (hfz i h22 h49 h47 h48).trans ((hfv i h20 h21).trans (hf _ h18 h23 h24))
  · rw [hfz _ (by decide) (by decide) (by decide) (by decide),h0,hu,hr,hv,hf 5120 (by decide) (by decide) (by decide)]
    by_cases ht:Index s.M j < rd s.M 5120
    · simp only [wins,ht,ite_true,ne_eq,show ((1:Word)=0)=False by decide,not_false_eq_true]
    · simp only [wins,ht,ite_false,ne_eq,not_true_eq_false,and_false]
  · rw [hfz _ (by decide) (by decide) (by decide) (by decide),h2,hu,hr,h1.index,hf 5121 (by decide) (by decide) (by decide)]
    by_cases ht:Index s.M j < rd s.M 5120
    · simp only [wins,ht,ite_true,ne_eq,show ((1:Word)=0)=False by decide,not_false_eq_true]
    · simp only [wins,ht,ite_false,ne_eq,not_true_eq_false,and_false]
end Lvm6.Hybrid.Decoder.Walk.Dense.Scan
end SourceHybridDecoderProbe
section SourceHybridDecoderSearch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Scan
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b:Nat}
def NoneID:=toWord 68096
def Hit (M:Mem) (c j i:Nat):=c≤ i∧i < j∧scalar M i c≠0
structure Best (M:Mem) (c j:Nat) (v arg:Word):Prop where
  least : ∀ i,Hit M c j i→v.toNat≤(Index M i).toNat
  witness:(v=NoneID∧arg=NoneID) ∨
    ∃ i,Hit M c j i∧v=Index M i∧arg=toWord i
theorem begin_best (M:Mem) (c:Nat):Best M c c NoneID NoneID :=
  ⟨fun _ h => False.elim (not_le_of_gt h.2.1 h.1),.inl ⟨rfl,rfl⟩⟩
theorem Best.next (h:Best M c j (rd M 5120) (rd M 5121)) (hc:c≤j)
    (hf : ∀ i,Free i→ rd N i=rd M i)
    (h0:rd N 5120=(if wins M j c then Index M j else rd M 5120))
    (h1:rd N 5121=(if wins M j c then toWord j else rd M 5121)) :
    Best N c (j+1) (rd N 5120) (rd N 5121):=by
  have hx (i:Nat):Index N i=Index M i:=hf _ (by unfold Free idAddr;lia)
  have hy (i:Nat):scalar N i c=scalar M i c:=by
    unfold scalar lane
    rw [hf _ (by unfold Free matrixBase;lia)]
  rw [h0,h1]
  split
  · rename_i hw
    refine ⟨?_,Or.inr ⟨j,⟨hc,Nat.lt_succ_self _,hy _ ▸ hw.1⟩,(hx j).symm,rfl⟩⟩
    intro i hi
    rw [hx]
    by_cases he:i=j
    · subst i; exact le_rfl
    have:=hi.2.1
    exact (Nat.le_of_lt hw.2).trans (h.least i ⟨hi.1,by lia,(hy i) ▸ hi.2.2⟩)
  · rename_i hw
    constructor
    · intro i hi
      rw [hx]
      have hg:scalar M i c≠0:=(hy i) ▸ hi.2.2
      by_cases he:i=j
      · subst i;exact le_of_not_gt (fun hb => hw ⟨hg,hb⟩)
      have:=hi.2.1
      exact h.least _ ⟨hi.1,by lia,hg⟩
    · rcases h.witness with h1|⟨i,h2,h3,h4⟩
      · exact .inl h1
      exact .inr ⟨i,⟨h2.1,Nat.lt_succ_of_lt h2.2.1,by rw [hy];exact h2.2.2⟩,
        h3.trans (hx i).symm,h4⟩
theorem Best.frame (h:Best M c j (rd M 5120) (rd M 5121))
    (hf : ∀ i,i≠201→i≠4→ rd N i=rd M i) :
    Best N c j (rd N 5120) (rd N 5121):=by
  have hx (i:Nat):Index N i=Index M i:=hf _ (by unfold idAddr;exact Bounds.after (by decide)) (by unfold idAddr;exact Bounds.after (by decide))
  have hy (i:Nat):scalar N i c=scalar M i c:=by
    unfold scalar lane
    rw [hf _ (by unfold matrixBase;lia) (by unfold matrixBase;lia)]
  have hz (i:Nat):Hit N c j i↔Hit M c j i:=by simp [Hit,hy]
  rw [hf _ (by decide) (by decide),hf _ (by decide) (by decide)]
  refine ⟨?_,?_⟩
  · intro i hi;rw [hx]; exact h.least _ ((hz i).mp hi)
  simpa only [hz,hx] using h.witness
structure Range (M N:Mem) (c j:Nat):Prop where
  inv:Inv N
  room:2^34≤N.size
  active:Active N c j
  best:Best N c j (rd N 5120) (rd N 5121)
  frame : ∀ i,Free i→ rd N i=rd M i
theorem Range.extra (h:Range M s.M c j)
    (hv:Inv t.M) (hs:s.M.size=t.M.size)
    (hf : ∀ i,i≠201→i≠4→ rd t.M i=rd s.M i) :
    Range M t.M c j:=by
  refine ⟨hv,hs ▸ h.room,h.active.copy (fun i hi => hf i (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide)),h.best.frame hf,?_⟩
  intro i hi
  have keep:=h.frame i hi
  obtain ⟨_,_,_,_,_,_,_,_,_,h201,h4⟩:=hi
  exact (hf i h201 h4).trans keep
theorem Range.step (I:Array Word) (h:Range M s.M c j)
    (hc:c < 65536) (hl:c≤j) (hj:j < 68096) :
    Range M (semXIR I Solve.z81.ir s).M c (j+1):=by
  obtain ⟨hi,ha,hf,h0,h1⟩:=probe_ok I h.inv h.room h.active hc hj
  exact ⟨hi,(size_sem ..).symm ▸ h.room,ha,h.best.next hl hf h0 h1,fun i h' =>
    (hf i h').trans (h.frame i h')⟩
def count (j:Nat):=min (68096-j) 4096
def batch:=Op.repeatK 201 6048 4096 Solve.z81
theorem scan (I:Array Word) (h:Range M s.M c j)
    (hc:c < 65536) (hl:c≤j) :
    Range M (semXIR I batch.ir s).M c (j+count j):=by
  apply count_limit I Solve.z81.ir (fun a u => Range M u.M c (j+a)) s h.inv
    (by decide) (by decide) (by decide) (by decide) h.active.left (Bounds.diff (by decide)) (by decide)
  · exact h.extra (inv_entryK h.inv (by decide)) (size_entryK ..).symm
      (fun i hc h4 => entryK_frame _ (Ne.symm hc) (Ne.symm h4))
  · intro a t ha h0
    have hx:=h0.step I hc (Bounds.step hl) (by omega)
    exact hx.extra (inv_decS hx.inv (by decide)) (size_decS ..).symm
      (fun i hc _ => rd_decS (Ne.symm hc) _)
theorem finished (h:Best M c 68096 (rd M 5120) (rd M 5121))
    (hb : ∀ i,c≤ i→i < 68096→Index M i < NoneID) :
    (rd M 5121=NoneID ∧ ∀ i,c≤ i→i < 68096→scalar M i c=0) ∨
    ∃ i,rd M 5121=toWord i∧Hit M c 68096 i ∧
      ∀ j,Hit M c 68096 j→(Index M i).toNat≤(Index M j).toNat:=by
  rcases h.witness with ⟨hv,ha⟩|⟨i,hi,hv,ha⟩
  · refine .inl ⟨ha,fun i hil hiu => ?_⟩
    by_contra hn
    exact (not_lt_of_ge (h.least i ⟨hil,hiu,hn⟩)) (hv.symm ▸ hb i hil hiu)
  · exact .inr ⟨i,ha,hi,fun j hj => hv ▸ h.least j hj⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Scan
end SourceHybridDecoderSearch
section SourceHybridDecoderMinimum
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Scan
open RecursionFast Lvm.X Lvm6.X Quad.Eliminate
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b:Nat}
structure Reflects {E:Type} [Field E] {k n:Nat}
    (M:Mem) (c:Nat) (r:Fin n→Row E (k+1)):Prop where
  bound : ∀ i,c≤ i→i < 68096→Index M i < NoneID
  source : ∀ i,Hit M c 68096 i →
    ∃ u,Index M i=toWord u.val∧(r (u:Fin n)).a 0≠0
  coverage : ∀ u,(r u).a 0≠0 → ∃ i,Hit M c 68096 i∧Index M i=toWord u.val
variable {E:Type} [Field E] [DecidableEq E] {k n:Nat} {r:Fin n→Row E (k+1)}
def Selected (M:Mem) (c:Nat) (r:Fin n→Row E (k+1)) :=
  match mark r with
  | none => rd M 5121=NoneID ∧ ∀ i,c≤ i→i < 68096→scalar M i c=0
  | some u => ∃ i,rd M 5121=toWord i∧Hit M c 68096 i∧Index M i=toWord u.val
omit [DecidableEq E] in
theorem Reflects.frame (h:Reflects M c r) (hf : ∀ i,Free i→ rd N i=rd M i) :
    Reflects N c r:=by
  have hx (i:Nat):Index N i=Index M i:=hf _ (by unfold Free idAddr;lia)
  have hy (i:Nat):scalar N i c=scalar M i c:=by
    unfold scalar lane
    rw [hf _ (by unfold Free matrixBase;lia)]
  refine ⟨?_,?_,?_⟩
  · simpa only [hx] using h.bound
  · simpa only [hx,Hit,hy] using h.source
  · simpa only [hx,Hit,hy] using h.coverage
theorem select (hn:n < 2^64) (h:Best M c 68096 (rd M 5120) (rd M 5121))
    (hr:Reflects M c r):Selected M c r:=by
  rcases finished h hr.bound with hdone|⟨i,hi,hgood,hbest⟩
  · have hm:mark r=none:=by
      apply mark_unique
      intro u
      by_contra hh
      obtain ⟨i,hu,_⟩:=hr.coverage _ hh
      exact hu.2.2 (hdone.2 i hu.1 hu.2.1)
    unfold Selected
    rw [hm];exact hdone
  obtain ⟨u,hu,hv⟩:=hr.source i hgood
  have hm:mark r=some u:=by
    apply mark_unique
    refine ⟨hv,fun x hx => ?_⟩
    by_contra hh
    obtain ⟨b,hb,he⟩:=hr.coverage x hh
    have hle:=hbest b hb
    rw [hu,he,toNat_toWord (by lia),toNat_toWord (by lia)] at hle
    lia
  unfold Selected
  rw [hm]
  exact ⟨i,hi,hgood,hu⟩
theorem ok (I:Array Word) (s:St) (hz:rd s.M 3015=0) :
    semXIR I Solve.z5.ir s=s:=by
  simp only [Solve.z5,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,hz,XOp.eval,word_xor,set_rd_self]
theorem progress (I:Array Word) (h:Range M s.M c j)
    (hc:c < 65536) (hl:c≤j) (hj:j≤68096) :
    let u:=semXIR I batch.ir s
    Range M u.M c (j+count j) ∧
    (if j+count j=68096 then semXIR I Solve.z85.ir s=semXIR I Solve.z84.ir u
     else semXIR I Solve.z85.ir s=u):=by
  have hh:=scan I h hc hl
  refine ⟨hh,?_⟩
  have he:semXIR I Solve.z85.ir s =
      semXIR I (.ite 6048 Solve.z5.ir Solve.z84.ir) (semXIR I batch.ir s):=by
    rw [Solve.z85,Op.ir,semXIR_seq];rfl
  rw [he,semXIR,hh.active.left]
  split
  · next hx =>
    rw [hx,ite_eq_left (by rfl)]
  · next hx =>
    have hg:toWord (68096 - (j + count j))≠0:=by
      intro ht
      have h':=congrArg BitVec.toNat ht
      rw [toNat_toWord (Bounds.diff (by decide))] at h'
      change 68096 - (j + count j)=0 at h'
      unfold count at hx h'
      lia
    rw [ite_eq_right hg,ok I _ hh.active.zero]
end Lvm6.Hybrid.Decoder.Walk.Dense.Scan
end SourceHybridDecoderMinimum
section SourceHybridDecoderSweep
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Scan
open RecursionFast Lvm.X Lvm6.X Quad.Eliminate
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b:Nat}
def Safe (i:Nat):=Free i∧i≠200∧i≠5003
def Same (M N:Mem) := ∀ i,Safe i→ rd N i=rd M i
theorem Same.trans {U:Mem} (ha:Same M N) (hb:Same N U):Same M U :=
  fun i hi => (hb i hi).trans (ha i hi)
theorem Same.external (h:Same M N) {i:Nat} (hi:65536≤ i):rd N i=rd M i :=
  h i (by unfold Safe Free;omega)
structure Flags (M:Mem):Prop where
  on:rd M 6011=1
  mode:rd M 6012=0
  arm:rd M 5150=1
  low:rd M 5200=0
  high:rd M 5201=1
theorem Flags.copy (h:Flags M) (hf:Same M N):Flags N :=
  ⟨(hf _ (by unfold Safe Free;decide)).trans h.on,
   (hf _ (by unfold Safe Free;decide)).trans h.mode,
   (hf _ (by unfold Safe Free;decide)).trans h.arm,
   (hf _ (by unfold Safe Free;decide)).trans h.low,
   (hf _ (by unfold Safe Free;decide)).trans h.high⟩
def flags:=Op.seq (.block [.op .eq 5003 5150 5200]) (.block [.op .eq 5003 5150 5201])
theorem enter (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size) (h:Flags s.M) :
    let u:=semXIR I flags.ir s
    Inv u.M∧2^34≤u.M.size∧(∀ i,i≠5003→ rd u.M i=rd s.M i) ∧
    semXIR I Solve.z116.ir s=semXIR I Solve.z85.ir u:=by
  let t:=semXIR I (.blk [.op .eq 5003 5150 5200]) s
  have ht:2^34≤t.M.size:=(size_sem ..).symm ▸ hs
  have hz:rd t.M 5003=0:=by
    unfold t;rw [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (Bounds.below hs),h.arm,h.low];rfl
  have hw:rd (semXIR I flags.ir s).M 5003=1:=by
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [flags,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.arm,h.high]
    rfl
  refine ⟨inv_sem _ (by simp +decide [flags,Op.ir,WF]) hi,(size_sem ..).symm ▸ hs,?_,?_⟩
  · intro i he
    simp only [flags,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm he)]
  · rw [Solve.z116,Op.ir,semXIR,h.on,ite_eq_right (by decide)]
    rw [Solve.z115,Op.ir,semXIR,h.mode,ite_eq_left rfl]
    rw [Solve.z114,Op.ir,semXIR_seq]
    change semXIR I (.ite 5003 Solve.z78.ir Solve.z113.ir) t=_
    rw [semXIR,hz,ite_eq_left rfl,Solve.z113,Op.ir,semXIR_seq]
    have eq:semXIR I (Op.block [.op .eq 5003 5150 5201]).ir t=semXIR I flags.ir s:=by
      simp only [flags,Op.ir,semXIR_seq];rfl
    rw [eq]
    change semXIR I (.ite 5003 Solve.z85.ir Solve.z112.ir) (semXIR I flags.ir s)=_
    rw [semXIR,hw,ite_eq_right (by decide)]
theorem Best.move (h:Best M c j (rd M 5120) (rd M 5121))
    (hf : ∀ i,i≠200→i≠5003→ rd N i=rd M i) :
    Best N c j (rd N 5120) (rd N 5121):=by
  have hx (i:Nat):Index N i=Index M i:=hf _ (by unfold idAddr;exact Bounds.after (by decide)) (by unfold idAddr;exact Bounds.after (by decide))
  have hy (i:Nat):scalar N i c=scalar M i c:=by
    unfold scalar lane
    rw [hf _ (by unfold matrixBase;lia) (by unfold matrixBase;lia)]
  have hz (i:Nat):Hit N c j i↔Hit M c j i:=by simp [Hit,hy]
  rw [hf _ (by decide) (by decide),hf _ (by decide) (by decide)]
  refine ⟨?_,?_⟩
  · intro i hi;rw [hx];exact h.least _ ((hz i).mp hi)
  simpa only [hz,hx] using h.witness
structure Scanning (M:Mem) (c j:Nat):Prop where
  inv:Inv M
  room:2^34≤M.size
  flags:Flags M
  active:Active M c j
  best:Best M c j (rd M 5120) (rd M 5121)
theorem Scanning.transfer (h:Scanning M c j) (hi:Inv N) (hs:2^34≤N.size)
    (hf : ∀ i,i≠200→i≠5003→ rd N i=rd M i):Scanning N c j :=
  ⟨hi,hs,h.flags.copy (fun i h => hf i h.2.1 h.2.2),
   h.active.copy (fun i h => hf _ (by rintro rfl;revert h;decide) (by rintro rfl;revert h;decide)),h.best.move hf⟩
def steps (j:Nat):=(68096-j+4095)/4096
def turns (I:Array Word) (n:Nat) (s:St):=iterL (semXIR I Solve.z116.ir) 200 n s
theorem complete {j c:Nat} {s:St} (I:Array Word) (h:Scanning s.M c j) (hc:c < 65536)
    (hl:c≤j) (hj:j < 68096) :
    ∃ t:St,Same s.M t.M∧Scanning t.M c 68096 ∧
      turns I (steps j) s=decS 200 (semXIR I Solve.z84.ir t):=by
  obtain ⟨hi,hs,hf,he⟩:=enter I h.inv h.room h.flags
  let x:=semXIR I flags.ir s
  let y:=semXIR I batch.ir x
  have hx:Scanning x.M c j:=h.transfer hi hs (fun i _ h => hf i h)
  have hxy:Range x.M x.M c j:=⟨hi,hs,hx.active,hx.best,fun _ _ => rfl⟩
  have hp:=progress I hxy hc hl hj.le
  have hm:Same s.M y.M:=fun i hi => (hp.1.frame i hi.1).trans (hf _ hi.2.2)
  have hy:Scanning y.M c (j+count j) :=
    ⟨hp.1.inv,hp.1.room,h.flags.copy hm,hp.1.active,hp.1.best⟩
  by_cases hdone:j+count j=68096
  · have hh:=hp.2
    rw [ite_eq_left hdone] at hh
    have h1:steps j=1:=by unfold count at hdone;unfold steps;lia
    refine ⟨y,hm,hdone ▸ hy,?_⟩
    rw [h1,turns,iterL,iterL,he,hh]
  have hnext:j+count j < 68096:=by unfold count at *;lia
  have hup:j < j+count j:=by unfold count;lia
  have h2:steps j=steps (j+count j)+1:=by unfold steps count at *;lia
  have hz:Scanning (decS 200 y).M c (j+count j) :=
    hy.transfer (inv_decS hy.inv (by decide)) ((size_decS ..).symm ▸ hy.room)
      (fun i h _ => rd_decS (Ne.symm h) _)
  obtain ⟨z,hf',hz',he'⟩:=complete I hz hc (hl.trans hup.le) hnext
  have hm':Same y.M (decS 200 y).M:=fun i hi => rd_decS (Ne.symm hi.2.1) _
  refine ⟨z,hm.trans (hm'.trans hf'),hz',?_⟩
  have hh:=hp.2
  rw [ite_eq_right hdone] at hh
  rw [h2,turns,iterL,he,hh];exact he'
termination_by 68096-j
decreasing_by lia
end Lvm6.Hybrid.Decoder.Walk.Dense.Scan
end SourceHybridDecoderSweep
section SourceHybridDecoderDispatch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Dispatch
open RecursionFast Lvm.X Lvm6.X Tiny Solve
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
attribute [local irreducible] semXIR
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a:Nat}
structure State (M:Mem) (j:Nat):Prop where
  ready:Ready M
  on:rd M 6011=1
  off:rd M 6012=0
  phase:rd M 5150=toWord j
  constants : ∀ i,i < 5→ rd M (5200+i)=toWord i
theorem State.move (h:State M j) (hr:Ready N)
    (hf : ∀ i,i≠5003→ rd N i=rd M i):State N j :=
  ⟨hr,(hf _ (by decide)).trans h.on,(hf _ (by decide)).trans h.off,(hf _ (by decide)).trans h.phase,
    fun i hi => (hf _ (Bounds.after (by decide))).trans (h.constants i hi)⟩
def branch (i:Nat) (p q:Op) :=
  Op.seq (.block [.op .eq 5003 5150 (5200+i)]) (.branch 5003 p q)
def Goes (I:Array Word) (s:St) (j:Nat) (p q:Op) :=
   ∃ t:St,State t.M j∧(∀ i,i≠5003→ rd t.M i=rd s.M i) ∧
     semXIR I p.ir s=semXIR I q.ir t
theorem refl (I:Array Word) (s:St) (h:State s.M j) (p:Op) :
    Goes I s j p p:=⟨s,h,fun _ _ => rfl,rfl⟩
theorem branch_ok (I:Array Word) (s:St) (h:State s.M j) (hi:i < 5) (hj:j≤5)
    (p q:Op):Goes I s j (branch i p q) (if i=j then p else q):=by
  let u:=semXIR I (.blk [.op .eq 5003 5150 (5200+i)]) s
  have hv:Ready u.M:=by
    unfold u;rw [semXIR]
    exact h.ready.block (by simp +decide [Tiny.frozen,Prim.dst])
  have hf (k:Nat) (he:k≠5003):rd u.M k=rd s.M k:=by
    unfold u;rw [semXIR];exact rd_set_ne (Ne.symm he)
  refine ⟨u,h.move hv hf,hf,?_⟩
  rw [branch,Op.ir,semXIR_seq]
  change semXIR I (.ite 5003 p.ir q.ir) u=_
  rw [semXIR]
  have hs:=h.ready.size
  have hx:rd u.M 5003=XOp.eq.eval (toWord j) (toWord i):=by
    unfold u;rw [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (Bounds.below hs),h.phase,h.constants _ hi]
  rw [hx]
  by_cases h1:i=j
  · subst i;rw [ite_eq_left rfl,ite_eq_right]
    simp [XOp.eval]
  · have hn:toWord j≠toWord i:=by
      intro e;apply h1
      have e':=congrArg BitVec.toNat e
      rw [toNat_toWord (Nat.lt_of_le_of_lt hj (by decide)),toNat_toWord (Nat.lt_trans hi (by decide))] at e'
      exact e'.symm
    rw [ite_eq_right h1,ite_eq_left]
    simp only [XOp.eval,ite_eq_right hn]
theorem skip (I:Array Word) (s:St) (h:State s.M j) (hi:i < 5) (hj:j≤5)
    (hne:i≠j) (p q b:Op) (next : ∀ t:St,State t.M j→Goes I t j q b) :
    Goes I s j (branch i p q) b:=by
  have hx:=branch_ok I s h hi hj p q
  rw [ite_eq_right hne] at hx
  obtain ⟨t,ht,hf,he⟩:=hx
  obtain ⟨u,hu,hg,he'⟩:=next _ ht
  exact ⟨u,hu,fun i hh => (hg i hh).trans (hf i hh),he.trans he'⟩
theorem take (I:Array Word) (s:St) (h:State s.M j) (hi:j < 5)
    (p q:Op):Goes I s j (branch j p q) p:=by
  have hx:=branch_ok I s h hi hi.le p q
  rw [ite_eq_left rfl] at hx;exact hx
theorem idle (I:Array Word) (s:St) (h:State s.M j) :
    semXIR I z116.ir s=semXIR I z114.ir s:=by
  rw [z116,Op.ir,semXIR,h.on,ite_eq_right (by decide)]
  rw [z115,Op.ir,semXIR,h.off,ite_eq_left rfl]
theorem start (I:Array Word) (s:St) (h:State s.M j) (p:Op) (hh:Goes I s j z114 p) :
    Goes I s j z116 p:=by
  obtain ⟨t,ht,hf,he⟩:=hh
  exact ⟨t,ht,hf,(idle I s h).trans he⟩
theorem phase0 (I:Array Word) (s:St) (h:State s.M 0):Goes I s 0 z116 z78:=by
  apply start I s h
  exact take I s h (by decide) z78 z113
theorem phase1 (I:Array Word) (s:St) (h:State s.M 1):Goes I s 1 z116 z85:=by
  apply start I s h
  apply skip (i:=0) I _ h (by decide) (by decide) (by decide) z78 z113
  clear h s;intro s h
  exact take I s h (by decide) z85 z112
theorem phase2 (I:Array Word) (s:St) (h:State s.M 2):Goes I s 2 z116 z93:=by
  apply start I s h
  apply skip (i:=0) I _ h (by decide) (by decide) (by decide) z78 z113
  clear h s;intro s h
  apply skip (i:=1) I _ h (by decide) (by decide) (by decide) z85 z112
  clear h s;intro s h
  exact take I s h (by decide) z93 z111
theorem phase3 (I:Array Word) (s:St) (h:State s.M 3):Goes I s 3 z116 z97:=by
  apply start I s h
  apply skip (i:=0) I _ h (by decide) (by decide) (by decide) z78 z113
  clear h s;intro s h
  apply skip (i:=1) I _ h (by decide) (by decide) (by decide) z85 z112
  clear h s;intro s h
  apply skip (i:=2) I _ h (by decide) (by decide) (by decide) z93 z111
  clear h s;intro s h
  exact take I s h (by decide) z97 z110
theorem phase4 (I:Array Word) (s:St) (h:State s.M 4):Goes I s 4 z116 z105:=by
  apply start I s h
  apply skip (i:=0) I _ h (by decide) (by decide) (by decide) z78 z113
  clear h s;intro s h
  apply skip (i:=1) I _ h (by decide) (by decide) (by decide) z85 z112
  clear h s;intro s h
  apply skip (i:=2) I _ h (by decide) (by decide) (by decide) z93 z111
  clear h s;intro s h
  apply skip (i:=3) I _ h (by decide) (by decide) (by decide) z97 z110
  clear h s;intro s h
  exact take I s h (by decide) z105 z109
theorem phase5 (I:Array Word) (s:St) (h:State s.M 5):Goes I s 5 z116 z109:=by
  apply start I s h
  apply skip (i:=0) I _ h (by decide) (by decide) (by decide) z78 z113
  clear h s;intro s h
  apply skip (i:=1) I _ h (by decide) (by decide) (by decide) z85 z112
  clear h s;intro s h
  apply skip (i:=2) I _ h (by decide) (by decide) (by decide) z93 z111
  clear h s;intro s h
  apply skip (i:=3) I _ h (by decide) (by decide) (by decide) z97 z110
  clear h s;intro s h
  apply skip (i:=4) I _ h (by decide) (by decide) (by decide) z105 z109
  clear h s;intro s h
  exact refl I s h z109
end Lvm6.Hybrid.Decoder.Walk.Dense.Dispatch
end SourceHybridDecoderDispatch
section SourceHybridDecoderPadding
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Fills
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
variable {s t:St} {M N:Mem} {I:Array Word} {b n a c k j i:Nat}
attribute [local irreducible] semXIR entryK
def Usable (i:Nat):=i≠4∧i≠201∧i≠202∧i≠6321∧i≠6326∧i≠6327∧i≠6328∧i≠6330
structure Regs (M:Mem) (j:Nat):Prop where
  cursor:rd M 6328=toWord (rhsBase + 48*j)
  mask:rd M 3017=0xffffffff
  offset:rd M 5237=toWord 37
  stride:rd M 6116=toWord 48
  one:rd M 3006=1
  zero:rd M 3015=0
def update (v:Word) (i:Nat):=if i < 37 then v else if i=37 then v &&& 0xffffffff else 0
def row (j:Nat):=rhsBase + 48*j
def first:=Op.seq (.block [.op .add 6326 6328 5237])
  (.seq (.load 6327 6326) (.block [.op .and 6327 6327 3017]))
def second:=Op.seq (.store 6326 6327) (.block [.const 6321 10])
def third:=Op.repeatK 202 6321 10 Solve.z1
def fourth:=Op.block [.op .add 6328 6328 6116,.op .sub 6330 6330 3006]
theorem split (I:Array Word) (s:St) :
    semXIR I Solve.z2.ir s =
      semXIR I fourth.ir (semXIR I third.ir (semXIR I second.ir (semXIR I first.ir s))):=by
  simp only [Solve.z2,first,second,third,fourth,Op.ir,semXIR_seq]
def spare (i:Nat):=i≠6326∧i≠6327
theorem head (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hj:j < 84192) (hr:Regs s.M j) :
    let x:=semXIR I first.ir s
    Inv x.M∧(∀ i,spare i→ rd x.M i=rd s.M i) ∧
    rd x.M 6326=toWord (row j+37) ∧
    rd x.M 6327=rd s.M (row j+37) &&& 0xffffffff:=by
  let p:=semXIR I (.blk [.op .add 6326 6328 5237]) s
  let q:=semXIR I (.load 6327 6326) p
  have hp:2^34≤p.M.size:=(size_sem ..).symm ▸ hs
  have hq:2^34≤q.M.size:=(size_sem ..).symm ▸ hp
  have hpf {i:Nat} (h:i≠6326):rd p.M i=rd s.M i:=by
    unfold p; rw [semXIR];exact rd_set_ne (Ne.symm h)
  have ht:rd p.M 6326=toWord (row j+37):=by
    unfold p;rw [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (Bounds.below hs),hr.cursor,hr.offset]
    exact toWord_add _ _
  have hqf {i:Nat} (h:i≠6327):rd q.M i=rd p.M i:=by
    unfold q;rw [semXIR];exact rd_set_ne (Ne.symm h)
  have hx:rd q.M 6327=rd s.M (row j+37):=by
    unfold q;rw [semXIR];dsimp only
    rw [rd_set_self (Bounds.below hp),ht,toNat_toWord (by unfold row rhsBase;lia),hpf (by unfold row rhsBase;lia)]
  refine ⟨inv_sem _ (by simp +decide [first,Op.ir,WF]) hi,?_,?_,?_⟩
  · intro i hu
    simp only [first,Op.ir,semXIR_seq,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm hu.1),rd_set_ne (Ne.symm hu.2)]
  · simp only [first,Op.ir,semXIR_seq]
    change rd (semXIR I (.blk _) q).M 6326=_
    rw [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (by decide),hqf (by decide),ht]
  · simp only [first,Op.ir,semXIR_seq]
    change rd (semXIR I (.blk _) q).M 6327=_
    rw [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (Bounds.below hq),hx,hqf (by decide),hpf (by decide),hr.mask]
    rfl
theorem first_two (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hj:j < 84192) (hr:Regs s.M j) :
    let v:=semXIR I second.ir (semXIR I first.ir s)
    Inv v.M∧rd v.M 6321=toWord 10∧Pad (row j+37) v.M 0 ∧
      ∀ i,i≠4→i≠6321→spare i →
      rd v.M i=if i=row j+37 then rd s.M i &&& 0xffffffff else rd s.M i:=by
  let x:=semXIR I first.ir s
  let y:=semXIR I (.store 6326 6327) x
  let z:=semXIR I (.blk [.const 6321 10]) y
  have hx:2^34≤x.M.size:=(size_sem ..).symm ▸ hs
  have hy:2^34≤y.M.size:=(size_sem ..).symm ▸ hx
  obtain ⟨hv,hf,ha,hb⟩:=head I hi hs hj hr
  have ht (i:Nat) (he:i≠4):rd y.M i =
      if i=row j+37 then rd s.M (row j+37) &&& 0xffffffff else rd x.M i:=by
    unfold y;rw [semXIR]
    exact (rd_storeM hv (v:=6327) ha (by unfold regs row rhsBase;exact Bounds.offset (by decide)) (by unfold row rhsBase;lia)
      (by change _ < x.M.size;unfold row rhsBase;lia) (by decide) (by decide) he).trans
        (congrArg (fun v => if i=row j+37 then v else rd x.M i) hb)
  have hz {i:Nat} (he:i≠6321):rd z.M i=rd y.M i:=by
    unfold z;rw [semXIR];exact rd_set_ne (Ne.symm he)
  simp only [second,Op.ir,semXIR_seq]
  refine ⟨inv_sem _ (by simp +decide [WF]) (inv_sem _ (by simp +decide [WF]) hv),?_,?_,?_⟩
  · change rd z.M 6321=_
    unfold z;rw [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (Bounds.below hy)];rfl
  · change Pad _ z.M _
    unfold Pad
    rw [hz (by decide),ht _ (by decide),ite_eq_right (by unfold row rhsBase;lia),ha,
        hz (by decide),ht _ (by decide),ite_eq_right (by unfold row rhsBase;lia),hf _ (by simp +decide [spare]),
        hz (by decide),ht _ (by decide),ite_eq_right (by unfold row rhsBase;lia),hf _ (by simp +decide [spare])]
    exact ⟨rfl,hr.zero,hr.one⟩
  · intro i h4 h1 hsp
    change rd z.M i=_
    rw [hz h1,ht i h4,hf i hsp]; split <;> subst_vars <;> rfl
theorem tail (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hr:Regs s.M j) :
    let u:=semXIR I fourth.ir s
    Inv u.M∧Regs u.M (j+1) ∧
    (∀ i,i≠6328→i≠6330→ rd u.M i=rd s.M i):=by
  have hf (i:Nat) (h1:i≠6328) (h2:i≠6330) :
      rd (semXIR I fourth.ir s).M i=rd s.M i:=by
    simp only [fourth,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h1),rd_set_ne (Ne.symm h2)]
  refine ⟨inv_sem _ (by simp +decide [fourth,Op.ir,WF]) hi,⟨?_,?_,?_,?_,?_,?_⟩,hf⟩
  · simp only [fourth,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne (by decide:6330≠6328),rd_set_self (Bounds.below hs:6328 < s.M.size),hr.cursor,hr.stride]
    rw [show rhsBase+48*(j+1)=rhsBase+48*j+48 by lia]
    exact toWord_add _ _
  all_goals rw [hf _ (by decide) (by decide)]
  all_goals first | exact hr.one | exact hr.zero | exact hr.offset | exact hr.stride | exact hr.mask
theorem pads (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hj:j < 84192) (hr:Regs s.M j) :
    let u:=semXIR I Solve.z2.ir s
    Inv u.M∧Regs u.M (j+1) ∧
    (∀ i,Usable i→(i < row j∨row j+48≤ i)→ rd u.M i=rd s.M i) ∧
    (∀ i,i < 48→ rd u.M (row j+i)=update (rd s.M (row j+i)) i):=by
  let v:=semXIR I second.ir (semXIR I first.ir s)
  let t:=semXIR I third.ir v
  obtain ⟨hv,hn,hj',hvf⟩:=first_two I hi hs hj hr
  have hmv:2^34≤v.M.size :=
    ((size_sem ..).trans (size_sem ..)).symm ▸ hs
  have hmt:2^34≤t.M.size:=(size_sem ..).symm ▸ hmv
  have hp:=pad I hv hmv (by unfold row rhsBase;exact Bounds.offset (by decide)) (by unfold row rhsBase;lia) hn hj'
  have hmiddle (i:Nat) (h4:i≠4) (hc:i≠202) (h1:i≠6321) (h6:i≠6326)
      (h7:i≠6327) (hd:i < row j+37∨row j+48≤ i):rd t.M i=rd s.M i:=by
    refine (hp.frame i ⟨h4,hc,h6,h1⟩ (by lia)).trans ?_
    rw [hvf i h4 h1 ⟨h6,h7⟩,ite_eq_right (by lia)]
  have hreg:Regs t.M j:=by
    constructor
    all_goals rw [hmiddle _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold row rhsBase;lia)]
    all_goals first | exact hr.cursor | exact hr.one | exact hr.zero | exact hr.offset | exact hr.stride | exact hr.mask
  obtain ⟨hu,hu',hf⟩:=tail I hp.inv hmt hreg
  rw [split]
  refine ⟨hu,hu',?_,?_⟩
  · intro i ho hd
    obtain ⟨h4,_,hc,h1,h6,h7,h8,h0⟩:=ho
    exact (hf i h8 h0).trans (hmiddle i h4 hc h1 h6 h7 (by lia))
  · intro i hk
    have hb:65536≤row j+i:=by unfold row rhsBase;exact Bounds.offset (by decide)
    refine (hf _ (Bounds.above hb) (Bounds.above hb)).trans ?_
    unfold update
    split
    · exact hmiddle _ (Bounds.above hb) (Bounds.above hb) (Bounds.above hb) (Bounds.above hb) (Bounds.above hb) (by lia)
    split
    · subst i
      refine (hp.frame _ (by unfold PadOK;lia) (.inl (Nat.lt_succ_self _))).trans ?_
      rw [hvf _ (Bounds.above hb) (Bounds.above hb) (by unfold spare;lia),ite_eq_left rfl]
    · rw [show row j+i=row j+37+1+(i-38) by lia]
      exact hp.data _ (by lia)
structure Padded (M N:Mem) (j:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  regs:Regs N j
  frame : ∀ i,Usable i→(i < rhsBase∨row j≤ i)→ rd N i=rd M i
  data : ∀ i,i < j → ∀ k,k < 48→ rd N (row i+k)=update (rd M (row i+k)) k
theorem propagate (h:Regs M j) (hf : ∀ i,i≠201→i≠4→ rd N i=rd M i) :
    Regs N j:=by
  constructor
  all_goals rw [hf _ (by decide) (by decide)]
  all_goals first | exact h.cursor | exact h.one | exact h.zero | exact h.offset | exact h.stride | exact h.mask
theorem all_pads (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hc:rd s.M 6330=toWord 84192) (hr:Regs s.M 0) :
    let u:=semXIR I (.loopK 201 6330 (toWord 84192) Solve.z2.ir) s
    Padded s.M u.M 84192:=by
  apply loopK_run I Solve.z2.ir (fun j u => Padded s.M u.M j) s hi (by decide) (by decide) (by decide) hc (by decide)
  · refine ⟨inv_entryK hi (by decide),size_entryK ..,propagate hr ?_,?_,by simp⟩
    · intro i hc h4;exact entryK_frame _ (Ne.symm hc) (Ne.symm h4)
    · intro i ho _;exact entryK_frame _ (Ne.symm ho.2.1) (Ne.symm ho.1)
  · intro j t hj h
    obtain ⟨hv,hr',hf,hd⟩:=pads I h.inv (h.size.symm ▸ hs) hj h.regs
    refine ⟨inv_decS hv (by decide),(size_decS ..).trans ((size_sem ..).trans h.size),
      propagate hr' (fun i hc _ => rd_decS (Ne.symm hc) _),?_,?_⟩
    · intro i ho h1
      rw [rd_decS (Ne.symm ho.2.1),hf i ho (by unfold row at *;lia)]
      exact h.frame i ho (by unfold row at *;lia)
    · intro i hi k hk
      have ho:Usable (row i+k):=by unfold Usable row rhsBase;lia
      rw [rd_decS (Ne.symm ho.2.1)]
      by_cases h1:i=j
      · subst i
        rw [hd k hk,h.frame _ ho (.inr (Nat.le_add_right _ _))]
      rw [hf _ ho (by unfold row;lia)]
      exact h.data i (by lia) k hk
end Lvm6.Hybrid.Decoder.Walk.Dense.Fills
end SourceHybridDecoderPadding
section SourceHybridDecoderStatic
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Static
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
variable {s t:St} {M N:Mem} {I:Array Word} {i j:Nat}
abbrev Sheet:=Nat→Option Word
def empty:Sheet:=fun _ => none
def evaluate (r:Sheet) (p:Prim):Option Word :=
  match p with
  | .const _ x => some x
  | .op o _ a b => do
    let x ← r a
    let y ← r b
    return o.eval x y
def assign (r:Sheet) (p:Prim):Sheet :=
  fun i => if i=p.dst then evaluate r p else r i
def known (M:Mem) (r:Sheet) := ∀ i v,r i=some v→ rd M i=v
def erase (r:Sheet) (F:Nat→Bool):Sheet :=
  fun i => if F i then none else r i
theorem empty_ok (M:Mem):known M empty:=by simp [known,empty]
theorem known.get {r:Sheet} {v:Word}
    (h:known M r) (q:r i=some v):rd M i=v:=h i v q
theorem known.erase {r:Sheet} {F:Nat→Bool}
    (h:known M r)
    (frame : ∀ i v,r i=some v→F i=false→ rd N i=rd M i):known N (erase r F):=by
  intro i v hv
  unfold Static.erase at hv
  split at hv
  · contradiction
  · exact (frame i v hv (Bool.eq_false_iff.mpr ‹_›)).trans (h i v hv)
theorem known.prim {r:Sheet} (p:Prim) (h:known M r) (hs:p.dst < M.size) :
    known (Prim.run M p) (assign r p):=by
  intro i v hv
  unfold assign at hv
  split at hv
  · next h1 =>
    subst i
    cases p with
    | const d x =>
      change some x=some v at hv
      simp only [Prim.dst] at hs ⊢
      rw [Prim.run,rd_set_self hs,Option.some.inj hv]
    | op o d a b =>
      unfold evaluate at hv
      cases ha:r a <;> cases hb:r b <;> simp [ha,hb] at hv
      simp only [Prim.dst] at hs ⊢
      rw [Prim.run,rd_set_self hs,h.get ha,h.get hb,hv]
  · next h1 =>
    have he:p.dst≠i:=Ne.symm h1
    cases p <;> exact (rd_set_ne he).trans (h i v hv)
theorem known.block {r:Sheet} (ps:List Prim) (h:known M r)
    (hs : ∀ p∈ps,p.dst < M.size):known (runPrims ps M) (ps.foldl assign r):=by
  induction ps generalizing M r with
  | nil => exact h
  | cons p ps ih =>
    rw [runPrims_cons,List.foldl_cons]
    apply ih (h.prim p (hs p List.mem_cons_self))
    intro x hx
    have hp:=hs x (List.mem_cons_of_mem _ hx)
    cases p <;> simp only [Prim.run,size_set] <;> exact hp
def Local (ps:List Prim):=ps.all fun p => decide (4 < p.dst∧p.dst < 65536)
def Small (r:Sheet) := ∀ i v,r i=some v→i < 65536
theorem small_empty:Small empty:=by simp [Small,empty]
theorem small_fold {ps:List Prim} {r:Sheet} (h:Small r) (hp:Local ps) :
    Small (ps.foldl assign r):=by
  unfold Local at hp
  induction ps generalizing r with
  | nil => exact h
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    apply ih _ hp.2
    intro i v hv
    unfold assign at hv
    split at hv
    · subst i; exact hp.1.2
    · exact h i v hv
theorem Small.erase {r:Sheet} {F:Nat→Bool} (h:Small r):Small (erase r F):=by
  intro i v hv
  unfold Static.erase at hv
  split at hv
  · contradiction
  · exact h i v hv
theorem local_step (I:Array Word) (ps:List Prim) (r:Sheet)
    (h:known s.M r) (hv:Inv s.M) (hs:2^34≤s.M.size) (hp:Local ps) :
    let u:=semXIR I (.blk ps) s
    known u.M (ps.foldl assign r)∧Inv u.M∧2^34≤u.M.size ∧
      ∀ i,65536≤ i→ rd u.M i=rd s.M i:=by
  simp only [Local,List.all_eq_true,decide_eq_true_eq] at hp
  refine ⟨?_,inv_sem I (show WF (.blk ps) from fun p h' => (hp p h').1.le) hv,(size_sem ..).symm ▸ hs,?_⟩
  · rw [semXIR]
    exact h.block _ (fun p hm => by have:=hp p hm;lia)
  · intro i hi
    rw [semXIR]
    exact rd_runPrims_of_not_writes (fun p h => by have:=hp p h;exact Nat.ne_of_lt (Nat.lt_of_lt_of_le this.2 hi)) _
end Lvm6.Hybrid.Decoder.Walk.Dense.Static
end SourceHybridDecoderStatic
section SourceHybridDecoderSwap
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Swap
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n:Nat}
def validPtr (i:Nat):=i≠4∧i≠6060∧i≠6061∧i < 65536
def lowSafe (i:Nat):=i≠4∧i≠6060∧i≠6061
def swapPair (p q:Nat):=Op.seq (.seq (.load 6060 p) (.load 6061 q))
    (.seq (.store p 6061) (.store q 6060))
def swapAt (M:Mem) (a b i:Nat) :=
  if i=b then rd M a else if i=a then rd M b else rd M i
theorem pair (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hp:validPtr p) (hq:validPtr q) (ha:65536≤a) (hb:65536≤b)
    (hma:a < 2^34) (hmb:b < 2^34)
    (h1:rd s.M p=toWord a) (h2:rd s.M q=toWord b) :
    let u:=semXIR I (swapPair p q).ir s
    Inv u.M∧2^34≤u.M.size ∧
      ∀ i,lowSafe i→ rd u.M i=swapAt s.M a b i:=by
  let x:=semXIR I (.load 6060 p) s
  let y:=semXIR I (.load 6061 q) x
  let z:=semXIR I (.store p 6061) y
  let v:=semXIR I (.store q 6060) z
  have hx:Inv x.M:=inv_sem I (by simp +decide [WF]) hi
  have hy:Inv y.M:=inv_sem I (by simp +decide [WF]) hx
  have hz:Inv z.M:=inv_sem I (show WF (.store p 6061) from hp.1) hy
  have hv:Inv v.M:=inv_sem I (show WF (.store q 6060) from hq.1) hz
  have hsx:2^34≤x.M.size:=(size_sem ..).symm ▸ hs
  have hsy:2^34≤y.M.size:=(size_sem ..).symm ▸ hsx
  have hsz:2^34≤z.M.size:=(size_sem ..).symm ▸ hsy
  have hsv:2^34≤v.M.size:=(size_sem ..).symm ▸ hsz
  have hfx {i:Nat} (he:i≠6060):rd x.M i=rd s.M i:=by
    unfold x;rw [semXIR];exact rd_set_ne (Ne.symm he)
  have hfy {i:Nat} (he:i≠6061):rd y.M i=rd x.M i:=by
    unfold y;rw [semXIR];exact rd_set_ne (Ne.symm he)
  have hf (i:Nat) (he:lowSafe i):rd y.M i=rd s.M i :=
    (hfy he.2.2).trans (hfx he.2.1)
  have hya:rd y.M 6060=rd s.M a:=by
    rw [hfy (by decide)]
    unfold x;rw [semXIR];dsimp only
    rw [rd_set_self (Bounds.below hs),h1,toNat_toWord (Nat.lt_trans hma (by decide))]
  have hyb:rd y.M 6061=rd s.M b:=by
    unfold y;rw [semXIR];dsimp only
    rw [rd_set_self (Bounds.below hsx),hfx hq.2.1,h2,toNat_toWord (Nat.lt_trans hmb (by decide)),hfx (Bounds.above hb)]
  have hyp:rd y.M p=toWord a:=(hf p ⟨hp.1,hp.2.1,hp.2.2.1⟩).trans h1
  have hfz {i:Nat} (he:i≠4):rd z.M i=if i=a then rd s.M b else rd y.M i:=by
    unfold z;rw [semXIR]
    exact (rd_storeM hy (v:=6061) hyp (by unfold regs;exact Nat.le_trans (by decide) ha) (Nat.lt_trans hma (by decide)) (Nat.lt_of_lt_of_le hma hsy)
      hp.1 (by decide) he).trans (congrArg (fun t => if i=a then t else rd y.M i) hyb)
  have hzq:rd z.M q=toWord b:=by
    rw [hfz hq.1,ite_eq_right (by have:=hq.2.2.2;exact Nat.ne_of_lt (Nat.lt_of_lt_of_le this ha)),hf q ⟨hq.1,hq.2.1,hq.2.2.1⟩,h2]
  have hza:rd z.M 6060=rd s.M a:=by rw [hfz (by decide),ite_eq_right (Bounds.apart ha),hya]
  simp only [swapPair,Op.ir,semXIR_seq]
  refine ⟨hv,hsv,?_⟩
  intro i he
  change rd v.M i=_
  unfold v;rw [semXIR];dsimp only
  rw [rd_storeM hz (v:=6060) hzq (by unfold regs;exact Nat.le_trans (by decide) hb) (Nat.lt_trans hmb (by decide)) (Nat.lt_of_lt_of_le hmb hsz)
    hq.1 (by decide) he.1,hza,hfz he.1,hf i he]
  rfl
def bump:=Op.block [.op .add 6034 6034 3006,.op .add 6035 6035 3006,.op .sub 6056 6056 3006]
def safe (i:Nat):=lowSafe i∧i≠6034∧i≠6035∧i≠6056
theorem swap_step (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (ha:65536≤a) (hb:65536≤b) (hma:a < 2^34) (hmb:b < 2^34)
    (hn:0 < n) (hmax:n < 2^64)
    (h1:rd s.M 6034=toWord a) (h2:rd s.M 6035=toWord b)
    (h3:rd s.M 6056=toWord n) (ho:rd s.M 3006=1) :
    let u:=semXIR I Solve.z94.ir s
    Inv u.M∧2^34≤u.M.size ∧
    rd u.M 6034=toWord (a+1)∧rd u.M 6035=toWord (b+1) ∧
    rd u.M 6056=toWord (n-1) ∧ ∀ i,safe i→ rd u.M i=swapAt s.M a b i:=by
  let x:=semXIR I (swapPair 6034 6035).ir s
  let u:=semXIR I bump.ir x
  have he:semXIR I Solve.z94.ir s=u:=by
    simp only [Solve.z94,u,x,bump,swapPair,Op.ir,semXIR_seq]
  obtain ⟨hx,hxs,hf⟩:=pair I hi hs (by unfold validPtr;decide) (by unfold validPtr;decide)
    ha hb hma hmb h1 h2
  change 2^34≤x.M.size at hxs
  have hg (i:Nat) (he:lowSafe i) (hu:i < 65536):rd x.M i=rd s.M i:=by
    refine (hf i he).trans ?_
    rw [swapAt,ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu hb)),ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu ha))]
  have ht:rd x.M 6034=toWord a:=(hg _ (by unfold lowSafe;decide) (by decide)).trans h1
  have hv:rd x.M 6035=toWord b:=(hg _ (by unfold lowSafe;decide) (by decide)).trans h2
  have hw:rd x.M 6056=toWord n:=(hg _ (by unfold lowSafe;decide) (by decide)).trans h3
  have hl:rd x.M 3006=toWord 1:=(hg _ (by unfold lowSafe;decide) (by decide)).trans ho
  rw [he]
  refine ⟨inv_sem I (by simp +decide [bump,Op.ir,WF]) hx,(size_sem ..).symm ▸ hxs,?_,?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hxs;decide))) only
      [u,bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,ht,hl]
    exact toWord_add _ _
  · simp (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hxs;decide))) only
      [u,bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hv,hl]
    exact toWord_add _ _
  · simp (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hxs;decide))) only
      [u,bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hw,hl]
    exact sub_toWord hmax hn
  · intro i h
    simp only [u,bump,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne (Ne.symm h.2.1),rd_set_ne (Ne.symm h.2.2.1),rd_set_ne (Ne.symm h.2.2.2)]
    exact hf i h.1
end Lvm6.Hybrid.Decoder.Walk.Dense.Swap
end SourceHybridDecoderSwap
section SourceHybridDecoderExchange
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Swap
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n k:Nat}
def untouched (c i:Nat):=safe i∧i≠c
structure Valid (a b n:Nat):Prop where
  left:65536≤a
  right:65536≤b
  lend:a+n≤2^34
  rend:b+n≤2^34
  disjoint:a=b∨a+n≤b∨b+n≤a
structure Exchanged (M N:Mem) (a b n c j:Nat):Prop where
  inv:Inv N
  room:2^34≤N.size
  left:rd N 6034=toWord (a+j)
  right:rd N 6035=toWord (b+j)
  remain:rd N 6056=toWord (n-j)
  one:rd N 3006=1
  frame : ∀ i,untouched c i→(i < a∨a+j≤ i)→(i < b∨b+j≤ i)→ rd N i=rd M i
  forward : ∀ i,i < j→ rd N (a+i)=rd M (b+i)
  reverse : ∀ i,i < j→ rd N (b+i)=rd M (a+i)
theorem Exchanged.copy (h:Exchanged M s.M a b n c j)
    (hc:c < regs) (hd:Valid a b n)
    (hi:Inv t.M) (hs:t.M.size=s.M.size)
    (hf : ∀ i,i≠c→i≠4→ rd t.M i=rd s.M i) :
    Exchanged M t.M a b n c j:=by
  unfold regs at hc
  have ha:=hd.left
  have hb:=hd.right
  refine ⟨hi,hs.symm ▸ h.room,(hf _ (Nat.ne_of_gt (Nat.lt_trans hc (by decide))) (by decide)).trans h.left,
    (hf _ (Nat.ne_of_gt (Nat.lt_trans hc (by decide))) (by decide)).trans h.right,(hf _ (Nat.ne_of_gt (Nat.lt_trans hc (by decide))) (by decide)).trans h.remain,
    (hf _ (Nat.ne_of_gt (Nat.lt_trans hc (by decide))) (by decide)).trans h.one,?_,?_,?_⟩
  · intro i h' h1 h2
    exact (hf i h'.2 h'.1.1.1).trans (h.frame i h' h1 h2)
  · intro i hi
    exact (hf _ (by lia) (Bounds.above (Bounds.step ha))).trans (h.forward i hi)
  · intro i hi
    exact (hf _ (by lia) (Bounds.above (Bounds.step hb))).trans (h.reverse i hi)
theorem Exchanged.advance (I:Array Word) (h:Exchanged M s.M a b n c j)
    (hc:c < regs) (hd:Valid a b n) (hj:j < n) :
    Exchanged M (semXIR I Solve.z94.ir s).M a b n c (j+1):=by
  unfold regs at hc
  obtain ⟨hl,hr,hle,hre,he⟩:=hd
  obtain ⟨hi,hs,h1,h2,h3,hf⟩:=swap_step I h.inv h.room (Bounds.step hl) (Bounds.step hr)
    (by lia) (by lia) (by lia) (by lia) h.left h.right h.remain h.one
  have hl' (i:Nat) (hg:65536≤ i):untouched c i:=by unfold untouched safe lowSafe;lia
  have ha:=h.frame (a+j) (hl' _ (Bounds.step hl)) (.inr (Nat.le_refl _)) (by lia)
  have hb:=h.frame (b+j) (hl' _ (Bounds.step hr)) (by lia) (.inr (Nat.le_refl _))
  refine ⟨hi,hs,h1,h2,?_,?_,?_,?_,?_⟩
  · rw [h3,Nat.sub_sub]
  · rw [hf _ (by unfold safe lowSafe;decide),swapAt,ite_eq_right (Bounds.apart (Bounds.step hr)),ite_eq_right (Bounds.apart (Bounds.step hl)),h.one]
  · intro i hp ha hb
    rw [hf i hp.1,swapAt,ite_eq_right (by lia),ite_eq_right (by lia)]
    exact h.frame i hp (by lia) (by lia)
  · intro i hi
    rw [hf _ (hl' _ (Bounds.step hl)).1,swapAt]
    by_cases ht:i=j
    · subst i
      by_cases heq:a=b
      · subst a;rw [ite_eq_left rfl,ha]
      rw [ite_eq_right (by lia),ite_eq_left rfl,hb]
    rw [ite_eq_right (by lia),ite_eq_right (by lia)]
    exact h.forward i (by lia)
  · intro i hi
    rw [hf _ (hl' _ (Bounds.step hr)).1,swapAt]
    by_cases ht:i=j
    · subst i;rw [ite_eq_left rfl,ha]
    rw [ite_eq_right (by lia),ite_eq_right (by lia)]
    exact h.reverse i (by lia)
theorem chunk (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hc:4 < c) (hr:c < regs) (hd:Valid a b n) (hk:k < 2^64)
    (h1:rd s.M 6034=toWord a) (h2:rd s.M 6035=toWord b)
    (h3:rd s.M 6056=toWord n) (ho:rd s.M 3006=1) :
    let u:=semXIR I (.loopK c 6056 (toWord k) Solve.z94.ir) s
    Exchanged s.M u.M a b n c (min n k):=by
  have h0:Exchanged s.M s.M a b n c 0 :=
    ⟨hi,hs,h1,h2,h3,ho,fun _ _ _ _ => rfl,by simp,by simp⟩
  apply count_limit I Solve.z94.ir (fun j t => Exchanged s.M t.M a b n c j)
    s hi hc hr (by unfold regs at hr;exact Nat.ne_of_gt (Nat.lt_trans hr (by decide))) (by decide) h3 (by have:=hd.lend;lia) hk
  · exact h0.copy hr hd (inv_entryK hi hc) (size_entryK ..)
      (fun i he h4 => entryK_frame _ (Ne.symm he) (Ne.symm h4))
  · intro j t hj h
    have hx:=h.advance I hr hd (by lia)
    exact hx.copy hr hd (inv_decS hx.inv hc.le) (size_decS ..) (fun i he _ => rd_decS (Ne.symm he) _)
end Lvm6.Hybrid.Decoder.Walk.Dense.Swap
end SourceHybridDecoderExchange
section SourceHybridDecoderIntervals
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Swap
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 1700000
set_option maxRecDepth 6400
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n k:Nat}
def Safe (i:Nat):=untouched 201 i∧i≠200∧i≠5003
theorem high (hi:65536≤ i):Safe i:=by unfold Safe untouched safe lowSafe;omega
structure Intervals (M N:Mem) (a b n j:Nat):Prop where
  inv:Inv N
  room:2^34≤N.size
  left:rd N 6034=toWord (a+j)
  right:rd N 6035=toWord (b+j)
  remain:rd N 6056=toWord (n-j)
  one:rd N 3006=1
  frame : ∀ i,Safe i→(i < a∨a+j≤ i)→(i < b∨b+j≤ i)→ rd N i=rd M i
  forward : ∀ i,i < j→ rd N (a+i)=rd M (b+i)
  reverse : ∀ i,i < j→ rd N (b+i)=rd M (a+i)
theorem Intervals.pass (h:Intervals M s.M a b n j) (hd:Valid a b n)
    (hv:Inv t.M) (hs:2^34≤t.M.size)
    (hf : ∀ i,i≠200→i≠5003→ rd t.M i=rd s.M i) :
    Intervals M t.M a b n j:=by
  have ha:=hd.left
  have hb:=hd.right
  refine ⟨hv,hs,(hf _ (by decide) (by decide)).trans h.left,
    (hf _ (by decide) (by decide)).trans h.right,(hf _ (by decide) (by decide)).trans h.remain,
    (hf _ (by decide) (by decide)).trans h.one,?_,?_,?_⟩
  · intro i hi h1 h2
    exact (hf _ hi.2.1 hi.2.2).trans (h.frame i hi h1 h2)
  · intro i hi
    exact (hf _ (Bounds.above (Bounds.step ha)) (Bounds.above (Bounds.step ha))).trans (h.forward i hi)
  · intro i hi
    exact (hf _ (Bounds.above (Bounds.step hb)) (Bounds.above (Bounds.step hb))).trans (h.reverse i hi)
theorem Valid.offset (h:Valid a b n) (hj:j≤n) :
    Valid (a+j) (b+j) (n-j):=by
  obtain ⟨_,_,_,_,_⟩:=h
  constructor <;> lia
theorem Intervals.extend (h:Intervals M s.M a b n j) (hd:Valid a b n)
    (hk:j+k≤n) (ht:Exchanged s.M t.M (a+j) (b+j) (n-j) 201 k) :
    Intervals M t.M a b n (j+k):=by
  obtain ⟨ha,hb,hc,he,hh⟩:=hd
  refine ⟨ht.inv,ht.room,?_,?_,?_,ht.one,?_,?_,?_⟩
  · rw [ht.left,Nat.add_assoc]
  · rw [ht.right,Nat.add_assoc]
  · rw [ht.remain,Nat.sub_sub]
  · intro i hi h1 h2
    refine (ht.frame i hi.1 (by lia) (by lia)).trans ?_
    exact h.frame i hi (by lia) (by lia)
  · intro i hi
    by_cases hj:i < j
    · exact (ht.frame _ (high (Bounds.step ha)).1 (by lia) (by lia)).trans (h.forward i hj)
    have hx:=ht.forward (i-j) (by lia)
    rw [show a+j+(i-j)=a+i by lia,show b+j+(i-j)=b+i by lia] at hx
    exact hx.trans (h.frame _ (high (Bounds.step hb)) (by lia) (by lia))
  · intro i hi
    by_cases hj:i < j
    · exact (ht.frame _ (high (Bounds.step hb)).1 (by lia) (by lia)).trans (h.reverse i hj)
    have hx:=ht.reverse (i-j) (by lia)
    rw [show a+j+(i-j)=a+i by lia,show b+j+(i-j)=b+i by lia] at hx
    exact hx.trans (h.frame _ (high (Bounds.step ha)) (by lia) (by lia))
def batch:=Op.repeatK 201 6056 4096 Solve.z94
theorem Intervals.grow (I:Array Word) (h:Intervals M s.M a b n j) (hd:Valid a b n)
    (hj:j+4096≤n) :
    Intervals M (semXIR I batch.ir s).M a b n (j+4096):=by
  have hx:=chunk I h.inv h.room (by decide:4 < 201) (by decide) (hd.offset (by lia:j≤n))
    (by decide:4096 < 2^64) h.left h.right h.remain h.one
  rw [min_eq_right (by lia)] at hx
  exact h.extend hd hj hx
end Lvm6.Hybrid.Decoder.Walk.Dense.Swap
end SourceHybridDecoderIntervals
section SourceHybridDecoderSwapRun
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Swap
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b n k:Nat}
theorem Intervals.small (h:Intervals M N a b n j)
    (hd:Valid a b n) {i:Nat} (hi:256≤ i) (hu:i < 6000) (h3:i≠5003):rd N i=rd M i:=by
  have hl:=hd.left
  have hr:=hd.right
  exact h.frame _ (by unfold Safe untouched safe lowSafe;lia) (by lia) (by lia)
theorem Intervals.ready (h:Intervals M N a b n j) (hd:Valid a b n) (hr:Ready M) :
    Ready N:=by
  have hf (i:Nat) (hi:Tiny.frozen i):rd N i=rd M i :=
    h.small hd (by unfold Tiny.frozen at hi;lia) (by unfold Tiny.frozen at hi;lia)
      (by unfold Tiny.frozen at hi;lia)
  exact ⟨h.inv,h.room,h.one,(hf _ (by unfold Tiny.frozen;decide)).trans hr.r31,
    (hf _ (by unfold Tiny.frozen;decide)).trans hr.r33,(hf _ (by unfold Tiny.frozen;decide)).trans hr.m1,
    (hf _ (by unfold Tiny.frozen;decide)).trans hr.m2,(hf _ (by unfold Tiny.frozen;decide)).trans hr.zero,
    (hf _ (by unfold Tiny.frozen;decide)).trans hr.rot,(hf _ (by unfold Tiny.frozen;decide)).trans hr.mask,
    (hf _ (by unfold Tiny.frozen;decide)).trans hr.five⟩
theorem Intervals.mode (h:Intervals M N a b n j) (hd:Valid a b n) (hm:State M 3) :
    State N 3:=by
  have hl:=hd.left
  have hr:=hd.right
  refine ⟨h.ready hd hm.ready,?_,?_,?_,?_⟩
  · exact (h.frame _ (by unfold Safe untouched safe lowSafe;decide) (.inl (Nat.lt_of_lt_of_le (by decide) hl)) (.inl (Nat.lt_of_lt_of_le (by decide) hr))).trans hm.on
  · exact (h.frame _ (by unfold Safe untouched safe lowSafe;decide) (.inl (Nat.lt_of_lt_of_le (by decide) hl)) (.inl (Nat.lt_of_lt_of_le (by decide) hr))).trans hm.off
  · exact (h.small hd (by decide) (by decide) (by decide)).trans hm.phase
  · intro i hi
    exact (h.small hd (Bounds.step (by decide)) (by omega) (Bounds.after (by decide))).trans (hm.constants i hi)
theorem route (I:Array Word) (h:Intervals M s.M a b 32768 j)
    (hd:Valid a b 32768) (hm:State M 3) (hj:j+4096≤32768) :
    ∃ t:St,Intervals M t.M a b 32768 (j+4096) ∧
      (if j+4096=32768 then semXIR I Solve.z116.ir s=semXIR I Solve.z96.ir t
       else semXIR I Solve.z116.ir s=t):=by
  obtain ⟨x,hx,hf,he⟩:=phase3 I s (h.mode hd hm)
  have h':=h.pass hd hx.ready.inv hx.ready.size (fun i _ he => hf i he)
  have hg:=h'.grow I hd hj
  let t:=semXIR I batch.ir x
  have hr:semXIR I Solve.z116.ir s =
      if rd t.M 6056=0 then semXIR I Solve.z96.ir t else t:=by
    rw [he,Solve.z97,Op.ir,semXIR_seq]
    change semXIR I (.ite 6056 Solve.z5.ir Solve.z96.ir) t=_
    rw [semXIR,Scan.ok I t (hg.ready hd hm.ready).zero]
  refine ⟨t,hg,?_⟩
  rw [hr]
  split
  · next heq =>
    have hs:rd t.M 6056=0:=hg.remain.trans (by rw [heq];rfl)
    exact ite_eq_left hs
  · next heq =>
    have hs:rd t.M 6056≠0:=by
      intro hx
      have hz:=congrArg BitVec.toNat (hg.remain.symm.trans hx)
      rw [toNat_toWord (Bounds.diff (by decide))] at hz
      change 32768 - (j+4096)=0 at hz
      lia
    exact ite_eq_right hs
theorem run_intervals (I:Array Word) (h:Intervals M s.M a b 32768 j)
    (hd:Valid a b 32768) (hm:State M 3) (hj:j+4096*(k+1)=32768) :
    ∃ t:St,Intervals M t.M a b 32768 32768 ∧
      Scan.turns I (k+1) s=decS 200 (semXIR I Solve.z96.ir t):=by
  induction k generalizing j s with
  | zero =>
    obtain ⟨t,ht,he⟩:=route I h hd hm (by lia)
    have hn:j+4096=32768:=by lia
    rw [ite_eq_left hn] at he
    rw [hn] at ht
    exact ⟨t,ht,congrArg (decS 200) he⟩
  | succ k ih =>
    obtain ⟨t,ht,he⟩:=route I h hd hm (by lia)
    rw [ite_eq_right (by lia)] at he
    have hx:Intervals M (decS 200 t).M a b 32768 (j+4096) :=
      ht.pass hd (inv_decS ht.inv (by decide)) ((size_decS ..).symm ▸ ht.room)
        (fun i hi _ => rd_decS (Ne.symm hi) _)
    rw [Scan.turns,iterL,he]
    have hnext:j+4096+4096*(k+1)=32768:=by
      rw [Nat.add_assoc,Nat.add_comm 4096,← Nat.mul_succ];exact hj
    exact ih hx hnext
theorem full_rows (I:Array Word) (hd:Valid a b 32768) (hm:State s.M 3)
    (h1:rd s.M 6034=toWord a) (h2:rd s.M 6035=toWord b)
    (h3:rd s.M 6056=toWord 32768) :
    ∃ t:St,Intervals s.M t.M a b 32768 32768 ∧
      Scan.turns I 8 s=decS 200 (semXIR I Solve.z96.ir t) :=
  run_intervals I (j:=0) (k:=7)
    ⟨hm.ready.inv,hm.ready.size,h1,h2,h3,hm.ready.one,fun _ _ _ _ => rfl,by simp,by simp⟩ hd hm (by decide)
end Lvm6.Hybrid.Decoder.Walk.Dense.Swap
end SourceHybridDecoderSwapRun
section SourceHybridDecoderPivotPower
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n:Nat}
def fetch:=Op.seq (.load 6050 6046)
  (.block [.op .shr 6050 6050 6043,.op .and 6050 6050 3017,.op .xor 6072 6050 3015,.const 6056 30])
def args:List Prim:=[.op .sub 6081 5263 6080,.op .sub 6048 6033 3006,.op .add 6057 6046 6040,.const 5150 4]
theorem start_eq (I:Array Word) (s:St) :
    (semXIR I Solve.z96.ir s).M =
    runPrims args (runPrims (Power.mul 6072)
      (semXIR I (Power.loop 6050 201).ir (semXIR I fetch.ir s)).M):=by
  have hz:Solve.z96 = .seq fetch (.seq (Power.loop 6050 201) (.block (Power.mul 6072 ++ args))):=rfl
  rw [hz,←runPrims_append]
  simp only [Op.ir,semXIR_seq]
  rw [semXIR]
structure Diag (M:Mem) (c:Nat):Prop where
  diag:rd M 6046=toWord (Scan.cell c c)
  sh:rd M 6043=toWord (Scan.shift c)
  short:rd M 5263=toWord 63
  column:rd M 6080=toWord (c%64)
  height:rd M 6033=toWord (68096-c)
  stride:rd M 6040=toWord 32768
def openCell (i:Nat):=i≠6050∧i≠6056∧i≠6072
theorem fetch_ok (I:Array Word) (h:Ready s.M) (hp:Diag s.M c) (hc:c < 65536) :
    let t:=semXIR I fetch.ir s
    Ready t.M∧rd t.M 6056=toWord 30∧rd t.M 6050=Scan.scalar s.M c c ∧
      rd t.M 6072=rd t.M 6050 ∧ ∀ i,openCell i→ rd t.M i=rd s.M i:=by
  have hs:=h.size
  have ha:(rd s.M 6046).toNat=Scan.cell c c :=
    hp.diag ▸ toNat_toWord (by unfold Scan.cell matrixBase;lia)
  have hb:(rd s.M 6043).toNat=Scan.shift c :=
    hp.sh ▸ toNat_toWord (by unfold Scan.shift;lia)
  have hh:XOp.shr.eval (rd s.M (Scan.cell c c)) (rd s.M 6043) =
      rd s.M (Scan.cell c c) >>> Scan.shift c:=by
    simp [XOp.eval,hb,Nat.mod_eq_of_lt (show Scan.shift c < 64 by unfold Scan.shift;lia)]
  simp only [fetch,Op.ir,semXIR]
  refine ⟨(h.set (by decide) (by unfold Tiny.frozen;decide)).block (by simp +decide [Tiny.frozen,Prim.dst]),?_,?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self];rfl
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,ha,hh,h.mask];rfl
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.zero,XOp.eval,Scan.word_xor]
  · intro i hi
    simp only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm hi.1),rd_set_ne (Ne.symm hi.2.1),
      rd_set_ne (Ne.symm hi.2.2)]
def openAfter (i:Nat):=256≤ i∧openCell i∧Power.safe i
def enter (I:Array Word) (s:St) :=
  runPrims (Power.mul 6072) (semXIR I (Power.loop 6050 201).ir (semXIR I fetch.ir s)).M
theorem enter_ok (I:Array Word) (h:Ready s.M) (hp:Diag s.M c) (hc:c < 65536) :
    let m:=enter I s
    Ready m∧rd m 6072=inv32 (Scan.scalar s.M c c) ∧
      ∀ i,openAfter i→ rd m i=rd s.M i:=by
  obtain ⟨ht,hn,he,hh,hf⟩:=fetch_ok I h hp hc
  obtain ⟨hu,hv,hg⟩:=Power.inverse I 6050 ht (by unfold Power.safe;decide) (by decide) (c:=201)
    (by decide) (by decide) hh hn
  refine ⟨hu,hv.trans (congrArg inv32 he),?_⟩
  intro i hi
  exact (hg i hi.1 hi.2.2).trans (hf i hi.2.1)
def clean (i:Nat):=openAfter i∧i≠6081∧i≠6048∧i≠6057∧i≠5150
private theorem after_args {m:Mem} (hp:Diag s.M c) (hc:c < 65536)
    (hv:Ready m) (he:rd m 6072=inv32 (Scan.scalar s.M c c))
    (hf:∀ i,openAfter i→ rd m i=rd s.M i) :
    let m:=runPrims args m
    Ready m∧rd m 6072=inv32 (Scan.scalar s.M c c) ∧
      rd m 6081=toWord (63-c%64)∧rd m 6048=toWord (68095-c) ∧
      rd m 6057=toWord (Scan.cell (c+1) c)∧rd m 5150=4 ∧
      ∀ i,clean i→ rd m i=rd s.M i:=by
  have hs:2^34≤m.size:=hv.size
  have hg {i:Nat} (hi:openAfter i):rd m i=rd s.M i:=hf i hi
  have hh:rd m 3006=toWord 1:=hv.one
  refine ⟨hv.block (by simp +decide [args,Tiny.frozen,Prim.dst]),?_,?_,?_,?_,?_,?_⟩
  · simp (disch:=decide) only [args,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]; exact he
  · simp (disch:=first | decide | ((try simp only [size_set]);apply lt_of_lt_of_le _ hs;decide)) only
      [args,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
    rw [hg (by unfold openAfter openCell Power.safe;decide),hg (by unfold openAfter openCell Power.safe;decide),
      hp.short,hp.column,sub_toWord (by decide) (by lia)]
  · simp (disch:=first | decide | ((try simp only [size_set]);apply lt_of_lt_of_le _ hs;decide)) only
      [args,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
    rw [hh,hg (by unfold openAfter openCell Power.safe;decide),hp.height,sub_toWord (Bounds.diff (by decide)) (by lia),
      show 68096-c-1=68095-c by lia]
  · simp (disch:=first | decide | ((try simp only [size_set]);apply lt_of_lt_of_le _ hs;decide)) only
      [args,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
    rw [hg (by unfold openAfter openCell Power.safe;decide),hg (by unfold openAfter openCell Power.safe;decide),
      hp.diag,hp.stride,show Scan.cell (c+1) c=Scan.cell c c + 32768 by unfold Scan.cell;lia]
    exact toWord_add _ _
  · simp (disch:=first | decide | ((try simp only [size_set]);apply lt_of_lt_of_le _ hs;decide)) only
      [args,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
  · intro i hi
    change rd (runPrims args m) i=_
    simp only [args,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm hi.2.1),
      rd_set_ne (Ne.symm hi.2.2.1),rd_set_ne (Ne.symm hi.2.2.2.1),rd_set_ne (Ne.symm hi.2.2.2.2)]
    exact hf _ hi.1
theorem begin_update (I:Array Word) (h:Ready s.M) (hp:Diag s.M c) (hc:c < 65536) :
    let m:=(semXIR I Solve.z96.ir s).M
    Ready m∧rd m 6072=inv32 (Scan.scalar s.M c c) ∧
      rd m 6081=toWord (63-c%64)∧rd m 6048=toWord (68095-c) ∧
      rd m 6057=toWord (Scan.cell (c+1) c)∧rd m 5150=4 ∧
      ∀ i,clean i→ rd m i=rd s.M i:=by
  have ht:=enter_ok I h hp hc
  rw [start_eq]
  exact after_args (s:=s) (m:=enter I s) hp hc ht.1 ht.2.1 ht.2.2
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderPivotPower
section SourceHybridDecoderRowSwap
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n:Nat}
def row (i:Nat):=matrixBase+32768*i
theorem shape (hc:c < 68096) (hj:j < 68096):Swap.Valid (row c) (row j) 32768:=by
  constructor <;> unfold row matrixBase <;> lia
theorem at_row (h:Swap.Intervals M N (row c) (row j) 32768 32768)
    (i k:Nat) (hk:k < 32768) :
    rd N (row i+k)=rd M (row (if i=c then j else if i=j then c else i)+k):=by
  split
  · subst i; exact h.forward k hk
  split
  · subst i; exact h.reverse k hk
  exact h.frame _ (Swap.high (by unfold row matrixBase;exact Bounds.offset (by decide))) (by unfold row;lia) (by unfold row;lia)
theorem exchanged (h:Swap.Intervals M N (row c) (row j) 32768 32768)
    (i k:Nat) (hk:k < 65536) :
    Scan.scalar N i k=Scan.scalar M (if i=c then j else if i=j then c else i) k:=by
  unfold Scan.scalar lane
  erw [at_row h i (k/2) (by lia)];rfl
theorem unchanged (h:Swap.Intervals M N (row c) (row j) 32768 32768)
    (hc:c < 68096) (hj:j < 68096)
    (hi:Swap.Safe i) (hb:i < matrixBase∨matrixBase+32768*68096≤ i) :
    rd N i=rd M i:=h.frame _ hi (by unfold row;lia) (by unfold row;lia)
theorem Diag.frame (h:Diag M c) (hf : ∀ i,6040≤ i→i≤6080→i≠6056→i≠6060→i≠6061→ rd N i=rd M i)
    (hu:rd N 5263=rd M 5263) (hv:rd N 6033=rd M 6033) :
    Diag N c :=
  ⟨(hf _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.diag,
   (hf _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sh,
   hu.trans h.short,(hf _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.column,
   hv.trans h.height,(hf _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.stride⟩
def Keep (i:Nat):=Swap.Safe i∧clean i
structure Running (M N:Mem) (c j:Nat):Prop where
  ready:Ready N
  inverse:rd N 6072=inv32 (Scan.scalar M j c)
  len:rd N 6081=toWord (63-c%64)
  count:rd N 6048=toWord (68095-c)
  next:rd N 6057=toWord (Scan.cell (c+1) c)
  phase:rd N 5150=4
  same : ∀ i,Keep i→(i < matrixBase∨matrixBase+32768*68096≤ i)→ rd N i=rd M i
  rows : ∀ i k,k < 65536 →
    Scan.scalar N i k=Scan.scalar M (if i=c then j else if i=j then c else i) k
theorem start (I:Array Word) (hc:c < 65536) (hj:j < 68096) (hm:State s.M 3)
    (h1:rd s.M 6034=toWord (row c)) (h2:rd s.M 6035=toWord (row j))
    (h3:rd s.M 6056=toWord 32768) (hd:Diag s.M c) :
    Running s.M (Scan.turns I 8 s).M c j:=by
  obtain ⟨t,ht,he⟩:=Swap.full_rows I (shape (Nat.lt_trans hc (by decide)) hj) hm h1 h2 h3
  have hr:=ht.ready (shape (Nat.lt_trans hc (by decide)) hj) hm.ready
  have hf (i:Nat) (hi:Swap.Safe i) (hb:i < matrixBase):rd t.M i=rd s.M i :=
    unchanged ht (Nat.lt_trans hc (by decide)) hj hi (.inl hb)
  have hx:Diag t.M c:=hd.frame
    (fun i h0 h1 h2 h3 h4 => hf i (by unfold Swap.Safe Swap.untouched Swap.safe Swap.lowSafe;lia)
      (by unfold matrixBase;exact Nat.lt_of_le_of_lt h1 (by decide)))
    (hf _ (by unfold Swap.Safe Swap.untouched Swap.safe Swap.lowSafe;decide) (by decide))
    (hf _ (by unfold Swap.Safe Swap.untouched Swap.safe Swap.lowSafe;decide) (by decide))
  obtain ⟨hv,hv',hl,hc',hn,hp,hf'⟩:=begin_update I hr hx hc
  rw [he]
  refine ⟨hv.move (inv_decS hv.inv (by decide)) (size_decS ..)
      (fun i hi => rd_decS (by unfold Tiny.frozen at hi;lia) _),?_,
      (rd_decS (by decide) _).trans hl,(rd_decS (by decide) _).trans hc',
      (rd_decS (by decide) _).trans hn,(rd_decS (by decide) _).trans hp,?_,?_⟩
  · rw [rd_decS (by decide),hv',exchanged ht _ _ hc,ite_eq_left rfl]
  · intro i hi hb
    exact (rd_decS (Ne.symm hi.1.2.1) _).trans ((hf' i hi.2).trans (unchanged ht (Nat.lt_trans hc (by decide)) hj hi.1 hb))
  · intro i k hk
    refine Eq.trans ?_ (exchanged ht i k hk)
    unfold Scan.scalar lane
    rw [rd_decS (by unfold matrixBase;lia),hf' _ (by unfold clean openAfter openCell Power.safe matrixBase;lia)]
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderRowSwap
section SourceHybridDecoderLabels
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 470000
set_option maxRecDepth 3000
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n:Nat}
def labelSetup:List Prim:=[.op .add 6034 6004 6041,.op .add 6035 6004 6049]
def rowSetup:List Prim:=[.op .mul 6034 6041 6040,.op .add 6034 6034 6000,
  .op .mul 6035 6049 6040,.op .add 6035 6035 6000,.op .xor 6056 6040 3015,.const 5150 3]
theorem layout (I:Array Word) (s:St) :
    semXIR I Solve.z83.ir s=semXIR I (.blk rowSetup)
      (semXIR I (Swap.swapPair 6034 6035).ir (semXIR I (.blk labelSetup) s)):=by
  simp only [Solve.z83,labelSetup,rowSetup,Swap.swapPair,Op.ir,semXIR_seq]
structure Call (M:Mem) (c j:Nat):Prop where
  ready:Ready M
  on:rd M 6011=1
  off:rd M 6012=0
  constants : ∀ i,i < 5→ rd M (5200+i)=toWord i
  col:rd M 6041=toWord c
  arg:rd M 6049=toWord j
  base:rd M 6000=toWord matrixBase
  ids:rd M 6004=toWord 9672065024
  diag:Diag M c
def before (I:Array Word) (s:St) :=
  semXIR I (Swap.swapPair 6034 6035).ir (semXIR I (.blk labelSetup) s)
theorem labels (I:Array Word) (h:Call s.M c j) (hc:c < 65536) (hj:j < 68096) :
    let x:=before I s
    Inv x.M∧2^34≤x.M.size ∧
    ∀ i,Swap.lowSafe i→i≠6034→i≠6035 →
      rd x.M i=Swap.swapAt s.M (Scan.idAddr c) (Scan.idAddr j) i:=by
  let y:=semXIR I (.blk labelSetup) s
  have hs:=h.ready.size
  have hy:Inv y.M:=inv_sem I (by simp +decide [labelSetup,WF]) h.ready.inv
  have h1:rd y.M 6034=toWord (Scan.idAddr c):=by
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [y,labelSetup,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.ids,h.col]
    exact toWord_add _ _
  have h2:rd y.M 6035=toWord (Scan.idAddr j):=by
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [y,labelSetup,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.ids,h.arg]
    exact toWord_add _ _
  have hf (i:Nat) (h1:i≠6034) (h2:i≠6035):rd y.M i=rd s.M i:=by
    simp only [y,labelSetup,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h1),rd_set_ne (Ne.symm h2)]
  obtain ⟨hv,ht,hg⟩:=Swap.pair I hy ((size_sem ..).symm ▸ hs) (by unfold Swap.validPtr;decide)
    (by unfold Swap.validPtr;decide) (by unfold Scan.idAddr;exact Bounds.step (by decide)) (by unfold Scan.idAddr;exact Bounds.step (by decide))
    (by unfold Scan.idAddr;omega) (by unfold Scan.idAddr;omega) h1 h2
  refine ⟨hv,ht,?_⟩
  intro i hi h1 h2
  refine (hg _ hi).trans ?_
  rw [Swap.swapAt,Swap.swapAt,hf _ (by unfold Scan.idAddr;exact Bounds.after (by decide)) (by unfold Scan.idAddr;exact Bounds.after (by decide)),
    hf (Scan.idAddr j) (by unfold Scan.idAddr;exact Bounds.after (by decide)) (by unfold Scan.idAddr;exact Bounds.after (by decide)),hf i h1 h2]
def untouched (i:Nat):=Swap.safe i∧i≠5150
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderLabels
section SourceHybridDecoderPointers
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 470000
set_option maxRecDepth 3000
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n:Nat}
theorem row_pointer (j:Nat) :
    XOp.add.eval (XOp.mul.eval (toWord j) (toWord 32768)) (toWord matrixBase)=toWord (row j):=by
  have he:j*32768+matrixBase=row j:=by unfold row;lia
  exact Eq.trans (congrArg (· + toWord matrixBase) (toWord_mul' j 32768))
    ((toWord_add _ _).trans (congrArg toWord he))
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderPointers
section SourceHybridDecoderPanelPointers
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 470000
set_option maxRecDepth 3000
attribute [local irreducible] semXIR entryK
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n:Nat}
theorem row_raw (M:Mem) (hs:2^34≤M.size) :
    let m:=runPrims rowSetup M
    rd m 5150=toWord 3 ∧
      rd m 6034=XOp.add.eval (XOp.mul.eval (rd M 6041) (rd M 6040)) (rd M 6000) ∧
      rd m 6035=XOp.add.eval (XOp.mul.eval (rd M 6049) (rd M 6040)) (rd M 6000) ∧
      rd m 6056=XOp.xor.eval (rd M 6040) (rd M 3015):=by
  have h:Static.known M (fun i => some (rd M i)):=fun i _ he => Option.some.inj he
  have h1:=h.block rowSetup (by
    intro p hp
    have hle:p.dst < 65536 :=
      (show ∀ p∈rowSetup,p.dst < 65536 by decide +kernel) p hp
    lia)
  exact ⟨h1.get rfl,h1.get rfl,h1.get rfl,h1.get rfl⟩
theorem setup_ok (x:St) (hr:Ready x.M)
    (hb:rd x.M 6000=toWord matrixBase)
    (h1:rd x.M 6041=toWord c) (h2:rd x.M 6049=toWord j)
    (h3:rd x.M 6040=toWord 32768) :
    let m:=runPrims rowSetup x.M
    rd m 5150=toWord 3∧rd m 6034=toWord (row c) ∧
      rd m 6035=toWord (row j)∧rd m 6056=toWord 32768:=by
  obtain ⟨h,h4,h5,h6⟩:=row_raw x.M hr.size
  rw [hb,h1,h3,row_pointer] at h4
  rw [hb,h2,h3,row_pointer] at h5
  rw [h3,hr.zero,XOp.eval,Scan.word_xor] at h6
  exact ⟨h,h4,h5,h6⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Pivot
end SourceHybridDecoderPanelPointers
section SourceHybridDecoderControl
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch
set_option maxHeartbeats 650000
set_option maxRecDepth 5100
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z:Nat}
structure Const (M:Mem):Prop where
  ready:Ready M
  idx : ∀ i,i≤64→ rd M (5200+i)=toWord i
  base:rd M 6000=toWord matrixBase
  rows:rd M 6001=toWord 68096
  cols:rd M 6002=toWord 65536
  actual:rd M 6003=toWord 68090
  ids:rd M 6004=toWord 9672065024
  spare:rd M 6005=toWord 9672196096
  work:rd M 6008=toWord 9680453632
  grid:rd M 5001=toWord 6400
  floor:rd M 6024=toWord 7000
  stride:rd M 6040=toWord 32768
structure Run (M:Mem) (sp:Nat):Prop extends Const M where
  on:rd M 6011=1
  active:rd M 6012=0
  mode:rd M 5150=0
  stack:rd M 6010=toWord sp
  low:7000≤sp
  high:sp+8≤65536
structure Instr (M:Mem) (sp ty a b n p x y z:Nat):Prop where
  kind:rd M sp=toWord ty
  start:rd M (sp+1)=toWord a
  target:rd M (sp+2)=toWord b
  width:rd M (sp+3)=toWord n
  phase:rd M (sp+4)=toWord p
  ix:rd M (sp+5)=toWord x
  iy:rd M (sp+6)=toWord y
  iz:rd M (sp+7)=toWord z
structure Loaded (M:Mem) (ty a b n p x y z:Nat):Prop where
  kind:rd M 6023=toWord ty
  start:rd M 6020=toWord a
  target:rd M 6021=toWord b
  width:rd M 6022=toWord n
  phase:rd M 6019=toWord p
  ix:rd M 6029=toWord x
  iy:rd M 6030=toWord y
  iz:rd M 6031=toWord z
  half:rd M 6038=toWord (n/2)
  south:rd M 6015=toWord (a+n/2)
  east:rd M 6016=toWord (b+n/2)
def stable (i:Nat):=i=6006∨i=6007∨6100≤ i∧i < 6400∨7000≤ i
def Frame (M N:Mem) := ∀ i,stable i→ rd N i=rd M i
structure Leaf (M:Mem) (sp a b:Nat):Prop extends Const M where
  on:rd M 6011=1
  active:rd M 6012=0
  mode:rd M 5150=5
  stack:rd M 6010=toWord sp
  low:7000≤sp
  high:sp+8≤65536
  start:rd M 6041=toWord a
  target:rd M 6021=toWord b
  left:rd M 6048=0
  ix:rd M 6080=0
  width:rd M 6085=64
structure Popped (M:Mem) (sp:Nat):Prop extends Const M where
  on:rd M 6011=if 7000 < sp then 1 else 0
  active:rd M 6012=0
  mode:rd M 5150=0
  stack:rd M 6010=toWord (sp-8)
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderControl
section SourceHybridDecoderPop
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 670000
set_option maxRecDepth 5100
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z:Nat}
def protectedReg (i:Nat):=5200≤ i∧i≤5264∨6000≤ i∧i≤6005 ∨
    i=6008∨i=5001∨i=6024∨i=6040
theorem Const.move (h:Const M) (hr:Ready N) (hf : ∀ i,protectedReg i→ rd N i=rd M i) :
    Const N:=by
  refine ⟨hr,fun i hi => (hf _ (by unfold protectedReg;lia)).trans (h.idx i hi),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [hf _ (by unfold protectedReg;decide)]
  · exact h.base
  · exact h.rows
  · exact h.cols
  · exact h.actual
  · exact h.ids
  · exact h.spare
  · exact h.work
  · exact h.grid
  · exact h.floor
  · exact h.stride
theorem Frame.trans (h:Frame M N) (g:Frame N P):Frame M P :=
  fun i hi => (g _ hi).trans (h _ hi)
theorem Frame.external (h:Frame M N) (a:Nat) (ha:7000≤a):rd N a=rd M a :=
  h a (.inr (.inr (.inr ha)))
theorem Run.dispatch (h:Run M sp):State M 0 :=
  ⟨h.ready,h.on,h.active,h.mode,fun i hi => h.idx _ (by lia)⟩
theorem pop (I:Array Word) (h:Run s.M sp) :
    let t:=semXIR I Solve.z55.ir s
    Popped t.M sp∧Frame s.M t.M:=by
  have hs:=h.ready.size
  have h1:=h.low
  have h2:=h.high
  let t:=semXIR I Solve.z55.ir s
  have hf (i:Nat) (ha:i≠6011) (hb:i≠6010):rd t.M i=rd s.M i:=by
    simp only [t,Solve.z55,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm ha),rd_set_ne (Ne.symm hb)]
  have hv:Ready t.M:=by
    unfold t;rw [Solve.z55,Op.ir,semXIR]
    exact h.ready.block (by simp +decide [Prim.dst,Tiny.frozen])
  have hg:=h.toConst.move hv (fun i hi => hf _ (by unfold protectedReg at hi;lia) (by unfold protectedReg at hi;lia))
  refine ⟨⟨hg,?_,(hf _ (by decide) (by decide)).trans h.active,(hf _ (by decide) (by decide)).trans h.mode,?_⟩,
    fun i hi => hf _ (by unfold stable at hi;lia) (by unfold stable at hi;lia)⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Solve.z55,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.stack,h.floor,
        XOp.eval,toWord_lt_toWord (by decide:7000 < 2^64) (by lia:sp < 2^64)]
  · have h8:rd s.M 5208=toWord 8:=h.idx 8 (by decide)
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [Solve.z55,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.stack,h8,
        sub_toWord (by lia:sp < 2^64) (by lia:8≤sp)]
theorem pop_mode (I:Array Word) (h:Const s.M)
    (ho:rd s.M 6011=1) (ha:rd s.M 6012=0) (hm:rd s.M 5150=5)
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
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderPop
section SourceSeparateTriBatch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
def kept (z:Nat):=untouched z∧z≠5003∧z≠6043∧z≠6046∧z≠6052
def Unchanged (j i c z:Nat) := ∀ v,j < v→v < i→Outside v c z
structure Rows (M N:Mem) (j i c n:Nat):Prop where
  config:Config N j i c (n-i)
  first:j < i
  last:i≤n
  keep : ∀ z,kept z→Unchanged j i c z→ rd N z=rd M z
  update : ∀ v,j < v→v < i → ∀ k<64,
    side N v c k=side M v c k + cell M v j * side M j c k
theorem outside_high (hz:z<65536):Outside i c z:=by
  unfold Outside atRow matrixBase;omega
theorem Rows.initial (hj:j < n) (h:Config M j (j+1) c (n-(j+1))) :
    Rows M M j (j+1) c n:=⟨h,Nat.lt_succ_self _,hj,fun _ _ _ => rfl,fun _ _ _ => by omega⟩
theorem Rows.extend (h:Rows M N j i c n) (ht:Added N P j i c (n-i)) (hi:i<n) (hc:c+32≤32768) :
    Rows M P j (i+1) c n:=by
  have hj:=h.first
  refine ⟨by rw [show n-(i+1)=n-i-1 by lia];exact ht.config,Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _),hi,?_,?_⟩
  · intro z hz hu
    exact (ht.keep z hz.1 (hu i hj (Nat.lt_succ_self _))).trans
      (h.keep z hz (fun v hv hx => hu v hv (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))))
  intro v hv hx k hk
  by_cases he:v=i
  · subst v
    have he₁:side N i c k=side M i c k:=by
      unfold side lane
      rw [h.keep _ (by unfold kept untouched Tiny.away atRow matrixBase;lia)
        (by intro w hw hu;unfold Outside atRow;lia)]
    have he₂:cell N i j=cell M i j:=by
      unfold cell lane
      rw [h.keep _ (by unfold kept untouched Tiny.away atRow matrixBase;lia)
        (by
          intro w hw hu
          unfold Outside atRow
          lia)]
    have he₃:side N j c k=side M j c k:=by
      unfold side lane
      rw [h.keep _ (by unfold kept untouched Tiny.away atRow matrixBase;lia)
        (by intro w hw hu;unfold Outside atRow;lia)]
    rw [ht.changed k hk,he₁,he₂,he₃]
  · refine Eq.trans ?_ (h.update v hv (by lia) k hk)
    unfold side lane
    rw [ht.keep _ (by unfold untouched Tiny.away atRow matrixBase;lia)
      (by unfold Outside atRow;lia)]
theorem Rows.move (h:Rows M N j i c n) (hr:Tiny.Ready P)
    (hf : ∀ z,256≤z→ rd P z=rd N z):Rows M P j i c n:=by
  refine ⟨h.config.move hr (fun z hz _ => hf z hz.1),h.first,h.last,
    fun z hz ho => (hf z hz.1.1.1).trans (h.keep z hz ho),?_⟩
  intro v hv hx k hk
  refine Eq.trans ?_ (h.update v hv hx k hk)
  unfold side lane;rw [hf _ (by unfold atRow matrixBase;lia)]
theorem Rows.extra (h:Rows M N j i c n) (hi:Inv P) (hs:P.size=N.size)
    (hf : ∀ z,256≤z→ rd P z=rd N z):Rows M P j i c n :=
  h.move (h.config.ready.move hi hs (fun z hz => hf _ (by unfold Tiny.frozen at hz;lia))) hf
attribute [local irreducible] semXIR entryK
theorem Rows.batch (I:Array Word) (h:Rows M s.M j i c n) (hn:n≤65536)
    (hc:c+32≤32768) :
    Rows M (semXIR I (Op.repeatK 201 6048 40 Solve.z107).ir s).M j (i+min (n-i) 40) c n:=by
  have hj:=h.first
  apply count_limit I Solve.z107.ir (fun a t => Rows M t.M j (i+a) c n) s h.config.ready.inv
    (by decide) (by decide) (by decide) (by decide) h.config.count (by omega) (by decide)
  · exact h.extra (inv_entryK h.config.ready.inv (by decide)) (size_entryK ..)
      (fun a ha => entryK_frame _ (Bounds.apart ha) (by unfold cTmp;exact Bounds.apart ha))
  · intro a t ha ht
    have he:=step I ht.config (by omega) ht.first hc (by omega) (by omega)
    have hh:=ht.extend he (by omega) hc
    exact hh.extra (inv_decS hh.config.ready.inv (by decide)) (size_decS ..)
      (fun a ha => rd_decS (Bounds.apart ha) _)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriBatch
section SourceSeparateTriSetup
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
def setup:List Prim:=[.op .and 6043 6080 3006,.op .shl 6043 6043 5205,
  .op .mul 6046 6041 6040,.op .add 6046 6046 6000,.op .shr 6052 6021 3006,
  .op .add 6046 6046 6052,.op .mul 6047 6041 6040,.op .add 6047 6047 6000,
  .op .shr 6052 6041 3006,.op .add 6047 6047 6052,.op .sub 6048 5263 6080,
  .op .add 6057 6046 6040,.op .add 6047 6047 6040]
structure Cursor (M:Mem) (sp a c j:Nat):Prop extends Control.Const M where
  on:rd M 6011=1
  active:rd M 6012=0
  mode:rd M 5150=5
  stack:rd M 6010=toWord sp
  low:7000≤sp
  high:sp+8≤65536
  start:rd M 6041=toWord j
  target:rd M 6021=toWord (2*c)
  ix:rd M 6080=toWord (j-a)
  width:rd M 6085=toWord (a+64-j)
  lo:a≤j
  hi:j<a+64
  even:a%2=0
  bot:a+64≤65536
  edge:c+32≤32768
def freeze (z:Nat):=(256≤z∧z<65536∧z≠5003∧z≠6043∧z≠6046 ∧
    z≠6047∧z≠6048∧z≠6052∧z≠6057∧(z<6060∨6073<z∨z=6072))
def stable (z:Nat):=256≤z∧z≠5003∧z≠6043∧z≠6046 ∧
    z≠6047∧z≠6048∧z≠6052∧z≠6057∧(z<6060∨6073<z∨z=6072)
theorem Cursor.move (h:Cursor M sp a c j) (hr:Tiny.Ready N)
    (hf : ∀ z,freeze z→ rd N z=rd M z):Cursor N sp a c j:=by
  refine ⟨h.toConst.move hr (fun z hz => hf z (by unfold Control.protectedReg at hz;unfold freeze;omega)),
    ?_,?_,?_,?_,h.low,h.high,?_,?_,?_,?_,h.lo,h.hi,h.even,h.bot,h.edge⟩
  all_goals rw [hf _ (by unfold freeze;decide)]
  · exact h.on
  · exact h.active
  · exact h.mode
  · exact h.stack
  · exact h.start
  · exact h.target
  · exact h.ix
  · exact h.width
theorem setup_keep (M:Mem) (hz:stable z):rd (runPrims setup M) z=rd M z:=by
  apply rd_runPrims_of_not_writes
  intro p hp
  unfold stable at hz
  simp only [setup,List.mem_cons,List.not_mem_nil] at hp
  rcases hp with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h) <;>
    first | contradiction | (simp only [Prim.dst];lia)
def addOffset (M:Mem) (v:Nat) :=
    XOp.add.eval (XOp.add.eval (XOp.mul.eval (rd M 6041) (rd M 6040)) (rd M 6000))
      (XOp.shr.eval (rd M v) (rd M 3006))
theorem setup_raw (M:Mem) (hs:2^34≤M.size) :
    let N:=runPrims setup M
    rd N 6043=XOp.shl.eval (XOp.and.eval (rd M 6080) (rd M 3006)) (rd M 5205) ∧
    rd N 6046=addOffset M 6021∧rd N 6047=XOp.add.eval (addOffset M 6041) (rd M 6040) ∧
    rd N 6057=XOp.add.eval (addOffset M 6021) (rd M 6040) ∧
    rd N 6048=XOp.sub.eval (rd M 5263) (rd M 6080):=by
  have h:Static.known M (fun i => some (rd M i)):=fun i _ he => Option.some.inj he
  have h1:=h.block setup (by
    intro p hp
    have hle:p.dst < 65536 :=
      (show ∀ p∈setup,p.dst < 65536 by decide +kernel) p hp
    lia)
  exact ⟨h1.get rfl,h1.get rfl,h1.get rfl,h1.get rfl,h1.get rfl⟩
theorem offset_eq (h:Cursor M sp a c j) (hv:rd M z=toWord n) (hn:n<2^64) :
    addOffset M z=toWord (atRow j (n/2)):=by
  rw [addOffset,h.start,h.stride,h.base,hv,h.ready.one,Pivot.row_pointer,
    show (1:Word)=toWord 1 from rfl,shr_toWord hn (by decide)]
  exact toWord_add _ _
theorem parity_eq (h:Cursor M sp a c j) :
    XOp.shl.eval (XOp.and.eval (toWord (j-a)) 1) 5=Tiny.shift j:=by
  have h1:=h.bot
  have h2:=h.hi
  have h3:=h.even
  have h4:=h.lo
  rw [XOp.eval,XOp.eval,← BitVec.toNat_inj,BitVec.toNat_shiftLeft,BitVec.toNat_and,
      toNat_toWord (by lia),show (1:Word).toNat=2^1-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftLeft_eq,Nat.pow_one,show (5:Word).toNat % 64=5 by rfl,
    Tiny.shift,toNat_toWord (by lia:32*(j%2) < 2^64)]
  lia
theorem configure (h:Cursor M sp a c j) :
    let N:=runPrims setup M
    Cursor N sp a c j∧Rows M N j (j+1) c (a+64):=by
  have h₀:=h.lo
  have h₁:=h.hi
  have h₂:=h.bot
  have h₃:=h.edge
  have hr:=h.ready.block (ps:=setup) (by simp +decide [setup,Tiny.frozen,Prim.dst])
  have ht:=h.move hr (fun z hz => setup_keep _ (by unfold freeze at hz;unfold stable;exact ⟨hz.1,hz.2.2⟩))
  obtain ⟨hs,hp,hq,hd,hc⟩:=setup_raw M h.ready.size
  have hf:=offset_eq h h.target (by lia)
  rw [show 2*c/2=c by lia] at hf
  rw [h.ix,h.ready.one,h.ready.five,parity_eq h] at hs
  rw [hf] at hp hd
  rw [offset_eq h h.start (by lia)] at hq
  have h63:rd M 5263=toWord 63:=h.idx 63 (by decide)
  rw [h63,h.ix,sub_toWord (by decide) (by lia:j-a≤63),
    show 63-(j-a)=a+64-(j+1) by lia] at hc
  have adv (u:Nat):XOp.add.eval (toWord (atRow j u)) (rd M 6040) =
      toWord (atRow (j+1) u):=by
    rw [h.stride];exact (toWord_add _ _).trans (congrArg toWord (atRow_next _ _))
  rw [adv] at hq hd
  refine ⟨ht,⟨⟨hr,ht.stride,hs,hp,hq,hd,hc⟩,Nat.lt_succ_self _,by lia,?_,?_⟩⟩
  · intro z hz _
    exact setup_keep _ (by unfold kept untouched Tiny.away at hz;unfold stable;lia)
  · intro v hv hv';lia
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriSetup
section SourceSeparateTriDispatch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
theorem Cursor.dispatch (h:Cursor M sp a c j):Dispatch.State M 5 :=
  ⟨h.ready,h.on,h.active,h.mode,fun i hi => h.idx i (by lia)⟩
theorem Rows.cursor (h:Rows M N j i c n) (hc:Cursor M sp a c j) :
    Cursor N sp a c j:=by
  apply hc.move h.config.ready
  intro z hz
  unfold freeze at hz
  exact h.keep z (by unfold kept untouched Tiny.away;lia)
    (fun _ _ _ => outside_high (hz.2.1))
theorem Rows.before (h:Rows N P j i c n)
    (hf : ∀ z,z≠5003→ rd N z=rd M z):Rows M P j i c n:=by
  refine ⟨h.config,h.first,h.last,fun z hz ho => (h.keep z hz ho).trans (hf _ hz.2.1),?_⟩
  intro v hv hi k hk
  rw [h.update v hv hi k hk]
  unfold side cell lane
  simp (disch:=unfold atRow matrixBase;omega) only [hf]
theorem Rows.extra' (h:Rows M N j i c n) (hr:Tiny.Ready P)
    (hf : ∀ z,z≠5003→ rd P z=rd N z):Rows M P j i c n:=by
  refine ⟨⟨hr,?_,?_,?_,?_,?_,?_⟩,h.first,h.last,
    fun z hz ho => (hf z hz.2.1).trans (h.keep z hz ho),?_⟩
  all_goals try rw [hf _ (by decide)]
  · exact h.config.stride
  · exact h.config.shift
  · exact h.config.pivot
  · exact h.config.src
  · exact h.config.dst
  · exact h.config.count
  intro v hv hi k hk
  refine Eq.trans ?_ (h.update v hv hi k hk)
  unfold side lane;rw [hf _ (by unfold atRow matrixBase;lia)]
theorem word_ne (hl:0<n) (hu:n<2^64):toWord n≠0:=by
  intro he
  have:=congrArg BitVec.toNat he
  rw [toNat_toWord hu,show (0:Word).toNat=0 by rfl] at this
  lia
attribute [local irreducible] semXIR turn turns
theorem idle (I:Array Word) (h:Tiny.Ready s.M) :
    semXIR I Solve.z5.ir s=s:=by
  have hz:=h.zero
  cases s
  simp only [Solve.z5,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,hz,
    word_xor_zero,set_rd_self]
def tailIR:=XIR.ite 6048 Solve.z5.ir Solve.z108.ir
theorem launch_column (I:Array Word) (h:Cursor s.M sp a c j)
    (hz:rd s.M 6048=0) :
    ∃ x:St,Rows s.M x.M j (j+1+min (a+64-(j+1)) 40) c (a+64) ∧
      turn I s=decS 200 (semXIR I tailIR x):=by
  obtain ⟨y,hy,hf,he⟩:=Dispatch.phase5 I s h.dispatch
  have hm:=h.move hy.ready (fun z hu => hf z (by unfold freeze at hu;exact hu.2.2.1))
  have hr:=(configure hm).2.before hf
  let t:=semXIR I Solve.z106.ir y
  have ht:Rows s.M t.M j (j+1) c (a+64):=by
    have ht':t.M=runPrims setup y.M:=by
      unfold t;rw [show Solve.z106=Op.block setup from rfl,Op.ir,semXIR]
    rw [ht']
    exact hr
  refine ⟨_,ht.batch I h.bot h.edge,?_⟩
  rw [turn,he,Solve.z109,Op.ir,semXIR_seq,Op.ir,semXIR_seq,
    show (Op.branch 6048 Solve.z5 Solve.z106).ir=XIR.ite 6048 Solve.z5.ir Solve.z106.ir from rfl,
    semXIR_ite,hf _ (by decide),hz,ite_eq_left rfl]
  rfl
theorem Rows.resume (I:Array Word) (h:Rows M s.M j i c (a+64))
    (hc:Cursor s.M sp a c j) (hu:i<a+64) :
    ∃ x:St,Rows M x.M j (i+min (a+64-i) 40) c (a+64) ∧
      turn I s=decS 200 (semXIR I tailIR x):=by
  obtain ⟨y,hy,hf,he⟩:=Dispatch.phase5 I s hc.dispatch
  have hh:=h.extra' hy.ready hf
  have hz:rd y.M 6048≠0:=by
    rw [hh.config.count]
    exact word_ne (by omega) (by have:=hc.bot;omega)
  refine ⟨_,hh.batch I hc.bot hc.edge,?_⟩
  rw [turn,he,Solve.z109,Op.ir,semXIR_seq,Op.ir,semXIR_seq,
    show (Op.branch 6048 Solve.z5 Solve.z106).ir=XIR.ite 6048 Solve.z5.ir Solve.z106.ir from rfl,
    semXIR_ite,ite_eq_right hz,idle I hy.ready]
  rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriDispatch
section SourceSeparateTriTick
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
def visits (u:Nat):=max 1 ((63-u+39)/40)
theorem Rows.count_zero (h:Rows M N j n c n):rd N 6048=0:=by
  rw [h.config.count,Nat.sub_self];rfl
attribute [local irreducible] semXIR turn turns
theorem tick (I:Array Word) (h:Cursor s.M sp a c j)
    (hz:rd s.M 6048=0) :
    ∃ x:St,Rows s.M x.M j (a+64) c (a+64) ∧
      turns I (visits (j-a)) s=decS 200 (semXIR I Solve.z108.ir x):=by
  obtain ⟨x,hx,he⟩:=launch_column I h hz
  have hj:=h.lo
  have hj':=h.hi
  by_cases hl:a+64-(j+1)≤40
  · rw [show j+1+min (a+64-(j+1)) 40=a+64 by omega] at hx
    refine ⟨x,hx,?_⟩
    rw [show visits (j-a)=1 by unfold visits;omega,turns_succ I s 0,turns_zero,he,tailIR,
      semXIR_ite,ite_eq_left hx.count_zero]
  · have hi:j+1+min (a+64-(j+1)) 40 < a+64:=by omega
    have hn:rd x.M 6048≠0:=by
      rw [hx.config.count]
      exact word_ne (by omega) (by have:=h.bot;omega)
    rw [tailIR,semXIR_ite,ite_eq_right hn,idle I hx.config.ready] at he
    have hu:Rows s.M (decS 200 x).M j (j+1+min (a+64-(j+1)) 40) c (a+64):=hx.extra (inv_decS hx.config.ready.inv (by decide)) (size_decS ..)
      (fun z hz => rd_decS (Bounds.apart hz) _)
    obtain ⟨y,hy,hy'⟩:=hu.resume I (hu.cursor h) hi
    rw [show (j+1+min (a+64-(j+1)) 40)+min (a+64-(j+1+min (a+64-(j+1)) 40)) 40 =
      a+64 by omega] at hy
    refine ⟨y,hy,?_⟩
    rw [show visits (j-a)=2 by unfold visits;omega,turns_succ I s 1,he,turns_succ I _ 0,
      turns_zero,hy',tailIR,semXIR_ite,ite_eq_left hy.count_zero]
def bump:List Prim:=[.op .add 6041 6041 3006,.op .add 6080 6080 3006,
    .op .sub 6085 6085 3006]
def noncounter (z:Nat):=z≠6041∧z≠6080∧z≠6085
theorem bump_keep (M:Mem) (hz:noncounter z):rd (runPrims bump M) z=rd M z:=by
  unfold noncounter at hz
  simp (disch:=omega) only [bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem bump_ok (h:Cursor M sp a c j) :
    let N:=runPrims bump M
    Control.Const N∧rd N 6041=toWord (j+1)∧rd N 6080=toWord (j+1-a) ∧
    rd N 6085=toWord (a+64-(j+1)):=by
  have hs:=h.ready.size
  have hl:=h.lo
  have hu:=h.hi
  have hv:=h.ready.block (ps:=bump) (by simp +decide [bump,Tiny.frozen,Prim.dst])
  refine ⟨h.toConst.move hv (fun i hi => bump_keep M (by unfold Control.protectedReg at hi;unfold noncounter;lia)),?_,?_,?_⟩
  all_goals simp (disch:= first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
    [bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.start,h.ready.one,h.ix,h.width]
  · exact toWord_add _ 1
  · rw [show j+1-a=j-a+1 by lia]
    exact toWord_add _ 1
  · rw [show a+64-(j+1)=a+64-j-1 by lia]
    exact sub_toWord (by lia:a+64-j<2^64) (by lia:1≤a+64-j)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriTick
section SourceSeparateTriAdvance
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
def Next (M:Mem) (sp a c j:Nat) :=
  if j=a+64 then Control.Popped M sp else Cursor M sp a c j∧rd M 6048=0
structure Column (M N:Mem) (sp a c j:Nat):Prop where
  next:Next N sp a c (j+1)
  keep : ∀ z,Control.stable z→Unchanged j (a+64) c z→ rd N z=rd M z
  update : ∀ i,j < i→i<a+64 → ∀ k<64,
    side N i c k=side M i c k + cell M i j * side M j c k
theorem bump_next (h:Cursor M sp a c j) (hz:rd M 6048=0) (he:j+1≠a+64) :
    Cursor (runPrims bump M) sp a c (j+1)∧rd (runPrims bump M) 6048=0:=by
  obtain ⟨hc,hs,hi,hw⟩:=bump_ok h
  refine ⟨⟨hc,?_,?_,?_,?_,h.low,h.high,hs,?_,hi,hw,by have:=h.lo;exact Bounds.step this,
    by have:=h.hi;lia,h.even,h.bot,h.edge⟩,?_⟩
  all_goals rw [bump_keep _ (by unfold noncounter;decide)]
  · exact h.on
  · exact h.active
  · exact h.mode
  · exact h.stack
  · exact h.target
  · exact hz
theorem dec_pop (h:Control.Popped s.M sp):Control.Popped (decS 200 s).M sp:=by
  have hv:Tiny.Ready (decS 200 s).M:=h.ready.move (inv_decS h.ready.inv (by decide))
    (size_decS ..) (fun z hz => rd_decS (by unfold Tiny.frozen at hz;lia) s)
  refine ⟨h.toConst.move hv (fun z hz => rd_decS (by unfold Control.protectedReg at hz;lia) s),
    ?_,?_,?_,?_⟩
  all_goals rw [rd_decS (by decide)]
  · exact h.on
  · exact h.active
  · exact h.mode
  · exact h.stack
theorem dec_cursor (h:Cursor s.M sp a c j):Cursor (decS 200 s).M sp a c j:=by
  refine h.move (h.ready.move (inv_decS h.ready.inv (by decide)) (size_decS ..) ?_) ?_
  · intro z hz;exact rd_decS (by unfold Tiny.frozen at hz;lia) s
  · intro z hz;exact rd_decS (by unfold freeze at hz;exact Bounds.apart hz.1) s
attribute [local irreducible] semXIR turn turns
theorem finish_column (I:Array Word) (h:Cursor s.M sp a c j) (hz:rd s.M 6048=0) :
    let x:=decS 200 (semXIR I Solve.z108.ir s)
    Next x.M sp a c (j+1)∧Control.Frame s.M x.M:=by
  let y:St:=⟨runPrims bump s.M,s.o⟩
  have hb:=(bump_ok h)
  have he:semXIR I Solve.z108.ir s =
      semXIR I (.ite 6085 Solve.z5.ir Solve.z103.ir) y:=by
    rw [show Solve.z108=Op.seq (.block bump) (.branch 6085 Solve.z5 Solve.z103) from rfl,
      Op.ir,semXIR_seq,Op.ir,semXIR];rfl
  have hf:Control.Frame s.M y.M:=fun z hz =>
    bump_keep _ (by unfold noncounter;unfold Control.stable at hz;lia)
  have hw:rd y.M 6085=toWord (a+64-(j+1)):=hb.2.2.2
  dsimp only
  rw [he,semXIR_ite,Next]
  by_cases hp:rd y.M 6085=0
  swap
  ·
    have hm:=bump_next h hz (by
      intro he'
      rw [hw,he',Nat.sub_self] at hp
      exact hp rfl)
    rw [ite_eq_right hp,ite_eq_right (by intro he';rw [hw,he',Nat.sub_self] at hp;exact hp rfl),idle I (s:=y) hb.1.ready]
    exact ⟨⟨dec_cursor (s:=y) hm.1,(rd_decS (by decide) y).trans hm.2⟩,
      fun z hz => (rd_decS (by unfold Control.stable at hz;lia) y).trans (hf z hz)⟩
  · have hj:=h.hi
    have hu:=h.bot
    have he':j+1=a+64:=by
      by_contra hn
      exact word_ne (n:=a+64-(j+1)) (by lia) (by lia) (hw.symm.trans hp)
    rw [ite_eq_left hp,ite_eq_left he']
    have hv:=Control.pop_mode (s:=y) I hb.1
      ((bump_keep _ (by unfold noncounter;decide)).trans h.on)
      ((bump_keep _ (by unfold noncounter;decide)).trans h.active)
      ((bump_keep _ (by unfold noncounter;decide)).trans h.mode)
      ((bump_keep _ (by unfold noncounter;decide)).trans h.stack) h.low h.high
    exact ⟨dec_pop hv.1,fun z hz =>
      (rd_decS (by unfold Control.stable at hz;lia) _).trans ((hf.trans hv.2) z hz)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriAdvance
section SourceSeparateTriColumn
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
attribute [local irreducible] semXIR turn turns
theorem column (I:Array Word) (h:Cursor s.M sp a c j) (hz:rd s.M 6048=0) :
    Column s.M (turns I (visits (j-a)) s).M sp a c j:=by
  obtain ⟨x,hx,he⟩:=tick I h hz
  rw [he]
  obtain ⟨hn,hf⟩:=finish_column (s:=x) I (hx.cursor h) hx.count_zero
  refine ⟨hn,?_,?_⟩
  · intro z hz hu
    exact (hf z hz).trans (hx.keep _ (by
      unfold Control.stable at hz;unfold kept untouched Tiny.away;omega) hu)
  intro i hi hi' k hk
  refine Eq.trans ?_ (hx.update i hi hi' k hk)
  unfold side lane
  rw [hf.external _ (by unfold atRow matrixBase;lia)]
def beyond (a c n z:Nat) :=
  ∀ i<n,z < atRow (a+i) c∨atRow (a+i) c + n/2≤z
def partialSum (M N:Mem) (a c i k j:Nat) :=
  ∑ u∈Finset.range j,cell M (a+i) (a+u) * side N (a+u) c k
structure Strip (M N:Mem) (sp a c p:Nat):Prop where
  next:Next N sp a c (a+p)
  frame : ∀ z,Control.stable z→beyond a c 64 z→ rd N z=rd M z
  eqn : ∀ i<64,∀ k<64,side N (a+i) c k =
    side M (a+i) c k + partialSum M N a c i k (min i p)
theorem Column.same (h:Column M N sp a c (a+p)) (hi:i≤p) (hk:k<64) :
    side N (a+i) c k=side M (a+i) c k:=by
  unfold side lane
  rw [h.keep _ (by unfold Control.stable atRow matrixBase;lia)
    (by intro v hv hu;unfold Outside atRow;lia)]
theorem Column.sum (h:Column M N sp a c (a+p)) (hu:u≤p) (hk:k<64) :
    partialSum P N a c i k u=partialSum P M a c i k u:=by
  unfold partialSum
  apply Finset.sum_congr rfl
  intro v hv
  rw [h.same ((Finset.mem_range.mp hv).le.trans hu) hk]
theorem Strip.extend (h:Strip M N sp a c p) (ht:Column N P sp a c (a+p))
    (hp:p<64) (hb:a+64≤2*c) (hc:c+32≤32768) :
    Strip M P sp a c (p+1):=by
  refine ⟨ht.next,?_,?_⟩
  · intro z hz hu
    refine (ht.keep z hz ?_).trans (h.frame z hz hu)
    intro v hv hv'
    have hx:=hu (v-a) (by lia)
    rw [show a+(v-a)=v by lia] at hx
    exact hx
  intro i hi k hk
  by_cases hi':i≤p
  · rw [ht.same hi' hk,h.eqn i hi k hk,min_eq_left hi',min_eq_left (Bounds.step hi':i≤p+1),
      ht.sum hi' hk]
  have hf:cell N (a+i) (a+p)=cell M (a+i) (a+p):=by
    unfold cell lane
    rw [h.frame _ (by unfold Control.stable atRow matrixBase;lia)
      (by
        intro v hv
        by_cases hx:v < i <;> unfold atRow <;> lia)]
  have hg:partialSum M P a c i k (p+1) =
      partialSum M N a c i k p + cell M (a+i) (a+p)*side N (a+p) c k:=by
    have he:=ht.sum (P:=M) (i:=i) le_rfl hk
    unfold partialSum at he ⊢
    rw [Finset.sum_range_succ,he,ht.same le_rfl hk]
  rw [ht.update (a+i) (by lia) (by lia) k hk,hf,h.eqn _ hi _ hk,
    min_eq_right (by lia:p≤ i),min_eq_right (by lia:p+1≤ i),hg,add_assoc]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriColumn
section SourceHybridDecoderStack
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 660000
set_option maxRecDepth 5000
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k:Nat}
def headOp:=Op.block [.op .xor 6027 6010 3015]
def inc:Prim := .op .add 6027 6027 3006
def readOp (reg:Nat):=Op.seq (.load reg 6027) (.block [inc])
def dest (i:Nat):=i=6020∨i=6021∨i=6022∨i=6023∨i=6019∨i=6029∨i=6030∨i=6031
def clear (i:Nat):=i≠6027 ∧ ¬dest i
structure Reading (M N:Mem) (sp j:Nat):Prop where
  start:Run M sp
  ready:Ready N
  ptr:rd N 6027=toWord (sp+j)
  same : ∀ i,clear i→ rd N i=rd M i
theorem initial (I:Array Word) (h:Run s.M sp):Reading s.M (semXIR I headOp.ir s).M sp 0:=by
  rw [headOp,Op.ir,semXIR]
  have hs:=h.ready.size
  refine ⟨h,h.ready.block (by simp +decide [Prim.dst,Tiny.frozen]),?_,?_⟩
  · simp (disch:=refine Bounds.below hs ?_;decide) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,h.ready.zero,
      h.stack,XOp.eval,Scan.word_xor,Nat.add_zero]
  · intro i hi
    exact rd_set_ne (Ne.symm hi.1)
theorem Reading.next (I:Array Word) (h:Reading M s.M sp j) (hj:j < 8)
    (hk:dest k) :
    let t:=semXIR I (readOp k).ir s
    Reading M t.M sp (j+1)∧rd t.M k=rd M (sp+j) ∧
    ∀ i,i≠k→i≠6027→ rd t.M i=rd s.M i:=by
  have hs:=h.ready.size
  have hl:=h.start.low
  have hu:=h.start.high
  have hk1:4 < k:=by unfold dest at hk;lia
  have hk2:k < 65536:=by unfold dest at hk;lia
  have he:k≠6027:=by unfold dest at hk;rintro rfl;revert hk;decide
  have h3:k≠3006:=by unfold dest at hk;rintro rfl;revert hk;decide
  have hf (i:Nat) (hi:i≠k) (hi':i≠6027) :
      rd (semXIR I (readOp k).ir s).M i=rd s.M i:=by
    simp only [readOp,inc,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm hi),
      rd_set_ne (Ne.symm hi')]
  refine ⟨⟨h.start,?_,?_,fun i hi => (hf i (fun e => hi.2 (e.symm ▸ hk)) hi.1).trans (h.same i hi)⟩,?_,hf⟩
  · simp only [readOp,Op.ir,semXIR]
    exact (h.ready.set hk1 (by unfold Tiny.frozen;unfold dest at hk;lia)).block
      (by simp +decide [Prim.dst,Tiny.frozen,inc])
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [readOp,inc,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.ptr,h.ready.one]
    exact toWord_add (sp+j) 1
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [readOp,inc,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.ptr,
        toNat_toWord (by lia:sp+j < 2^64)]
    exact h.same _ (by unfold clear dest;lia)
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderStack
section SourceHybridDecoderLoaded
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 660000
set_option maxRecDepth 5100
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k:Nat}
def reg:Nat→Nat
  | 0 => 6023
  | 1 => 6020
  | 2 => 6021
  | 3 => 6022
  | 4 => 6019
  | 5 => 6029
  | 6 => 6030
  | _ => 6031
theorem region (j:Nat) (hj:j < 8):dest (reg j) ∧
    ∀ i,i < j→ reg i≠reg j:=by
  have he : ∀ j:Fin 8,dest (reg j.val) ∧ ∀ i:Fin 8,i.val < j.val→ reg i.val≠reg j.val:=by
    unfold dest;decide +kernel
  exact ⟨(he ⟨j,hj⟩).1,fun i hi => (he ⟨j,hj⟩).2 ⟨i,Nat.lt_trans hi hj⟩ hi⟩
def readSeq:Nat→Op
  | 0 => headOp
  | n+1 => .seq (readSeq n) (readOp (reg n))
structure SlotsAt (M N:Mem) (sp j:Nat):Prop extends Reading M N sp j where
  slot : ∀ i,i < j→ rd N (reg i)=rd M (sp+i)
theorem read_ok (I:Array Word) (h:Run s.M sp) (hj:j≤8) :
    SlotsAt s.M (semXIR I (readSeq j).ir s).M sp j:=by
  induction j with
  | zero => exact ⟨initial I h,fun i hi => by lia⟩
  | succ j ih =>
    have hx:=ih (by lia)
    obtain ⟨hr,hm⟩:=region j (by lia)
    obtain ⟨hy,hv,hf⟩:=hx.toReading.next I (by lia) hr
    rw [readSeq,Op.ir,semXIR_seq]
    refine ⟨hy,?_⟩
    intro i hi
    by_cases he:i=j
    · subst i;exact hv
    have h1:i < j:=by lia
    have h2:=(region i (Nat.lt_of_lt_of_le hi hj)).1
    exact (hf _ (hm _ h1) (by unfold dest at h2;lia)).trans (hx.slot _ h1)
theorem SlotsAt.readyRun (h:SlotsAt M N sp 8):Run N sp:=by
  have hp:=h.start
  exact ⟨hp.toConst.move h.ready (fun i hi => h.same i
      (by unfold protectedReg at hi;unfold clear dest;omega)),
    (h.same _ (by unfold clear dest;decide)).trans hp.on,
    (h.same _ (by unfold clear dest;decide)).trans hp.active,
    (h.same _ (by unfold clear dest;decide)).trans hp.mode,
    (h.same _ (by unfold clear dest;decide)).trans hp.stack,hp.low,hp.high⟩
theorem SlotsAt.frame (h:SlotsAt M N sp 8):Frame M N :=
  fun i hi => h.same _ (by unfold stable at hi;unfold clear dest;omega)
def ends:List Prim:=[.const 6012 0,.op .shr 6038 6022 3006,.op .add 6015 6020 6038,
    .op .add 6016 6021 6038,.op .eq 6018 6022 5264]
def endOp:=Op.block ends
def beginOp:=Op.seq (readSeq 8) endOp
def choice:=Op.branch 6018 Solve.z48 Solve.z77
theorem seq_ends (I:Array Word) (s:St) :
    semXIR I (.blk (inc::ends)) s=semXIR I (.blk ends) (semXIR I (.blk [inc]) s):=by
  simp only [semXIR,runPrims_cons,runPrims_nil]
theorem schedule (I:Array Word) (s:St) :
    semXIR I Solve.z78.ir s=semXIR I choice.ir (semXIR I beginOp.ir s):=by
  simp only [Solve.z78,choice,beginOp,Op.ir,semXIR_seq,readSeq,headOp,readOp,endOp,reg,ends,inc]
  congr 1
  exact seq_ends I _
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderLoaded
section SourceHybridDecoderFetch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 780000
set_option maxRecDepth 5600
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k:Nat}
def pureEnd (i:Nat):=i≠6012∧i≠6038∧i≠6015∧i≠6016∧i≠6018
theorem end_frame (M:Mem) (i:Nat) (hi:pureEnd i):rd (runPrims ends M) i=rd M i :=
  rd_runPrims_of_not_writes (ps:=ends) (i:=i) (by unfold pureEnd at hi;simp [ends,Prim.dst];lia) M
def halfW (M:Mem):=XOp.shr.eval (rd M 6022) (rd M 3006)
theorem end_raw (M:Mem) (hs:2^34≤M.size) :
    let N:=runPrims ends M
    rd N 6012=0∧rd N 6038=halfW M ∧
    rd N 6015=XOp.add.eval (rd M 6020) (halfW M) ∧
    rd N 6016=XOp.add.eval (rd M 6021) (halfW M) ∧
    rd N 6018=XOp.eq.eval (rd M 6022) (rd M 5264):=by
  have h:Static.known M (fun i => some (rd M i)):=fun i _ he => Option.some.inj he
  have h1:=h.block ends (by
    intro p hp
    have hle:p.dst < 65536 :=
      (show ∀ p∈ends,p.dst < 65536 by decide +kernel) p hp
    lia)
  exact ⟨h1.get rfl,h1.get rfl,h1.get rfl,h1.get rfl,h1.get rfl⟩
theorem end_run (h:Run M sp):Run (runPrims ends M) sp:=by
  exact ⟨h.toConst.move (h.ready.block (by simp +decide [ends,Prim.dst,Tiny.frozen]))
      (fun i hi => end_frame _ _ (by unfold protectedReg at hi;unfold pureEnd;omega)),
    (end_frame _ _ (by unfold pureEnd;decide)).trans h.on,(end_raw M h.ready.size).1,
    (end_frame _ _ (by unfold pureEnd;decide)).trans h.mode,
    (end_frame _ _ (by unfold pureEnd;decide)).trans h.stack,h.low,h.high⟩
theorem finish (h:SlotsAt M N sp 8) (hi:Instr M sp ty a b n p x y z)
    (hn:n < 2^64) :
    let T:=runPrims ends N
    Run T sp∧Loaded T ty a b n p x y z∧Frame M T ∧
      rd T 6018=if n=64 then 1 else 0:=by
  obtain ⟨_,hh,hs,he,hc⟩:=end_raw N h.ready.size
  have h2:rd N 6020=toWord a:=(h.slot 1 (by decide)).trans hi.start
  have h3:rd N 6021=toWord b:=(h.slot 2 (by decide)).trans hi.target
  have h4:rd N 6022=toWord n:=(h.slot 3 (by decide)).trans hi.width
  have h5:rd N 5264=toWord 64:=h.readyRun.idx 64 le_rfl
  have wh:halfW N=toWord (n/2):=by
    rw [halfW,h4,h.ready.one]; exact shr_toWord hn (by decide:1 < 64)
  rw [wh] at hh
  rw [wh,h2] at hs
  rw [wh,h3] at he
  refine ⟨end_run h.readyRun,⟨?_,?_,?_,?_,?_,?_,?_,?_,hh,hs.trans (toWord_add _ _),
     he.trans (toWord_add _ _)⟩,h.frame.trans (fun i hi => end_frame _ _
       (by unfold stable at hi;unfold pureEnd;omega)),?_⟩
  · exact (end_frame _ _ (by unfold pureEnd;decide)).trans ((h.slot 0 (by decide)).trans hi.kind)
  · exact (end_frame _ _ (by unfold pureEnd;decide)).trans h2
  · exact (end_frame _ _ (by unfold pureEnd;decide)).trans h3
  · exact (end_frame _ _ (by unfold pureEnd;decide)).trans h4
  · exact (end_frame _ _ (by unfold pureEnd;decide)).trans ((h.slot 4 (by decide)).trans hi.phase)
  · exact (end_frame _ _ (by unfold pureEnd;decide)).trans ((h.slot 5 (by decide)).trans hi.ix)
  · exact (end_frame _ _ (by unfold pureEnd;decide)).trans ((h.slot 6 (by decide)).trans hi.iy)
  · exact (end_frame _ _ (by unfold pureEnd;decide)).trans ((h.slot 7 (by decide)).trans hi.iz)
  have eq:toWord n=toWord 64↔n=64:=by
    constructor
    · intro he
      have ht:=congrArg BitVec.toNat he
      rwa [toNat_toWord hn,toNat_toWord (by decide)] at ht
    exact fun e => congrArg toWord e
  rw [hc,h4,h5,XOp.eval]
  simp only [eq]
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderFetch
section SourceHybridDecoderLarge
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 690000
set_option maxRecDepth 5200
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k:Nat}
theorem Instr.copy (h:Instr M sp ty a b n p x y z) (hf:Frame M N) (hl:7000≤sp) :
    Instr N sp ty a b n p x y z:=by
  constructor
  all_goals rw [hf.external _ (by lia)]
  · exact h.kind
  · exact h.start
  · exact h.target
  · exact h.width
  · exact h.phase
  · exact h.ix
  · exact h.iy
  · exact h.iz
theorem fetch (I:Array Word) (h:Run s.M sp) (hi:Instr s.M sp ty a b n p x y z)
    (hn:n < 2^64) :
    ∃ t:St,Run t.M sp∧Loaded t.M ty a b n p x y z∧Frame s.M t.M ∧
      semXIR I Solve.z116.ir s=(if n=64 then semXIR I Solve.z48.ir t else semXIR I Solve.z77.ir t):=by
  obtain ⟨u,hu,hf,he⟩:=phase0 I s h.dispatch
  have hm:Frame s.M u.M:=fun i hi => hf i (by unfold stable at hi;lia)
  have hr:Run u.M sp:=⟨h.toConst.move hu.ready (fun i hi => hf _ (by unfold protectedReg at hi;lia)),
    hu.on,hu.off,hu.phase,(hf _ (by decide)).trans h.stack,h.low,h.high⟩
  let t:=semXIR I beginOp.ir u
  have ht:=finish (read_ok I hr (le_rfl:8≤8)) (hi.copy hm h.low) hn
  have hw:t.M=runPrims ends (semXIR I (readSeq 8).ir u).M:=by
    unfold t;rw [beginOp,Op.ir,semXIR_seq,endOp,Op.ir,semXIR]
  rw [← hw] at ht
  refine ⟨t,ht.1,ht.2.1,hm.trans ht.2.2.1,?_⟩
  rw [he,schedule]
  change semXIR I (.ite 6018 Solve.z48.ir Solve.z77.ir) t=_
  rw [semXIR,ht.2.2.2]
  split <;> simp
theorem tri_large (I:Array Word) (h:Run s.M sp) (hi:Instr s.M sp 1 a b n p x y z)
    (hne:n≠64) (hn:n < 2^64) :
    ∃ t:St,Run t.M sp∧Loaded t.M 1 a b n p x y z∧Frame s.M t.M ∧
      semXIR I Solve.z116.ir s=semXIR I Solve.z61.ir t:=by
  obtain ⟨t,ht,hl,hf,he⟩:=fetch I h hi hn
  refine ⟨t,ht,hl,hf,?_⟩
  rw [he,ite_eq_right hne,Solve.z77,Op.ir,semXIR,hl.kind,ite_eq_right (by decide)]
theorem lu_large (I:Array Word) (h:Run s.M sp) (hi:Instr s.M sp 0 a b n p x y z)
    (hne:n≠64) (hn:n < 2^64) :
    ∃ t:St,Run t.M sp∧Loaded t.M 0 a b n p x y z∧Frame s.M t.M ∧
      semXIR I Solve.z116.ir s=semXIR I Solve.z76.ir t:=by
  obtain ⟨t,ht,hl,hf,he⟩:=fetch I h hi hn
  refine ⟨t,ht,hl,hf,?_⟩
  rw [he,ite_eq_right hne,Solve.z77,Op.ir,semXIR,hl.kind,ite_eq_left (by rfl)]
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderLarge
section SourceHybridDecoderSmall
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Control
open RecursionFast Lvm.X Lvm6.X Tiny Dispatch Quad.Tasks.Inner.Physical
set_option maxHeartbeats 650000
set_option maxRecDepth 5100
attribute [local irreducible] semXIR entryK
variable {M N P:Mem} {s t:St} {I:Array Word} {sp ty a b n p x y z j k:Nat}
def leafStart:=Op.block [.op .xor 6041 6020 3015,.const 6080 0,.const 6085 64]
def quiet (i:Nat):=i≠6041∧i≠6080∧i≠6085
structure Beginning (M:Mem) (sp a:Nat):Prop extends Run M sp where
  row:rd M 6041=toWord a
  left:rd M 6080=0
  width:rd M 6085=64
theorem begin_leaf (I:Array Word) (h:Run s.M sp) (ha:rd s.M 6020=toWord a) :
    let t:=semXIR I leafStart.ir s
    Beginning t.M sp a∧(∀ i,quiet i→ rd t.M i=rd s.M i) ∧
      semXIR I Solve.z48.ir s=semXIR I (.ite 6023 Solve.z46.ir Solve.z47.ir) t:=by
  let t:=semXIR I leafStart.ir s
  have hs:=h.ready.size
  have hv:Ready t.M:=by
    unfold t;rw [leafStart,Op.ir,semXIR];exact h.ready.block (by simp +decide [Tiny.frozen,Prim.dst])
  have hf (i:Nat) (hi:quiet i):rd t.M i=rd s.M i:=by
    simp (disch:=unfold quiet at hi;omega) only [t,leafStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hr:Run t.M sp:=⟨h.toConst.move hv (fun i hi => hf _ (by unfold protectedReg at hi;unfold quiet;lia)),
    (hf _ (by unfold quiet;decide)).trans h.on,(hf _ (by unfold quiet;decide)).trans h.active,
    (hf _ (by unfold quiet;decide)).trans h.mode,(hf _ (by unfold quiet;decide)).trans h.stack,h.low,h.high⟩
  refine ⟨⟨hr,?_,?_,?_⟩,hf,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [leafStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,ha,h.ready.zero,
       XOp.eval,Scan.word_xor]
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [leafStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [leafStart,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
  rw [Solve.z48,Op.ir,semXIR_seq];rfl
theorem start_tri (I:Array Word) (h:Beginning s.M sp a) (hb:rd s.M 6021=toWord b) :
    let t:=decS 200 (semXIR I Solve.z46.ir s)
    Leaf t.M sp a b∧Frame s.M t.M:=by
  let t:=decS 200 (semXIR I Solve.z46.ir s)
  have hs:=h.ready.size
  have hv:Ready t.M:=by
    unfold t;rw [Solve.z46,Op.ir,semXIR]
    exact (h.ready.block (by simp +decide [Prim.dst,Tiny.frozen])).set (by decide) (by unfold Tiny.frozen;decide)
  have hf (i:Nat) (h1:i≠200) (h2:i≠5150) (h3:i≠6048):rd t.M i=rd s.M i:=by
    simp only [t,rd_decS (Ne.symm h1),Solve.z46,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne (Ne.symm h2),rd_set_ne (Ne.symm h3)]
  have hk:=h.toConst.move hv (fun i hi => hf i (by unfold protectedReg at hi;lia)
    (by unfold protectedReg at hi;lia) (by unfold protectedReg at hi;lia))
  refine ⟨⟨hk,(hf _ (by decide) (by decide) (by decide)).trans h.on,
    (hf _ (by decide) (by decide) (by decide)).trans h.active,?_,
    (hf _ (by decide) (by decide) (by decide)).trans h.stack,h.low,h.high,
    (hf _ (by decide) (by decide) (by decide)).trans h.row,(hf _ (by decide) (by decide) (by decide)).trans hb,?_,
    (hf _ (by decide) (by decide) (by decide)).trans h.left,(hf _ (by decide) (by decide) (by decide)).trans h.width⟩,
    fun i hi => hf _ (by unfold stable at hi;lia) (by unfold stable at hi;lia) (by unfold stable at hi;lia)⟩
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
    [rd_decS,Solve.z46,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
theorem tri_leaf (I:Array Word) (h:Run s.M sp) (hi:Instr s.M sp 1 a b 64 p x y z) :
    let t:=decS 200 (semXIR I Solve.z116.ir s)
    Leaf t.M sp a b∧Frame s.M t.M:=by
  obtain ⟨t,ht,hl,hf,he⟩:=fetch I h hi (by decide)
  obtain ⟨hu,hg,hq⟩:=begin_leaf I ht hl.start
  obtain ⟨hv,hh⟩:=start_tri I hu ((hg _ (by unfold quiet;decide)).trans hl.target)
  have hw:rd (semXIR I leafStart.ir t).M 6023=toWord 1 :=
    (hg _ (by unfold quiet;decide)).trans hl.kind
  have hs:Frame t.M (semXIR I leafStart.ir t).M :=
    fun i hi => hg _ (by unfold stable at hi;unfold quiet;omega)
  rw [he,ite_eq_left rfl,hq,semXIR,hw,ite_eq_right (by decide)]
  exact ⟨hv,hf.trans (hs.trans hh)⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Control
end SourceHybridDecoderSmall
section SourceSeparateTriBase
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Tiny
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {sp p i j k t n d u a b r c z:Nat} {I:Array Word}
def guard (sp z:Nat) :=
  z=6006∨z=6007∨6100≤z∧z<6400∧z≠6325 ∨
  7000≤z∧z<sp∨65536≤z∧(z<9680453632∨2^34≤z)
theorem guard_stable (hz:guard sp z):Control.stable z:=by
  unfold guard at hz;unfold Control.stable;lia
structure Solved (M N:Mem) (sp a c n:Nat):Prop where
  pop:Control.Popped N sp
  keep : ∀ z,guard sp z→beyond a c n z→ rd N z=rd M z
  eqn : ∀ i<n,∀ k<n,side N (a+i) c k =
    side M (a+i) c k + partialSum M N a c i k i
structure Bounds (a c n:Nat):Prop where
  even:a%2=0
  left:a+n≤2*c
  right:2*c+n≤65536
theorem side_cell (M:Mem) (i c k:Nat):side M i c k=cell M i (2*c+k):=by
  unfold side cell lane atRow
  rw [show (2*c+k)/2=c+k/2 by lia,show (2*c+k)%2=k%2 by lia]
  simp only [add_zero,add_assoc]
theorem side_frame (h:Control.Frame M N) (a c k:Nat) :
    side N a c k=side M a c k:=by
  unfold side lane
  rw [h.external _ (by unfold atRow matrixBase;lia)]
theorem cell_frame (h:Control.Frame M N) (a k:Nat) :
    cell N a k=cell M a k:=side_frame h a 0 k
theorem partial_frame (h:Control.Frame M N) (P:Mem) (a c i k u:Nat) :
    partialSum N P a c i k u=partialSum M P a c i k u:=by
  unfold partialSum
  simp only [cell_frame h]
theorem Strip.before (h:Strip N P sp a c p) (hf:Control.Frame M N) :
    Strip M P sp a c p:=by
  refine ⟨h.next,fun z hz hu => (h.frame _ hz hu).trans (hf _ hz),?_⟩
  intro i hi k hk
  rw [h.eqn i hi k hk,partial_frame hf,side_frame hf]
theorem Strip.complete (h:Strip M N sp a c 64):Solved M N sp a c 64:=by
  have hp:=h.next
  rw [Next,ite_eq_left rfl] at hp
  exact ⟨hp,fun z hz => h.frame _ (guard_stable hz),fun i hi k hk => by
    rw [h.eqn _ hi _ hk,min_eq_left hi.le]⟩
theorem first (h:Control.Leaf M sp a (2*c)) (hb:Bounds a c 64):Strip M M sp a c 0:=by
  refine ⟨?_,fun _ _ _ => rfl,?_⟩
  · rw [Next,ite_eq_right (by lia)]
    have hx:=hb.left
    have hy:=hb.right
    refine ⟨⟨h.toConst,h.on,h.active,h.mode,h.stack,h.low,h.high,h.start,h.target,
      ?_,?_,Nat.le_add_right _ _,by lia,hb.even,by lia,by lia⟩,h.left⟩
    · rw [show a+0-a=0 by lia];exact h.ix
    · rw [show a+64-(a+0)=64 by lia];exact h.width
  intro i hi k hk
  simp [partialSum]
attribute [local irreducible] semXIR turn turns
theorem strip_run (I:Array Word) (h:Control.Leaf s.M sp a (2*c))
    (hb:Bounds a c 64) (hp:p≤64) :
    Strip s.M (turns I (Cycles.sumN visits p) s).M sp a c p:=by
  induction p with
  | zero =>
    rw [Cycles.sumN,turns_zero]
    exact first h hb
  | succ p ih =>
    have hh:=ih (by lia)
    have hv:=hh.next
    rw [Next,ite_eq_right (by lia)] at hv
    have hs:=column I hv.1 hv.2
    rw [show a+p-a=p by lia] at hs
    rw [Cycles.sumN,turns_add]
    exact hh.extend hs hp hb.left (by have:=hb.right;lia)
theorem leaf_run (I:Array Word) (h:Control.Run s.M sp)
    (hs:Control.Instr s.M sp 1 a (2*c) 64 0 0 0 0) (hb:Bounds a c 64) :
    Solved s.M (turns I (Cycles.triangular 0) s).M sp a c 64:=by
  obtain ⟨hl,hf⟩:=Control.tri_leaf I h hs
  have h₁:1+Cycles.sumN visits 64=Cycles.triangular 0:=Cycles.triangular_base
  rw [← h₁,turns_add,turns_succ I s 0,turns_zero,turn]
  exact ((strip_run (s:=decS 200 (semXIR I Solve.z116.ir s)) I hl hb le_rfl).before hf).complete
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri
end SourceSeparateTriBase
section SourceSeparateTriWriter
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri.Writer
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {i j p v:Nat} {xs:List Nat}
def adv:XIR := .blk [.op .add 6027 6027 3006]
structure Ptr (M:Mem) (p:Nat):Prop where
  inv:Inv M
  room:65536≤M.size
  one:rd M 3006=1
  ptr:rd M 6027=toWord p
  base:6400≤p
def Sender (v:Nat):=2560≤v∧v≤6399∧v≠6027
def write (I:Array Word) (s:St) (v:Nat):=semXIR I (.store 6027 v) s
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
  obtain ⟨hw,hk,hi⟩:=store_sem I s hp.inv (p:=6027) (v:=v) (by decide)
    (by unfold Sender at hv;unfold cTmp;exact Bounds.above hv.1) hp.ptr (by unfold regs;exact Nat.le_trans (by decide) hl) (Nat.lt_trans hh (by decide)) (Nat.lt_of_lt_of_le hh hm)
  have hz:=size_sem I (.store 6027 v) s
  exact ⟨⟨hi,hz.symm ▸ hm,(hk _ (Bounds.apart hl) (by decide)).trans hp.one,
    (hk _ (Bounds.apart hl) (by decide)).trans hp.ptr,hl⟩,hz,hw,fun z hv hz => hk _ hz hv⟩
theorem plus_ptr (I:Array Word) (hp:Ptr s.M p) :
    let t:=semXIR I adv s
    Ptr t.M (p+1)∧t.M.size=s.M.size ∧ ∀ z,z≠6027→ rd t.M z=rd s.M z:=by
  have hm:=hp.room
  have hz:=size_sem I adv s
  have hi:=inv_sem I (s:=s) (P:=adv) (by simp [adv,WF,Prim.dst]) hp.inv
  have hf (z:Nat) (hv:z≠6027):rd (semXIR I adv s).M z=rd s.M z :=
    rd_set_ne (Ne.symm hv)
  have ht:rd (semXIR I adv s).M 6027=rd s.M 6027 + rd s.M 3006:=rd_set_self (Bounds.below hm)
  rw [hp.ptr,hp.one] at ht
  exact ⟨⟨hi,hz.symm ▸ hm,(hf _ (by decide)).trans hp.one,ht.trans (toWord_add p 1),
    by have:=hp.base;exact Bounds.step this⟩,hz,hf⟩
structure SavedList (M N:Mem) (p:Nat) (xs:List Nat):Prop where
  ptr:Ptr N (p+xs.length)
  size:N.size=M.size
  values : ∀ i (hi:i < xs.length),rd N (p+i)=rd M xs[i]
  keep : ∀ z,z≠4→z≠6027→(z < p∨p+xs.length≤z)→ rd N z=rd M z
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
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work.Tri.Writer
end SourceSeparateTriWriter
section SourceRHSRegs
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
def central (k:Nat):=protectedReg k∨Adjoint.constReg k∨k=5001∨k=5203∨k=5216 ∨
  k=5232∨k=5248∨k=5263∨k=5264∨k=6101∨k=6117∨k=6311
def stable (k:Nat):=central k∨safe k∨k=6011∨k=5160∨k=6080∨k=6048
def moveReg (k:Nat):=6102≤k∧k≤6109∨6300≤k∧k≤6307
def stay (k:Nat):=stable k∨moveReg k
def pointers (k:Nat):=6034≤k∧k≤6036
theorem Regs.by_const (h:Regs M) (hi:Inv N) (hs:N.size=M.size)
    (hf : ∀ k,central k→ rd N k=rd M k):Regs N:=by
  have hg:=h.toGood.extend hi hs (W:=fun i => ¬central i)
    (fun i _ ne => hf i (not_not.mp ne)) (fun _ hp hn => hn (.inl hp))
  refine ⟨h.adj.via hg (fun _ hn hc => hn (.inr (.inl hc))),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [hf _ (by unfold central protectedReg Adjoint.constReg;decide)]
  all_goals first | exact h.grid | exact h.three | exact h.sixteen | exact h.halfBlock | exact h.stepR | exact h.edge | exact h.block | exact h.sol | exact h.slice | exact h.hold
structure Flux (M N:Mem):Prop where
  regs:Regs N
  frame : ∀ k,stay k→ rd N k=rd M k
theorem Flux.comp (h:Flux M N) (g:Flux N O):Flux M O :=
  ⟨g.regs,fun k hk => (g.frame _ hk).trans (h.frame _ hk)⟩
theorem stay_rng (hk:stay k):2560≤k∧k≠5003∧k≠6027∧k≠6052∧k≠6013 ∧
    ¬pointers k∧(k<6400∨6408 < k):=by
  unfold stay moveReg stable safe central protectedReg Adjoint.constReg at hk
  unfold pointers
  omega
theorem Flux.make (h:Regs M) (hi:Inv N) (hs:N.size=M.size)
    (hf : ∀ k,stay k→ rd N k=rd M k):Flux M N :=
  ⟨h.by_const hi hs (fun k hk => hf k (.inl (.inl hk))),hf⟩
structure Pointers (M:Mem) (a b c:Nat):Prop where
  left:rd M 6034=toWord a
  right:rd M 6035=toWord b
  dst:rd M 6036=toWord c
theorem Pointers.move (h:Pointers M a b c) (hf : ∀ i,pointers i→ rd N i=rd M i) :
    Pointers N a b c :=
  ⟨(hf _ (by unfold pointers;decide)).trans h.left,(hf _ (by unfold pointers;decide)).trans h.right,
    (hf _ (by unfold pointers;decide)).trans h.dst⟩
open Work.Tri.Writer
def regsOut:=[6034,6035,6036,6040,6116,6116,3015,6008]
def writeNine (I:Array Word) (s:St):=write I (save I regsOut s) 3015
theorem send (I:Array Word) (h:Regs s.M) (hp:Pointers s.M a b c)
    (hk:rd s.M 6027=toWord 6400) :
    let N:=(writeNine I s).M
    Flux s.M N∧Pointers N a b c:=by
  have hs:=h.room
  have h₁:=save_ok (s:=s) (xs:=regsOut) I (p:=6400) ⟨h.inv,Nat.le_trans (by decide) hs,h.one,hk,le_rfl⟩
    (by decide) (by simp +decide [regsOut,Sender])
  have h₂:=write_ok (s:=save I regsOut s) I h₁.ptr (v:=3015) (by unfold Sender;decide) (by decide)
  have hf (k:Nat) (hi:stay k∨pointers k):rd (writeNine I s).M k=rd s.M k:=by
    have hv:2560≤k∧k≠6027∧(k<6400∨6408 < k):=by
      rcases hi with hi | hi
      · have:=stay_rng hi;exact ⟨this.1,⟨this.2.2.1,this.2.2.2.2.2.2⟩⟩
      unfold pointers at hi;lia
    exact (h₂.keep k (Bounds.above hv.1) (by simp only [regsOut,List.length_cons,List.length_nil];lia)).trans
      (h₁.keep k (Bounds.above hv.1) (hv.2.1) (by simp only [regsOut,List.length_cons,List.length_nil];lia))
  exact ⟨Flux.make h h₂.ptr.inv (h₂.size.trans h₁.size) (fun i hi => hf i (.inl hi)),
    hp.move (fun i hi => hf i (.inr hi))⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSRegs
section SourceOrdinaryKSDualCharge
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
def elem (w:Word):=lift ⟨w.toNat % 2^32,Nat.mod_lt _ (by decide)⟩
def reg (M:Mem) (a:Nat) (j:Axis):=elem (rd M (a+j.val))
def packedRead (M:Mem) (a c:Nat):=elem (lane M a c)
def SumRead (w:Word) (v:H):=w.toNat < 2^63∧eval32 w=embed v
def Acc (M:Mem) (v:Cure.Vec) := ∀ j:Axis,SumRead (rd M (5350+j.val)) (v j)
theorem read_elem {w:Word} (hw:w.toNat < 2^32):Read w (elem w):=by
  refine ⟨hw,?_⟩
  have he:elem w=lift ⟨w.toNat,hw⟩:=congrArg lift (Fin.ext (Nat.mod_eq_of_lt hw))
  rw [he];rfl
theorem elem_eq {w:Word} (hr:Read w x):elem w=x :=
  ((read_elem hr.1).uniq hr).mp rfl
theorem elem_low {w:Word} (h:w.toNat < 2^32):eval32 w=embed (elem w) :=
  (read_elem h).2
theorem packed_low (M:Mem) (a c:Nat):(lane M a c).toNat < 2^32:=by
  rw [lane,BitVec.toNat_and,show (0xffffffff:Word).toNat=2^32-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)
theorem packed_eq (M:Mem) (a c:Nat):Read (lane M a c) (packedRead M a c) :=
  read_elem (packed_low ..)
theorem sum_step {w u v:Word} {e:H} (hw:SumRead w e) (hu:Read u x) (hv:Read v y) :
    SumRead (w ^^^ rawMul u v) (e + x*y):=by
  obtain ⟨h1,h2⟩:=raw_degree hu.1 hv.1 (by decide)
  refine ⟨by rw [BitVec.toNat_xor];exact Nat.xor_lt_two_pow hw.1 h1,?_⟩
  rw [eval32_xor,h2,hw.2,hu.2,hv.2,map_add,map_mul]
theorem sum_done {w:Word} (h:SumRead w x):Read (reduce32 w) x :=
  ⟨reduced_bound h.1,(reduce_value w).trans h.2⟩
theorem acc_keep (h:Acc M p) (hf : ∀ i,5350≤ i→i < 5362→ rd N i=rd M i):Acc N p:=by
  intro j
  rw [hf _ (Nat.le_add_right _ _) (by omega)]
  exact h j
def charge (n:Nat):Code :=
  [.load 6052 5309] ++ [op .clmul 6052 6052 6062] ++ [op .xor (5350+n) (5350+n) 6052] ++ [inc 5309]
def sites (n k:Nat):=k=6052∨k=5309∨5350≤k∧k<5350+n
theorem charge_one (h:Good s.M) (ha:rd s.M 5309=toWord addr)
    (hu:addr < 2^34) (hn:n < 12) :
    let u:=run I (charge n) s
    Shift s.M u.M (fun k => k=6052∨k=5309∨k=5350+n) ∧
    rd u.M 5309=toWord (addr+1) ∧
    rd u.M (5350+n)=(rd s.M (5350+n) ^^^ rawMul (rd s.M addr) (rd s.M 6062)):=by
  obtain ⟨h1,he1⟩:=get_spec (I:=I) (d:=6052) h (by unfold tmp;decide) ha hu
  obtain ⟨h2,he2⟩:=prim_spec (I:=I) (d:=6052) (a:=6052) (b:=6062) .clmul h1.ok (by unfold tmp;decide)
  rw [he1,h1.frame 6062 (by decide) (by decide)] at he2
  have h12:=h1.merge h2 (Y:=fun k => k=6052) (fun _ h => h.elim id id)
  obtain ⟨h3,he3⟩:=xor_spec (I:=I) (d:=5350+n) (a:=5350+n) (b:=6052) h2.ok (by unfold free;lia)
  rw [h12.frame (5350+n) (Bounds.step (by decide)) (by lia),he2] at he3
  have h13:=h12.merge h3 (Y:=fun k => k=6052∨k=5350+n) (fun _ h => h)
  obtain ⟨h4,he4⟩:=inc_spec (I:=I) h3.ok (d:=5309) (by unfold tmp;decide)
    ((h13.frame _ (by decide) (by lia)).trans ha)
  rw [charge,append,append,append]
  exact ⟨h13.merge h4 (by intro;tauto),he4,
    (h4.frame _ (Bounds.step (by decide)) (Bounds.after (by decide))).trans he3⟩
theorem charge_many (h:Good s.M) (ha:rd s.M 5309=toWord addr)
    (hl:65536≤addr) (hu:addr+12≤2^34) (hn:n≤12) :
    let u:=run I (many charge n) s
    Shift s.M u.M (sites n)∧rd u.M 5309=toWord (addr+n) ∧
    ∀ j < n,rd u.M (5350+j) =
      (rd s.M (5350+j) ^^^ rawMul (rd s.M (addr+j)) (rd s.M 6062)):=by
  induction n with
  | zero => rw [many,show run I [] s=s by unfold run;rfl];exact ⟨⟨h,fun _ _ _ => rfl⟩,ha,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨h1,hp,hv⟩:=ih (by lia)
    obtain ⟨h2,ha',he⟩:=charge_one (I:=I) h1.ok hp (by lia) (show n<12 from hn)
    rw [many,append]
    refine ⟨h1.merge h2 (by unfold sites;intro;lia),ha',?_⟩
    intro j hj
    by_cases hn':j=n
    · subst j
      rw [he,h1.frame (5350+n) (Bounds.step (by decide)) (by unfold sites;lia),
        h1.frame (addr+n) (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold sites;lia),
        h1.frame 6062 (by decide) (by unfold sites;lia)]
    rw [h2.frame _ (Bounds.step (by decide)) (by lia),hv _ (by lia)]
theorem charge_spec (h:Good s.M) (ha:rd s.M 5309=toWord addr)
    (hl:65536≤addr) (hu:addr+12≤2^34) (hc:Acc s.M p)
    (hr:Row s.M addr q) (hv:Read (rd s.M 6062) x) :
    let u:=run I (many charge 12) s
    Shift s.M u.M (sites 12)∧rd u.M 5309=toWord (addr+12) ∧
    Acc u.M (fun a => p a + q a * x):=by
  obtain ⟨hh,hp,he⟩:=charge_many (I:=I) h ha hl hu (le_refl 12)
  refine ⟨hh,hp,fun a => ?_⟩
  rw [he _ a.isLt]
  exact sum_step (hc a) (hr a) hv
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualCharge
section SourceOrdinaryKSDualDot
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
def scalar (d a:Nat):Code:=[.load d a] ++ [op .shr d d 5314] ++ [op .and d d 3017]
theorem scalar_spec (h:Regs s.M) (hd:d=6062∨d=6050)
    (hu:addr+j/2 < 2^34) (ha:rd s.M a=toWord (addr+j/2))
    (hj:rd s.M 5314=Tiny.shift j) :
    let u:=run I (scalar d a) s
    Shift s.M u.M (fun k => k=d)∧rd u.M d=lane s.M addr j:=by
  have ht:tmp d:=by unfold tmp;lia
  obtain ⟨h1,he1⟩:=get_spec (I:=I) h.toGood ht ha hu
  obtain ⟨h2,he2⟩:=prim_spec (I:=I) (a:=d) (b:=5314) .shr h1.ok ht
  have h12:=h1.merge h2 (Y:=fun k => k=d) (fun _ h => h.elim id id)
  obtain ⟨h3,he3⟩:=prim_spec (I:=I) (a:=d) (b:=3017) .and h2.ok ht
  rw [scalar,append,append]
  refine ⟨h12.merge h3 (fun _ h => h.elim id id),?_⟩
  rw [he3,he2,he1,h12.frame 3017 (by decide) (by rintro rfl;revert hd;decide),
      h1.frame 5314 (by decide) (by rintro rfl;revert hd;decide),h.mask,hj,Tiny.shift,lane]
  simp only [XOp.eval]
  rw [toNat_toWord (by lia),Nat.mod_eq_of_lt (by lia)]
def product (a:Nat):=scalar 6062 5308 ++ [plus 5308 5308 a] ++ many charge 12
def PW (k:Nat):=k=6062∨k=5308∨sites 12 k
theorem term_spec (h:Regs s.M) (ha:256≤a) (ha':a≠6062)
    (ht:rd s.M a=toWord c)
    (hu:addr+j/2 < 2^34) (hm:rd s.M 5308=toWord (addr+j/2))
    (hj:rd s.M 5314=Tiny.shift j)
    (hv:rd s.M 5309=toWord b) (hl:65536≤b) (hb:b+12≤2^34)
    (hr:Row s.M b q) (hc:Acc s.M p) :
    let u:=run I (product a) s
    Shift s.M u.M PW∧rd u.M 5308=toWord (addr+c+j/2)∧rd u.M 5309=toWord (b+12) ∧
      Acc u.M (fun k => p k + q k * packedRead s.M addr j):=by
  obtain ⟨h1,he⟩:=scalar_spec (I:=I) h (.inl rfl) hu hm hj
  obtain ⟨h2,hg⟩:=prim_spec (I:=I) (a:=5308) (b:=a) (d:=5308) .add h1.ok (by unfold tmp;decide)
  rw [h1.frame 5308 (by decide) (by decide),hm,h1.frame a ha ha',ht] at hg
  have h12:=h1.merge h2 (Y:=fun k => k=6062∨k=5308) (fun _ h => h)
  have hx:=packed_eq s.M addr j
  rw [← he,← h2.frame 6062 (by decide) (by decide)] at hx
  obtain ⟨h3,hh,hc'⟩:=charge_spec (I:=I) h2.ok
    ((h12.frame _ (by decide) (by decide)).trans hv) hl hb
    (acc_keep hc (fun _ _ _ => h12.frame _ (by lia) (by lia)))
    (hr.move (fun _ _ _ => h12.frame _ (by lia) (by lia))) hx
  rw [product,append,append,plus]
  refine ⟨h12.merge h3 (by unfold PW;tauto),?_,hh,hc'⟩
  rw [h3.frame 5308 (by decide) (by unfold sites;decide),hg,show addr+c+j/2=addr+j/2+c by lia]
  exact toWord_add ..
theorem head_27:flat Dual.z27=product 6040:=by rfl
theorem head_32:flat Dual.z32=product 6116:=by rfl
def span (M:Mem) (b n:Nat) := ∀ i,i<n→Row M (b+12*i) (reg M (b+12*i))
def dot (M:Mem) (addr b c j n:Nat) (k:Axis):H :=
  ∑ i∈Finset.range n,reg M (b+12*i) k * packedRead M (addr+c*i) j
theorem cleanPW : ∀ i,PW i → ¬constReg i ∧ ¬protectedReg i:=by
  unfold PW sites constReg protectedReg;intro;omega
theorem dot_loop (h:Regs s.M) (u:Op) (hs:flat u=product a)
    (ha:256≤a) (ha' : ¬PW a) (ht:rd s.M a=toWord c)
    (hn:rd s.M r=toWord n) (hn':n≤k) (hk:k < 2^64) (hr:256≤r)
    (hu : ∀ i,i<n→65536≤addr+c*i+j/2∧addr+c*i+j/2 < 2^34)
    (hm:rd s.M 5308=toWord (addr+j/2)) (hj:rd s.M 5314=Tiny.shift j)
    (hv:rd s.M 5309=toWord b) (hl:65536≤b) (hb:b+12*n≤2^34)
    (hw:span s.M b n) (hc:Acc s.M p) :
    let t:=step I (.repeatK 202 r k u) s
    Shift s.M t.M PW∧rd t.M 5309=toWord (b+12*n) ∧
      Acc t.M (fun k => p k + dot s.M addr b c j n k):=by
  let R:=fun i M => rd M 5308=toWord (addr+c*i+j/2)∧rd M 5309=toWord (b+12*i) ∧
      Acc M (fun k => p k + dot s.M addr b c j i k)
  have hi:R 0 s.M:=by simpa only [R,mul_zero,add_zero,dot,Finset.range_zero,
      Finset.sum_empty] using And.intro hm (And.intro hv hc)
  have hmv (i:Nat) (M N:Mem) (hi:R i M) (hf:Tiny.Pres M N):R i N :=
    ⟨(hf _ (by decide)).trans hi.1,(hf _ (by decide)).trans hi.2.1,
      acc_keep hi.2.2 (fun _ _ _ => hf _ (by lia))⟩
  have go (i:Nat) (v:St) (hi:i<n) (hg:Regs v.M) (hf:Keep s.M v.M PW)
      (hp:R i v.M):Shift v.M (step I u v).M PW∧R (i+1) (step I u v).M:=by
    obtain ⟨hlo,hup⟩:=hu i hi
    have hc0 : ¬PW 5314:=by unfold PW sites;decide
    have hn0:a≠6062:=fun he => ha' (.inl he)
    obtain ⟨h1,he1,he2,he3⟩:=term_spec (I:=I) hg ha hn0 ((hf _ ha ha').trans ht) hup hp.1
      ((hf _ (by decide) hc0).trans hj) hp.2.1 (Bounds.step hl) (by lia)
      ((hw i hi).move (fun _ _ _ => hf _ (by lia) (by unfold PW sites;lia))) hp.2.2
    have he:packedRead v.M (addr+c*i) j=packedRead s.M (addr+c*i) j:=by
      unfold packedRead lane
      rw [hf _ (Nat.le_trans (by decide) hlo) (by unfold PW sites;lia)]
    rw [step_run,hs]
    refine ⟨h1,?_,?_,?_⟩
    · rw [he1,Nat.mul_succ c i,← Nat.add_assoc]
    · rw [he2,Nat.mul_succ 12 i,← Nat.add_assoc]
    simpa only [dot,Finset.sum_range_succ,add_assoc,he] using he3
  obtain ⟨hv',_,he,hf⟩:=collect (I:=I) h (c:=202) (by decide) (by decide)
      hr hn' hk hn cleanPW u R hi hmv go
  exact ⟨hv',he,hf⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualDot
section SourceOrdinaryKSDualPrep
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
def eraseOne (j:Nat):=[const (5350+j) 0]
def erase:=many eraseOne 12
def clearSet (n k:Nat):=5350≤k∧k<5350+n
theorem erase_many (h:Good s.M) (hn:n≤12) :
    let u:=run I (many eraseOne n) s
    Shift s.M u.M (clearSet n) ∧ ∀ j < n,rd u.M (5350+j)=0:=by
  induction n with
  | zero =>
    rw [many,show run I [] s=s by unfold run;rfl]
    exact ⟨⟨h,fun _ _ _ => rfl⟩,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨h1,he⟩:=ih (by lia)
    obtain ⟨h2,hv⟩:=set_spec (I:=I) (d:=5350+n) (n:=0) h1.ok (by unfold tmp;lia)
    rw [many,eraseOne,append]
    refine ⟨h1.merge h2 (by unfold clearSet;intro;lia),?_⟩
    intro j hj
    by_cases hn':j=n
    · subst j;exact hv
    rw [h2.frame _ (Bounds.step (by decide)) (by lia),he _ (by lia)]
theorem erase_spec (h:Good s.M) :
    let u:=run I erase s
    Shift s.M u.M (clearSet 12)∧Acc u.M 0:=by
  obtain ⟨hh,he⟩:=erase_many (I:=I) h (le_refl 12)
  refine ⟨hh,fun j => ?_⟩
  rw [erase,he _ j.isLt]
  exact ⟨by decide,by rw [eval32_zero,Pi.zero_apply,map_zero]⟩
def fetch (j:Nat):Code:=[.load (5350+j) 5309] ++ [inc 5309]
def FW (n k:Nat):=k=5309∨clearSet n k
theorem fetch_many (h:Good s.M) (hp:rd s.M 5309=toWord addr)
    (hl:65536≤addr) (hu:addr+12≤2^34) (hn:n≤12) :
    let u:=run I (many fetch n) s
    Shift s.M u.M (FW n)∧rd u.M 5309=toWord (addr+n) ∧
      ∀ j < n,rd u.M (5350+j)=rd s.M (addr+j):=by
  induction n with
  | zero =>
    rw [many,show run I [] s=s by unfold run;rfl]
    exact ⟨⟨h,fun _ _ _ => rfl⟩,hp,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨h1,hp,he⟩:=ih (by lia)
    obtain ⟨h2,hv⟩:=get_spec (I:=I) (d:=5350+n) h1.ok (by unfold tmp;lia) hp (by lia)
    obtain ⟨h3,hp'⟩:=inc_spec (I:=I) (d:=5309) h2.ok (by unfold tmp;decide)
      ((h2.frame _ (by decide) (Bounds.before (by decide))).trans hp)
    have h23:=h2.merge h3 (Y:=fun k => k=5350+n∨k=5309) (fun _ h => h)
    rw [many,fetch,append,append]
    refine ⟨h1.merge h23 (by unfold FW clearSet;intro;lia),hp',?_⟩
    intro j hj
    by_cases hn':j=n
    · subst j
      rw [h3.frame _ (Bounds.step (by decide)) (Bounds.after (by decide)),hv,h1.frame _ (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold FW clearSet;lia)]
    rw [h23.frame _ (Bounds.step (by decide)) (by lia),he _ (by lia)]
theorem fetch_spec (h:Good s.M) (hp:rd s.M 5309=toWord addr)
    (hl:65536≤addr) (hu:addr+12≤2^34) (hr:Row s.M addr p) :
    let u:=run I (many fetch 12) s
    Shift s.M u.M (FW 12)∧rd u.M 5309=toWord (addr+12)∧Acc u.M p:=by
  obtain ⟨hh,hp,he⟩:=fetch_many (I:=I) h hp hl hu (le_refl 12)
  refine ⟨hh,hp,fun j => ?_⟩
  rw [he _ j.isLt]
  exact ⟨(hr j).1.trans (by decide),(hr j).2⟩
def bits:=[op .shr 5311 5303 3006] ++ [op .and 5314 5303 3006] ++ [op .shl 5314 5314 5205]
def BV (k:Nat):=k=5311∨k=5314
theorem hbits (n:Nat) (hn:n<2^64) :
    XOp.shr.eval (toWord n) 1=toWord (n/2) ∧
    XOp.shl.eval (XOp.and.eval (toWord n) 1) 5=Tiny.shift n:=by
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [XOp.eval,BitVec.toNat_ushiftRight,toNat_toWord hn,
      toNat_toWord (show n/2<2^64 by lia),Nat.shiftRight_eq_div_pow]
    rfl
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval,BitVec.toNat_shiftLeft,BitVec.toNat_and,
    toNat_toWord hn,show (1:Word).toNat=2^1-1 by rfl,Nat.and_two_pow_sub_one_eq_mod,
    Tiny.shift,toNat_toWord (show 32*(n%2)<2^64 by lia),Nat.shiftLeft_eq]
  change (n%2 * 32) % 2^64=_
  lia
theorem bits_spec (h:Good s.M) (he:rd s.M 5303=toWord n) (hn:n < 2^64) :
    let u:=run I bits s
    Shift s.M u.M BV∧rd u.M 5311=toWord (n/2)∧rd u.M 5314=Tiny.shift n:=by
  obtain ⟨h1,ha⟩:=prim_spec (I:=I) (d:=5311) (a:=5303) (b:=3006) .shr h (by unfold tmp;decide)
  obtain ⟨h2,hb⟩:=prim_spec (I:=I) (d:=5314) (a:=5303) (b:=3006) .and h1.ok (by unfold tmp;decide)
  obtain ⟨h3,hc⟩:=prim_spec (I:=I) (d:=5314) (a:=5314) (b:=5205) .shl h2.ok (by unfold tmp;decide)
  have h23:=h2.merge h3 (Y:=fun k => k=5314) (fun _ h => h.elim id id)
  rw [bits,append,append]
  refine ⟨h1.merge h23 (fun _ h => h),?_,?_⟩
  · rw [h23.frame _ (by decide) (by decide),ha,he,h.one,(hbits _ hn).1]
  rw [hc,hb,h2.ok.five,h1.frame 5303 (by decide) (by decide),he,h1.ok.one,(hbits _ hn).2]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualPrep
section SourceOrdinaryKSDualEmit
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
def reduce (d:Nat):=[op .shr 6066 d 3007,op .clmul 6066 6066 3010,
  op .shr 6066 6066 3008,op .clmul 6066 6066 3009,op .xor d d 6066]
theorem red_spec (h:Good s.M) (hd:free d) :
    let u:=run I (reduce d) s
    Shift s.M u.M (fun i => i=d∨i=6066)∧rd u.M d=reduce32 (rd s.M d):=by
  have hs:=h.room
  unfold free at hd
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (⟨Nat.le_trans (by decide) hd.1,.inr (Nat.lt_of_lt_of_le (by decide) hd.1)⟩)
      simp +decide [reduce,op,Op.check,Prim.dst,hd']
    · intro i hi hn
      simp (disch:=omega) only [run,reduce,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg; intro i hi;omega
  · simp only [run,reduce,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
      runPrims_cons,runPrims_nil,Prim.run]
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
       [rd_set_self,rd_set_ne,h.a,h.b,h.pol,h.bar]
    rfl
def finish (f:Bool) (d:Nat) :=
  if f then reduce d ++ mulC d d 6072 else reduce d
def factor (f:Bool) (M:Mem) (x:H):=if f then Read (rd M 6072) x else x=1
theorem finish_spec {f:Bool} (h:Good s.M) (hd:free d) (hu:SumRead (rd s.M d) y)
    (hx:factor f s.M x) :
    let u:=run I (finish f d) s
    Shift s.M u.M (fun k => k=d∨k=6066)∧Read (rd u.M d) (y*x):=by
  obtain ⟨h1,he⟩:=red_spec (I:=I) h hd
  have hy:=sum_done hu
  rw [← he] at hy
  cases f
  · change x=1 at hx
    rw [hx,mul_one];exact ⟨h1,hy⟩
  change Read (rd s.M 6072) x at hx
  obtain ⟨h2,hm⟩:=mul_spec (I:=I) (a:=d) (b:=6072) h1.ok hd
  rw [finish,ite_eq_left rfl,append]
  refine ⟨h1.merge h2 (fun _ h => h.elim id id),?_⟩
  rw [hm,h1.frame 6072 (by decide) (by unfold free at hd;lia)]
  exact hy.mul hx
def emit (f:Bool) (k:Nat) :=
  finish f (5350+k) ++ [.store 5313 (5350+k)] ++ [inc 5313]
def ew (k a j:Nat):=j=6066∨j=5313∨j=5350+k∨j=a
theorem emit_one {f:Bool} (h:Good s.M) (hn:n<12) (hu:SumRead (rd s.M (5350+n)) y)
    (hx:factor f s.M x) (hl:65536≤addr) (hb:addr < 2^34) (ha:rd s.M 5313=toWord addr) :
    let u:=run I (emit f n) s
    Shift s.M u.M (ew n addr)∧Read (rd u.M addr) (y*x)∧rd u.M 5313=toWord (addr+1):=by
  obtain ⟨h1,he1⟩:=finish_spec (I:=I) h (by unfold free;lia) hu hx
  obtain ⟨h2,he2⟩:=save_spec (I:=I) (d:=5350+n) h1.ok (by unfold tmp;lia)
    ((h1.frame _ (by decide) (by lia)).trans ha) hl hb
  have h12:=h1.merge h2 (Y:=fun j => j=5350+n∨j=6066∨j=addr) (by intro;tauto)
  obtain ⟨h3,he3⟩:=inc_spec (I:=I) (d:=5313) h2.ok (by unfold tmp;decide)
    ((h12.frame _ (by decide) (by lia)).trans ha)
  rw [emit,append,append]
  refine ⟨h12.merge h3 (by unfold ew;intro;tauto),?_,he3⟩
  rw [h3.frame addr (Nat.le_trans (by decide) hl) (Bounds.above hl),he2]
  exact he1
def outputs (a n j:Nat):=j=6066∨j=5313∨5350≤j∧j<5350+n∨a≤j∧j<a+n
theorem emit_many {f:Bool} (h:Good s.M) (hn:n≤12) (hu:Acc s.M p)
    (hx:factor f s.M x) (hl:65536≤addr) (hb:addr+12≤2^34) (ha:rd s.M 5313=toWord addr) :
    let u:=run I (many (emit f) n) s
    Shift s.M u.M (outputs addr n)∧rd u.M 5313=toWord (addr+n) ∧
      ∀ j:Axis,j.val<n→Read (rd u.M (addr+j.val)) (p j*x):=by
  induction n with
  | zero =>
    rw [many,show run I [] s=s by unfold run;rfl]
    exact ⟨⟨h,fun _ _ _ => rfl⟩,ha,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨h1,hp,hv⟩:=ih (by omega)
    have hnn:n<12:=hn
    let i:Axis:=⟨n,hnn⟩
    have hn':=hu i
    rw [← h1.frame (5350+i.val) (Bounds.step (by decide)) (by unfold outputs;dsimp [i];omega)] at hn'
    unfold factor at hx
    rw [← h1.frame 6072 (by decide) (by unfold outputs;omega)] at hx
    obtain ⟨h2,he,hv'⟩:=emit_one (I:=I) (f:=f) h1.ok hnn hn' hx (Bounds.step hl) (by omega) hp
    rw [many,append]
    refine ⟨h1.merge h2 (by unfold outputs ew;intro;omega),hv',?_⟩
    intro j hj
    by_cases he':j.val=n
    · rw [show j=i from Fin.ext he'];exact he
    rw [h2.frame _ (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold ew;omega)]
    exact hv _ (by omega)
theorem emit_all {f:Bool} (h:Good s.M) (hu:Acc s.M p)
    (hx:factor f s.M x) (hl:65536≤addr) (hb:addr+12≤2^34) (ha:rd s.M 5313=toWord addr) :
    let u:=run I (many (emit f) 12) s
    Shift s.M u.M (outputs addr 12)∧rd u.M 5313=toWord (addr+12) ∧
      Row u.M addr (fun k => p k*x):=by
  obtain ⟨h1,h2,h3⟩:=emit_many (I:=I) h (le_refl 12) hu hx hl hb ha
  exact ⟨h1,h2,fun k => h3 k k.isLt⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualEmit
section SourceOrdinaryKSDualFrame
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
def small (k:Nat):=(5300≤k∧k < 5362)∨k=6050∨k=6052∨k=6056∨k=6062∨k=6066∨k=6072
def dry (k:Nat):=PW k∨BV k
def frame (a n k:Nat):=small k∨a≤k∧k<a+12*n
theorem dry_small : ∀ i,dry i→small i:=by
  unfold dry PW sites BV small;intro;lia
theorem frame_safe {a n:Nat} (hl:65536≤a) : ∀ i,frame a n i → ¬ constReg i ∧ ¬ protectedReg i:=by
  unfold frame small constReg protectedReg;intro;omega
theorem high (hf:Keep M N W) (hw : ∀ i,W i→small i) (a:Nat) (ha:65536≤a) :
    rd N a=rd M a:=hf a (Nat.le_trans (by decide) ha) (fun e => by have:=hw a e; unfold small at this;omega)
theorem regs (h:Regs M) (hf:Shift M N W) (hw : ∀ i,W i→small i):Regs N :=
  h.via hf (by intro i hi;have:=hw i hi;unfold constReg;unfold small at this;omega)
theorem dry_regs (h:Regs M) (hf:Shift M N dry):Regs N:=regs h hf dry_small
theorem span_move (h:span M b n) (hf : ∀ i,b≤ i→i < b+12*n→ rd N i=rd M i) :
    span N b n:=by
  intro i hi k
  rw [reg,hf _ (by lia) (by lia)]
  exact h i hi k
theorem dot_move {a b c j n:Nat} (hb : ∀ i,b≤ i→i < b+12*n→ rd N i=rd M i)
    (hc : ∀ i,i<n→ rd N (a+c*i+j/2)=rd M (a+c*i+j/2)):dot N a b c j n=dot M a b c j n:=by
  funext k
  apply Finset.sum_congr rfl
  intro i hi
  replace hi:=Finset.mem_range.mp hi
  rw [reg,packedRead,hb _ (by lia) (by lia),lane,hc _ hi]
  rfl
theorem dot_high (hf:Keep M N W) (hw : ∀ i,W i→small i)
    (ha:65536≤a) (hb:65536≤b):dot N a b c j n=dot M a b c j n :=
  dot_move (fun _ _ _ => high hf hw _ (by lia)) (fun _ _ => high hf hw _ (Nat.le_trans (Bounds.step ha) (Nat.le_add_right _ _)))
theorem span_shift {r m:Nat} (h:span M b n) (hr:r+m≤n) (hf:Keep M N W)
    (hw : ∀ i,W i→small i) (hb:65536≤b):span N (b+12*r) m:=by
  apply span_move (M:=M) _ (fun i hi _ => high hf hw i (by lia))
  intro i hi
  rw [show b+12*r+12*i=b+12*(r+i) by lia]
  exact h _ (by lia)
theorem plus_spec (h:Good s.M) (hd:tmp d) (hx:rd s.M a=toWord n) (hy:rd s.M b=toWord j) :
    let u:=run I [plus d a b] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=toWord (n+j):=by
  obtain ⟨h1,he⟩:=prim_spec (I:=I) (a:=a) (b:=b) .add h hd
  rw [plus]
  refine ⟨h1,?_⟩
  rw [he,hx,hy];exact toWord_add ..
def synFirst:=bits ++ [const 5309 ds] ++ [plus 5308 6100 5311] ++ erase
theorem synFirst_spec (h:Regs s.M) (he:rd s.M 5303=toWord j) (hj:j < 75) :
    let u:=run I synFirst s
    Shift s.M u.M dry∧rd u.M 5308=toWord (rhsBase+j/2) ∧
    rd u.M 5309=toWord ds∧rd u.M 5311=toWord (j/2) ∧
    rd u.M 5314=Tiny.shift j∧Acc u.M 0:=by
  obtain ⟨h1,ha,hb⟩:=bits_spec (I:=I) h.toGood he (Nat.lt_trans hj (by decide))
  obtain ⟨h2,hv⟩:=set_spec (I:=I) (d:=5309) (n:=ds) h1.ok (by unfold tmp;decide)
  obtain ⟨h3,hm⟩:=plus_spec (I:=I) (d:=5308) h2.ok (by unfold tmp;decide) h2.ok.rhs
    ((h2.frame _ (by decide) (by decide)).trans ha)
  obtain ⟨h4,hz⟩:=erase_spec (I:=I) h3.ok
  have h34:=h3.merge h4 (Y:=fun i => i=5308∨clearSet 12 i) (fun _ h => h)
  have h24:=h2.merge h34 (Y:=fun i => i=5309∨i=5308∨clearSet 12 i) (fun _ h => h)
  rw [synFirst,append,append,append]
  refine ⟨h1.merge h24 (by unfold dry PW sites BV clearSet; intro;tauto),?_,?_,?_,?_,hz⟩
  · rw [h4.frame 5308 (by decide) (by unfold clearSet;decide),hm]
  · rw [h34.frame 5309 (by decide) (by unfold clearSet;decide),hv]
  · rw [h24.frame 5311 (by decide) (by unfold clearSet;decide),ha]
  rw [h24.frame 5314 (by decide) (by unfold clearSet;decide),hb]
def synSecond:=[const 5308 Copies.backup] ++ [plus 5308 5308 5311]
theorem synSecond_spec (h:Good s.M) (he:rd s.M 5311=toWord n) :
    let u:=run I synSecond s
    Shift s.M u.M (fun k => k=5308)∧rd u.M 5308=toWord (Copies.backup+n):=by
  obtain ⟨h1,hv⟩:=set_spec (I:=I) (d:=5308) (n:=Copies.backup) h (by unfold tmp;decide)
  obtain ⟨h2,he⟩:=plus_spec (I:=I) (d:=5308) h1.ok (by unfold tmp;decide) hv
    ((h1.frame _ (by decide) (by decide)).trans he)
  rw [synSecond,append]
  exact ⟨h1.merge h2 (fun _ h => h.elim id id),he⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualFrame
section SourceOrdinaryKSDualPos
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
theorem sub_spec (h:Good s.M) (hd:tmp d) (hx:rd s.M a=toWord n) (hy:rd s.M b=toWord j)
    (hn:n < 2^64) (hj:j≤n) :
    let u:=run I [op .sub d a b] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=toWord (n-j):=by
  obtain ⟨h1,he⟩:=prim_spec (I:=I) (a:=a) (b:=b) .sub h hd
  refine ⟨h1,?_⟩
  rw [he,hx,hy,sub_toWord hn hj]
def pos (d a:Nat):=strides d a 6040 6000 ++ [plus d d 5311]
def prep:=bits ++ pos 5318 5303 ++ erase
def PM (k:Nat):=BV k∨k=5318∨clearSet 12 k
theorem pos_spec (h:Regs s.M) (hd:d=5318∨d=5308)
    (he:rd s.M a=toWord n) (hg:rd s.M 5311=toWord (j/2)) :
    let u:=run I (pos d a) s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=toWord (matrixBase+32768*n+j/2):=by
  have hu:tmp d:=by unfold tmp;omega
  obtain ⟨h1,hv⟩:=stride_spec (I:=I) h.toGood hu he h.pitch h.matrix (by decide) (by rintro rfl;revert hd;decide)
  obtain ⟨h2,he⟩:=plus_spec (I:=I) h1.ok hu hv
    ((h1.frame _ (by decide) (by rintro rfl;revert hd;decide)).trans hg)
  rw [pos,append]
  exact ⟨h1.merge h2 (fun _ h => h.elim id id),he⟩
theorem pm_small : ∀ k,PM k→small k:=by
  unfold PM BV clearSet small;intro;omega
theorem prep_spec (h:Regs s.M) (he:rd s.M 5303=toWord j) (hj:j<65536) :
    let u:=run I prep s
    Shift s.M u.M PM∧rd u.M 5311=toWord (j/2)∧rd u.M 5314=Tiny.shift j ∧
      rd u.M 5318=toWord (matrixBase+32768*j+j/2)∧Acc u.M 0:=by
  obtain ⟨h1,ha,hb⟩:=bits_spec (I:=I) h.toGood he (Nat.lt_trans hj (by decide))
  obtain ⟨h2,hu⟩:=pos_spec (I:=I) (regs h h1 (by unfold small BV;intro;lia)) (.inl rfl)
    ((h1.frame _ (by decide) (by unfold BV;decide)).trans he) ha
  obtain ⟨h3,hs⟩:=erase_spec (I:=I) h2.ok
  have h23:=h2.merge h3 (Y:=fun k => k=5318∨clearSet 12 k) (fun _ h => h)
  rw [prep,append,append]
  exact ⟨h1.merge h23 (fun _ h => h),
    (h23.frame _ (by decide) (by unfold clearSet;decide)).trans ha,
    (h23.frame _ (by decide) (by unfold clearSet;decide)).trans hb,
    (h3.frame _ (by decide) (by unfold clearSet;decide)).trans hu,hs⟩
def IW (k:Nat):=k=6050∨k=6072∨k=6056∨k=6066
def invert:=scalar 6050 5318 ++ [cp 6072 6050] ++ [const 6056 30] ++
    [.repeatK 205 6056 30 Dual.z28] ++ mulC 6072 6072 6072
theorem inv_spec (h:Regs s.M) (hj:rd s.M 5314=Tiny.shift j)
    (hu:rd s.M 5318=toWord (matrixBase+32768*j+j/2)) (hn:j<65536) :
    let u:=run I invert s
    Shift s.M u.M IW∧Read (rd u.M 6072) (packedRead s.M (matrixBase+32768*j) j)⁻¹:=by
  obtain ⟨h1,hx⟩:=scalar_spec (I:=I) h (.inr rfl) (by unfold matrixBase;lia) hu hj
  obtain ⟨h2,hv⟩:=move_spec (I:=I) (d:=6072) (a:=6050) h1.ok (by unfold tmp;decide)
  obtain ⟨h3,he⟩:=set_spec (I:=I) (d:=6056) (n:=30) h2.ok (by unfold tmp;decide)
  have h23:=h2.merge h3 (Y:=fun k => k=6072∨k=6056) (fun _ h => h)
  have h13:=h1.merge h23 (Y:=fun k => k=6050∨k=6072∨k=6056) (fun _ h => h)
  have hh:=regs h h13 (by unfold small;intro;tauto)
  have hreg:=((h3.frame 6072 (by decide) (by decide)).trans hv).trans
    (h23.frame 6050 (by decide) (by decide)).symm
  obtain ⟨ho,hr,hf⟩:=Power.inverse (c:=205) I 6050 hh.ready (by unfold Power.safe;decide)
    (by decide) (by decide) (by decide) hreg he
  let v:=run I [const 6056 30] (run I [cp 6072 6050] (run I (scalar 6050 5318) s))
  let w:=semXIR I (Power.loop 6050 205).ir v
  let N:=runPrims (Power.mul 6072) w.M
  have hmul:(run I (mulC 6072 6072 6072) (run I [.repeatK 205 6056 30 Dual.z28] v)).M=N:=by
    unfold N w Power.loop Power.round Power.seq Power.mul run mulC op
    simp only [List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil]
    rfl
  have hk:Keep s.M N IW:=by
    intro k hk he
    exact (hf k hk (by unfold Power.safe;unfold IW at he;lia)).trans
      (h13.frame _ hk (by unfold IW at he;lia))
  have good:Good N:=⟨ho.inv,ho.size,ho.one,ho.r31,ho.r33,ho.m1,ho.m2,ho.zero,ho.rot,ho.five,
      (hk _ (by decide) (by unfold IW;decide)).trans h.width,
      (hk _ (by decide) (by unfold IW;decide)).trans h.rhs,
      (hk _ (by decide) (by unfold IW;decide)).trans h.stride⟩
  rw [invert,append,append,append,append]
  dsimp only
  rw [hmul]
  refine ⟨⟨good,hk⟩,?_⟩
  rw [hr,h23.frame 6050 (by decide) (by decide),hx]
  exact (packed_eq ..).inv
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualPos
section SourceV15RestoreTinySwap
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {B:Block} {σ:Order} {p q:Idx}
attribute [local irreducible] semXIR
def fields (i:Nat):=256≤ i∧(i < 6060∨6061 < i)
theorem id_spec (I:Array Word) (h:Ready s.M)
    (hp:rd s.M 5302=toWord (idbase+p.val))
    (hq:rd s.M 5320=toWord (idbase+q.val)) (hσ:Labelled s.M σ) :
    let N:=(semXIR I (Swap.swapPair 5302 5320).ir s).M
    Ready N∧Labelled N ((Equiv.swap p q).trans σ) ∧
      ∀ i,fields i→i≠idbase+p.val→i≠idbase+q.val→ rd N i=rd s.M i:=by
  obtain ⟨hi,hs,hk⟩:=Swap.pair I h.inv h.size (p:=5302) (q:=5320) (by unfold Swap.validPtr;decide)
    (by unfold Swap.validPtr;decide) (by unfold idbase;exact Bounds.step (by decide)) (by unfold idbase;exact Bounds.step (by decide))
    (by unfold idbase;lia) (by unfold idbase;lia) hp hq
  refine ⟨h.move hi (size_sem ..) ?_,?_,?_⟩
  · intro i hi
    unfold frozen at hi
    rw [hk _ (by unfold Swap.lowSafe;lia),Swap.swapAt,ite_eq_right (by unfold idbase;lia),
      ite_eq_right (by unfold idbase;lia)]
  · intro i
    rw [hk _ (by unfold Swap.lowSafe idbase;lia),Swap.swapAt,Equiv.trans_apply]
    by_cases hq':i=q
    · subst i;rw [ite_eq_left rfl,Equiv.swap_apply_right,hσ]
    · rw [ite_eq_right (by have hv:i.val≠q.val:=fun e => hq' (Fin.ext e);lia)]
      by_cases hp':i=p
      · subst i;rw [ite_eq_left rfl,Equiv.swap_apply_left,hσ]
      · rw [ite_eq_right (by have hv:i.val≠p.val:=fun e => hp' (Fin.ext e);lia),Equiv.swap_apply_of_ne_of_ne hp' hq',hσ]
  · intro i hi he he'
    unfold fields at hi
    rw [hk _ (by unfold Swap.lowSafe;lia),Swap.swapAt,ite_eq_right he',ite_eq_right he]
def chunk:Op := .repeatK 203 6056 48 Dual.z5
theorem chunk_eq:chunk.ir = .loopK 203 6056 (toWord 48) Solve.z94.ir:=rfl
theorem chunk_spec (I:Array Word) (h:Ready s.M)
    (hp:rd s.M 6034=toWord (ptr p.val))
    (hq:rd s.M 6035=toWord (ptr q.val)) (h48:rd s.M 6056=toWord 48)
    (ht:Stored s.M B) :
    let N:=(semXIR I chunk.ir s).M
    Ready N∧Stored N (fun i => B (Equiv.swap p q i)) ∧
      ∀ i,fields i→i≠6034→i≠6035→i≠6056 →
        (i < origin∨finish≤ i)→ rd N i=rd s.M i:=by
  have hv:Swap.Valid (ptr p.val) (ptr q.val) 48 :=
    ⟨ptr_lo _,ptr_lo _,ptr_hi _,ptr_hi _,by unfold ptr;lia⟩
  have he:=Swap.chunk I h.inv h.size (c:=203) (by decide) (by decide) hv (k:=48)
    (by decide) hp hq h48 h.one
  rw [min_self] at he
  rw [chunk_eq]
  refine ⟨h.move he.inv (size_sem ..) ?_,?_,?_⟩
  · intro i hi
    unfold frozen at hi
    have:=ptr_lo p.val
    have:=ptr_lo q.val
    exact he.frame _ (by unfold Swap.untouched Swap.safe Swap.lowSafe;lia) (by lia) (by lia)
  · intro i k hk
    dsimp only
    by_cases hi:i=p
    · subst i;rw [Equiv.swap_apply_left,lane_rd,he.forward _ (by lia)]
      exact ht _ _ hk
    by_cases hj:i=q
    · subst i;rw [Equiv.swap_apply_right,lane_rd,he.reverse _ (by lia)]
      exact ht _ _ hk
    rw [Equiv.swap_apply_of_ne_of_ne hi hj,lane_rd,he.frame _
      (by have:=ptr_lo i.val;unfold Swap.untouched Swap.safe Swap.lowSafe;lia)
      (by have hv:i.val≠p.val:=fun e => hi (Fin.ext e);unfold ptr;lia) (by have hv:i.val≠q.val:=fun e => hj (Fin.ext e);unfold ptr;lia)]
    exact ht _ _ hk
  · intro i hi hi' h' h'' he'
    unfold fields at hi
    unfold finish at he'
    exact he.frame _ (by unfold Swap.untouched Swap.safe Swap.lowSafe;lia)
      (by unfold ptr;lia) (by unfold ptr;lia)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinySwap
section SourceV15RestoreTinyExchange
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {B:Block} {σ:Order} {p q:Idx}
def initSwap:Op := .block [.op .xor 6049 5121 3015,.op .xor 6316 5321 3015]
def setSwap:Op := .block [.op .xor 6034 6315 3015,.op .xor 6035 6049 3015,.op .xor 6056 6116 3015]
def exchange:Op := .seq initSwap (.seq (Swap.swapPair 5302 5320) (.seq setSwap chunk))
theorem initSwap_spec (h:Ready s.M) :
    let N:=(semXIR I initSwap.ir s).M
    Ready N∧rd N 6049=rd s.M 5121∧rd N 6316=rd s.M 5321 ∧
      ∀ i,i≠6049→i≠6316→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [initSwap,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · intro i hi hj
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem setSwap_spec (h:Ready s.M) :
    let N:=(semXIR I setSwap.ir s).M
    Ready N∧rd N 6034=rd s.M 6315∧rd N 6035=rd s.M 6049∧rd N 6056=rd s.M 6116 ∧
      ∀ i,i≠6034→i≠6035→i≠6056→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [setSwap,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),?_,?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · intro i hi hj hk
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
def heldFrame (i:Nat):=256≤ i∧(i < origin∨finish≤ i)∧(i < idbase∨idend≤ i)
def outer (i:Nat):=heldFrame i∧(i < 6034∨6073 < i∨i=6040∨i=6043∨i=6045) ∧
  i≠6316∧i≠5311∧i≠5312∧i≠6018
attribute [local irreducible] semXIR
theorem exchange_spec (I:Array Word) (h:Ready s.M) (hb:Stored s.M B) (hl:Labelled s.M σ)
    (hq:rd s.M 5302=toWord (idbase+q.val)) (hp:rd s.M 5320=toWord (idbase+p.val))
    (hptr:rd s.M 5121=toWord (ptr p.val)) (hcur:rd s.M 6315=toWord (ptr q.val))
    (hw:rd s.M 6116=toWord 48) :
    let N:=(semXIR I exchange.ir s).M
    Ready N∧Stored N (fun i => B (Equiv.swap q p i))∧Labelled N ((Equiv.swap q p).trans σ) ∧
      rd N 6316=rd s.M 5321 ∧ ∀ i,outer i→ rd N i=rd s.M i:=by
  obtain ⟨h1,har,hv,hf⟩:=initSwap_spec (I:=I) h
  obtain ⟨h2,hl',hg⟩:=id_spec I h1 ((hf _ (by decide) (by decide)).trans hq)
    ((hf _ (by decide) (by decide)).trans hp) (hl.move fun i hi _ =>
      hf i (by unfold idbase at hi;exact Bounds.above hi) (by unfold idbase at hi;exact Bounds.above hi))
  obtain ⟨h3,hm,hn,ht,hh⟩:=setSwap_spec (I:=I) h2
  have hg' (i:Nat) (hi:fields i) (he:i < idbase∨idend≤ i) :=
    hg i hi (by unfold idend at he;lia) (by unfold idend at he;lia)
  have hf' (i:Nat) (hi:fields i) (he:i < idbase∨idend≤ i) (ha:i≠6049) (hz:i≠6316) :=
    (hg' i hi he).trans (hf i ha hz)
  obtain ⟨h4,hb',hk⟩:=chunk_spec I h3
    (hm.trans ((hf' _ (by unfold fields;decide) (by left;unfold idbase;decide) (by decide) (by decide)).trans hcur))
    (hn.trans ((hg' _ (by unfold fields;decide) (by left;unfold idbase;decide)).trans (har.trans hptr)))
    (ht.trans ((hf' _ (by unfold fields;decide) (by left;unfold idbase;decide) (by decide) (by decide)).trans hw))
    (hb.move (by
      intro i hi hj
      unfold finish origin at hj
      unfold origin at hi
      exact (hh _ (Bounds.above hi) (Bounds.above hi) (Bounds.above hi)).trans
        (hf' _ (by unfold fields;exact ⟨Nat.le_trans (by decide) hi,.inr (Nat.lt_of_lt_of_le (by decide) hi)⟩) (by left;unfold idbase;exact Nat.lt_trans hj (by decide)) (Bounds.above hi) (Bounds.above hi))))
  rw [exchange,Op.ir,semXIR_seq,Op.ir,semXIR_seq,Op.ir,semXIR_seq]
  have hu (i:Nat) (hi:fields i) (he:i < origin∨finish≤ i)
      (ha:i≠6034) (hc:i≠6035) (hd:i≠6056) :=
    (hk i hi ha hc hd he).trans (hh i ha hc hd)
  refine ⟨h4,hb',?_,?_,?_⟩
  · exact hl'.move fun i hi _ => by
      unfold idbase at hi
      exact hu _ (by unfold fields;exact ⟨Nat.le_trans (by decide) hi,.inr (Nat.lt_of_lt_of_le (by decide) hi)⟩) (by right;unfold finish origin;exact Nat.le_trans (by decide) hi)
        (Bounds.above hi) (Bounds.above hi) (Bounds.above hi)
  · exact (hu _ (by unfold fields;decide) (by left;unfold origin;decide) (by decide)
      (by decide) (by decide)).trans ((hg' _ (by unfold fields;decide)
      (by left;unfold idbase;decide)).trans hv)
  · intro i hi
    have hf0:fields i:=by unfold outer heldFrame at hi;unfold fields;lia
    exact (hu _ hf0 hi.1.2.1 (by unfold outer at hi;lia) (by unfold outer at hi;lia)
      (by unfold outer at hi;lia)).trans (hf' _ hf0 hi.1.2.2 (by unfold outer at hi;lia) hi.2.2.1)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyExchange
section SourceV15RestoreTinyLabels
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
def labelsStart:Op := .block [.const 5300 9940500480,.op .xor 5301 6001 3015]
def labelsOp:Op := .seq labelsStart (.repeatK 201 6309 16096 Dual.z0)
def labelSafe (i:Nat):=256≤ i∧i≠5300∧i≠5301∧(i < idbase∨idend≤ i)
structure PreparedIDs (M:Mem) (j:Nat) (N:Mem):Prop where
  a:rd N 5300=toWord (idbase+j)
  b:rd N 5301=toWord (68096+j)
  made : ∀ k,k<j→ rd N (idbase+k)=toWord (68096+k)
  frame : ∀ i,labelSafe i→ rd N i=rd M i
theorem PreparedIDs.move (h:PreparedIDs M j N) (hf:Pres N R):PreparedIDs M j R :=
  ⟨(hf _ (by decide)).trans h.a,(hf _ (by decide)).trans h.b,
   fun k hk => (hf _ (by unfold idbase;exact Bounds.step (by decide))).trans (h.made k hk),
   fun i hi => (hf _ hi.1).trans (h.frame _ hi)⟩
theorem labelsStart_spec (I:Array Word) (h:Ready s.M) (hr:rd s.M 6001=toWord 68096) :
    let N:=(semXIR I labelsStart.ir s).M
    Ready N∧PreparedIDs s.M 0 N:=by
  have hs:=h.size
  simp only [labelsStart,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),⟨?_,?_,by intro k hk;lia,?_⟩⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne];rfl
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,hr,XOp.eval]
    exact BitVec.xor_zero
  · intro i hi;unfold labelSafe at hi
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
def labelsStep:Op := .block [.op .add 5301 5301 3006,.op .add 5300 5300 3006]
theorem labelsStep_spec (h:Ready M) :
    let N:=runPrims [.op .add 5301 5301 3006,.op .add 5300 5300 3006] M
    Ready N∧rd N 5300=rd M 5300 + toWord 1∧rd N 5301=rd M 5301 + toWord 1 ∧
      ∀ i,i≠5300→i≠5301→ rd N i=rd M i:=by
  have hs:=h.size
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.one];rfl
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.one];rfl
  · intro i hi hj;simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem labels_next (I:Array Word) (h:Ready s.M) (hj:j < 16096)
    (hu:PreparedIDs M j s.M) :
    let N:=(semXIR I Dual.z0.ir s).M
    Ready N∧PreparedIDs M (j+1) N:=by
  obtain ⟨h1,ha,hf⟩:=write h (by decide) (by decide:256≤5301) hu.a
    (by unfold idbase;exact Bounds.step (by decide)) (by unfold idbase;lia)
  obtain ⟨h2,hx,hy,hg⟩:=labelsStep_spec h1
  simp only [Dual.z0,Op.ir,semXIR]
  refine ⟨h2,⟨?_,?_,?_,?_⟩⟩
  · rw [hx,hf _ (by decide) (by unfold idbase;exact Bounds.before (by decide)),hu.a,toWord_add,Nat.add_assoc]
  · rw [hy,hf _ (by decide) (by unfold idbase;exact Bounds.before (by decide)),hu.b,toWord_add,Nat.add_assoc]
  · intro k hk
    rw [hg _ (by unfold idbase;exact Bounds.after (by decide)) (by unfold idbase;exact Bounds.after (by decide))]
    by_cases he:k=j
    · subst k;rw [ha,hu.b]
    rw [hf _ (by unfold idbase;exact Bounds.step (by decide)) (by lia),hu.made _ (by lia)]
  · intro i hi
    exact (hg _ hi.2.1 hi.2.2.1).trans ((hf _ hi.1 (by unfold labelSafe idend at hi;lia)).trans (hu.frame _ hi))
theorem labels_spec (I:Array Word) (h:Ready s.M) (hr:rd s.M 6001=toWord 68096)
    (hn:rd s.M 6309=toWord 16096) :
    let N:=(semXIR I labelsOp.ir s).M
    Ready N∧Labelled N (Equiv.refl _) ∧ ∀ i,labelSafe i→ rd N i=rd s.M i:=by
  obtain ⟨h1,h0⟩:=labelsStart_spec I h hr
  obtain ⟨h2,hu⟩:=run_loop I Dual.z0 (PreparedIDs s.M) h1 (c:=201) (a:=6309) (k:=16096)
    (by decide) (by decide) (by decide) le_rfl (by decide)
    ((h0.frame _ (by unfold labelSafe idbase;decide)).trans hn) h0
    (fun _ _ _ g e => g.move e) (fun _ _ hj g v => labels_next I g hj v)
  rw [labelsOp,Op.ir,semXIR_seq]
  exact ⟨h2,fun i => hu.made _ i.isLt,hu.frame⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyLabels
section SourceV15RestoreTinyInspect
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {B:Block} {σ:Order} {p q:Idx}
def inspectLoad:Op := .seq (.load 6316 6047)
  (.block [.op .shr 6316 6316 6043,.op .and 6316 6316 3017])
def inspectId:Op := .seq (.load 5123 5122) (.block [.op .ltu 5124 5123 5120])
def inspect:Op := .seq inspectLoad inspectId
def key (σ:Order) (p:Idx):=68096+(σ p).val
theorem key_lt (σ:Order) (p:Idx):key σ p < 2^32:=by unfold key;omega
theorem inspectLoad_spec (h:Ready s.M) (hj:j<96)
    (ha:rd s.M 6047=toWord (ptr p.val + j/2))
    (hr:rd s.M 6043=shift j) :
    let N:=(semXIR I inspectLoad.ir s).M
    Ready N∧rd N 6316=lane s.M (ptr p.val) j ∧
      ∀ i,i≠6316→ rd N i=rd s.M i:=by
  have hs:=h.size
  have hm:=ptr_hi p
  simp only [inspectLoad,Op.ir,semXIR]
  refine ⟨(h.set (by decide) (by unfold frozen;decide)).block (by simp +decide [Prim.dst,frozen]),?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,ha,hr,h.mask,
       toNat_toWord (by lia:ptr p.val + j/2 < 2^64),read_shr];rfl
  · intro i hi
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem inspectId_spec (h:Ready s.M) (ha:rd s.M 5122=toWord (idbase+p.val))
    (hr:rd s.M 5120=toWord a) (hm:a≤2^32) (hl:Labelled s.M σ) :
    let N:=(semXIR I inspectId.ir s).M
    Ready N∧rd N 5123=toWord (key σ p)∧(rd N 5124=0↔a≤key σ p) ∧
      ∀ i,i≠5123→i≠5124→ rd N i=rd s.M i:=by
  have hs:=h.size
  have hx:toWord (key σ p) < toWord a↔key σ p < a:=by
    change (toWord (key σ p)).toNat < (toWord a).toNat↔_
    rw [toNat_toWord (by have:=key_lt σ p;exact Nat.lt_trans this (by decide)),toNat_toWord (Nat.lt_of_le_of_lt hm (by decide))]
  simp only [inspectId,Op.ir,semXIR]
  refine ⟨(h.set (by decide) (by unfold frozen;decide)).block (by simp +decide [Prim.dst,frozen]),?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,ha,
       toNat_toWord (by unfold idbase;omega:idbase+p.val<2^64),hl p,key]
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,ha,hr,
       toNat_toWord (by unfold idbase;omega:idbase+p.val<2^64),hl p]
    simp [XOp.eval,show toWord (68096+(σ p).val) < toWord a↔key σ p < a from hx]
  · intro i hi hj
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem inspect_spec (I:Array Word) (h:Ready s.M) (hj:j<96)
    (hc:rd s.M 6047=toWord (ptr p.val + j/2))
    (hd:rd s.M 6043=shift j)
    (ha:rd s.M 5122=toWord (idbase+p.val))
    (hr:rd s.M 5120=toWord a) (hm:a≤2^32) (hl:Labelled s.M σ) :
    let N:=(semXIR I inspect.ir s).M
    Ready N∧rd N 6316=lane s.M (ptr p.val) j ∧
      rd N 5123=toWord (key σ p)∧(rd N 5124=0↔a≤key σ p) ∧
      ∀ i,i≠5123→i≠5124→i≠6316→ rd N i=rd s.M i:=by
  obtain ⟨g,hv,hf⟩:=inspectLoad_spec (I:=I) h hj hc hd
  obtain ⟨u,hu,he,hg⟩:=inspectId_spec (I:=I) g ((hf _ (by decide)).trans ha)
    ((hf _ (by decide)).trans hr) hm (hl.move fun i hi _ => hf i (by unfold idbase at hi;exact Bounds.above hi))
  rw [inspect,Op.ir,semXIR_seq]
  exact ⟨u,(hg _ (by decide) (by decide)).trans hv,hu,he,
    fun i hi hj hk => (hg _ hi hj).trans (hf _ hk)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyInspect
section SourceV15RestoreTinyMark
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
open Quad.Tasks.OuterSetup.Geometry.EC Binary
variable {B:Block} {σ:Order} {p q:Idx}
def marked (B:Block) (q:Idx) (j:Nat):Block:=fun i k =>
  if i=q then B i k + if k=82+j then 1 else 0 else B i k
theorem half_nat {j:Nat} (hj:j<2^64) :
    XOp.shr.eval (toWord j) 1=toWord (j/2):=by
  rw [eval_shr1,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    toNat_toWord hj,toNat_toWord (by lia)]
theorem one32:eval32 1=1:=word_one _
def markAddr:Op := .block [.op .add 5312 6315 5241,.op .shr 5311 6313 3006,
  .op .add 5312 5312 5311,.op .shl 5311 3006 6043]
def markLoad:Op := .seq (.load 6052 5312) (.block [.op .xor 6052 6052 5311])
def mark:Op := .seq markAddr (.seq markLoad (.store 5312 6052))
theorem markAddr_spec (h:Ready s.M) (hj:j < 6) (hq:rd s.M 6315=toWord (ptr q.val))
    (hr:rd s.M 6043=shift j) (he:rd s.M 6313=toWord j) (hc:rd s.M 5241=toWord 41) :
    let N:=(semXIR I markAddr.ir s).M
    Ready N∧rd N 5312=toWord (ptr q.val + 41+j/2)∧rd N 5311=high j 1 ∧
      ∀ i,i≠5311→i≠5312→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [markAddr,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.one,he,hq,hc,
        half_nat (by lia:j<2^64)]
    exact (congrArg (· + toWord (j/2)) (toWord_add (ptr q.val) 41)).trans (toWord_add _ _)
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.one,hr]
    rfl
  · intro i hi hj
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem markLoad_spec (h:Ready s.M) (ha:rd s.M 5312=toWord a) (hu:a<2^34) :
    let N:=(semXIR I markLoad.ir s).M
    Ready N∧rd N 6052=rd s.M a ^^^ rd s.M 5311 ∧
      ∀ i,i≠6052→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [markLoad,Op.ir,semXIR]
  refine ⟨(h.set (by decide) (by unfold frozen;decide)).block (by simp +decide [Prim.dst,frozen]),?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,ha,toNat_toWord (by lia:a<2^64)]
    rfl
  · intro i hi
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem mark_spec (I:Array Word) (h:Ready s.M) (hj:j < 6) (hq:rd s.M 6315=toWord (ptr q.val))
    (hr:rd s.M 6043=shift j) (he:rd s.M 6313=toWord j) (hc:rd s.M 5241=toWord 41)
    (hb:Stored s.M B) :
    let N:=(semXIR I mark.ir s).M
    Ready N∧Stored N (marked B q j) ∧
      ∀ i,256≤ i→i≠5311→i≠5312→i≠6052→(i<origin∨finish≤ i)→ rd N i=rd s.M i:=by
  have hlo:=ptr_lo q.val
  have hhi:=ptr_hi q
  obtain ⟨h1,ha,hb',hf⟩:=markAddr_spec (I:=I) h hj hq hr he hc
  obtain ⟨h2,hv,hg⟩:=markLoad_spec (I:=I) h1 ha (by lia)
  obtain ⟨h3,hw,hh⟩:=write h2 (by decide) (by decide:256≤6052)
    ((hg _ (by decide)).trans ha) (Nat.le_trans (Bounds.step hlo) (Nat.le_add_right _ _)) (by lia)
  simp only [mark,Op.ir,semXIR_seq]
  rw [show ∀ (t:St),(semXIR I (XIR.store 5312 6052) t).M=storeM t.M 5312 6052 from fun _ => rfl]
  refine ⟨h3,?_,?_⟩
  · intro i k hk
    have hli:=ptr_lo i.val
    rw [lane_rd,marked]
    by_cases hx:ptr i.val+k/2=ptr q.val+41+j/2
    · have hie:i=q:=by apply Fin.ext;unfold ptr at hx;lia
      subst i
      have hp:k=82+j↔k%2=j%2:=by lia
      rw [ite_eq_left rfl,hx,hw,hv,hb',hf _ (by lia) (by lia),← hx,
        show ∀ x y,read k (x ^^^ y)=read k x ^^^ read k y from fun _ _ => half_xor ..,
        eval32_xor,half_high' (by decide),← lane_rd,hb _ _ hk,map_add]
      split
      · rw [one32,ite_eq_left (by lia),map_one]
      · rw [eval32_zero,ite_eq_right (by lia),map_zero]
    · rw [hh _ (Nat.le_trans (by decide) (Bounds.step hli)) hx,hg _ (Bounds.above (Bounds.step hli)),hf _ (Bounds.above (Bounds.step hli)) (Bounds.above (Bounds.step hli)),← lane_rd,hb _ _ hk]
      split
      · next he => subst i;rw [ite_eq_right (by lia),add_zero]
      · rfl
  · intro i hi hn hm hl hd
    unfold finish at hd
    rw [hh _ hi (by unfold ptr;lia),hg _ hl,hf _ hn hm]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyMark
section SourceV15RestoreTinyNormalize
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {B:Block} {σ:Order} {p q:Idx}
def initInv:Op := .block [.op .xor 6072 6316 3015,.const 6056 30]
def endInv:List Prim:=[.op .xor 6061 6315 3015,.const 6063 0,.const 6073 96]
def invert:Op := .seq initInv (.seq (Power.loop 6316 203) (.block (Power.mul 6072 ++ endInv)))
def norm:Op := .seq invert (.repeatK 203 6073 96 Dual.z7)
def untouched (i:Nat):=256≤ i∧i≠6056∧(i<6060∨6073 < i)
theorem initInv_spec (h:Ready s.M) :
    let N:=(semXIR I initInv.ir s).M
    Ready N∧rd N 6072=rd N 6316∧rd N 6056=toWord 30 ∧
      ∀ i,i≠6072→i≠6056→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [initInv,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self];rfl
  · intro i hi hj
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem endInv_spec (h:Ready M) :
    let N:=runPrims endInv M
    Ready N∧rd N 6061=rd M 6315∧rd N 6063=shift 0∧rd N 6073=toWord 96 ∧
      ∀ i,i≠6061→i≠6063→i≠6073→ rd N i=rd M i:=by
  have hs:=h.size
  unfold endInv
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),?_,?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne];rfl
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self];rfl
  · intro i hi hj hk
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem invert_spec (I:Array Word) (h:Ready s.M) :
    let N:=(semXIR I invert.ir s).M
    Ready N∧rd N 6061=rd s.M 6315∧rd N 6063=shift 0∧rd N 6073=toWord 96 ∧
      rd N 6072=inv32 (rd s.M 6316) ∧ ∀ i,untouched i→ rd N i=rd s.M i:=by
  obtain ⟨h1,h0,hn,hf⟩:=initInv_spec (I:=I) h
  obtain ⟨h2,hl,hg⟩:=Power.inverse I 6316 h1 (by unfold Power.safe;decide) (by decide)
    (c:=203) (by decide) (by decide) h0 hn
  obtain ⟨h3,hp,hx,hc,hh⟩:=endInv_spec h2
  have he (t:St):(semXIR I (Op.block (Power.mul 6072 ++ endInv)).ir t).M =
      runPrims endInv (runPrims (Power.mul 6072) t.M):=by simp only [Op.ir,semXIR,runPrims,List.foldl_append]
  rw [invert,Op.ir,semXIR_seq,Op.ir,semXIR_seq]
  rw [he]
  refine ⟨h3,?_,hx,hc,?_,?_⟩
  · rw [hp,hg _ (by decide) (by unfold Power.safe;decide),hf _ (by decide) (by decide)]
  · rw [hh _ (by decide) (by decide) (by decide),hl,hf _ (by decide) (by decide)]
  · intro i hi
    unfold untouched at hi
    rw [hh _ (by lia) (by lia) (by lia),hg _ (hi.1) (by unfold Power.safe;lia),hf _ (by lia) (hi.2.1)]
def scaled (B:Block) (q:Idx) (x:H):Block:=fun i k => if i=q then x * B q k else B i k
attribute [local irreducible] semXIR
theorem norm_spec (I:Array Word) (h:Ready s.M) (hq:rd s.M 6315=toWord (ptr q.val))
    (hw:(rd s.M 6316).toNat < 2^32) {x:H} (hx:eval32 (rd s.M 6316)=embed x)
    (hb:Stored s.M B) :
    let N:=(semXIR I norm.ir s).M
    Ready N∧Stored N (scaled B q x⁻¹) ∧
      ∀ i,untouched i→(i<origin∨finish≤ i)→ rd N i=rd s.M i:=by
  obtain ⟨h1,hp,hj,hn,hz,hf⟩:=invert_spec I h
  obtain ⟨hk,he⟩:=inv_correct hw
  rw [← hz] at he hk
  rw [hx,← map_inv₀] at he
  have ht:=hb.move (N:=(semXIR I invert.ir s).M) fun i hi _ =>
    hf i (by unfold untouched;unfold origin at hi;lia)
  obtain ⟨h2,hy⟩:=scale I h1 (c:=203) (k:=96) (by decide) (by decide) le_rfl (by decide) hn
    (ptr_room q) (hp.trans hq) hj hk
  rw [norm,Op.ir,semXIR_seq]
  refine ⟨h2,?_,?_⟩
  · intro i
    by_cases hi:i=q
    · subst i
      simpa only [Active,scaled,ite_true] using held_scale hy (ht q) he
    · simpa only [Active,scaled,ite_eq_right hi] using hy.preserve hi (ht i)
  · intro i hi hd
    unfold finish at hd
    exact (hy.frame i (by unfold away;unfold untouched at hi;lia)
      (by unfold outside ptr;lia)).trans (hf _ hi)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyNormalize
section SourceV15RestoreTinyPass
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {B:Block} {σ:Order} {p q:Idx}
def passOp:Op := .seq mark (.seq norm eraseAll)
theorem shift76 (j:Nat):shift (76+j)=shift j:=by
  unfold shift;rw [show (76+j)%2=j%2 by omega]
theorem next_eq (h:c≤16096) (B:Block) (t:Fin c) :
    let q:=Fin.castLE h t
    elide q (76+t.val) (scaled (marked B q t.val) q (B q (76+t.val))⁻¹)=next h B t:=by
  funext i k
  by_cases hi:i=Fin.castLE h t
  · subst i; simp [elide,scaled,marked,next,gain]
  · simp [elide,scaled,marked,next,gain,hi,mul_assoc]
structure Common (M:Mem) (j:Nat):Prop where
  addr:rd M 6315=toWord (ptr j)
  shift:rd M 6043=Tiny.shift j
  col:rd M 6045=toWord ((76+j)/2)
  iter:rd M 6313=toWord j
  width:rd M 6116=toWord 48
  val41:rd M 5241=toWord 41
  count:rd M 6309=toWord 16096
  start:rd M 6311=toWord origin
theorem Common.move (h:Common M j) (hf : ∀ i,outer i→ rd N i=rd M i):Common N j:=by
  constructor <;> (rw [hf _ (by unfold outer heldFrame origin idbase;decide)])
  · exact h.addr
  · exact h.shift
  · exact h.col
  · exact h.iter
  · exact h.width
  · exact h.val41
  · exact h.count
  · exact h.start
attribute [local irreducible] semXIR
theorem pass_spec (I:Array Word) (h:Ready s.M) (hc:c≤6) {t:Fin c}
    (he:c≤16096) (hr:Common s.M t.val) (hb:Stored s.M B)
    (hw:(rd s.M 6316).toNat < 2^32)
    (hx:eval32 (rd s.M 6316)=embed (B (Fin.castLE he t) (76+t.val))) :
    let N:=(semXIR I passOp.ir s).M
    Ready N∧Stored N (next he B t) ∧
      ∀ i,(outer i∨idbase≤ i∧i < idend)→ rd N i=rd s.M i:=by
  let q:=Fin.castLE he t
  obtain ⟨h1,hb1,hf1⟩:=mark_spec I h (t.isLt.trans_le hc) (q:=q) hr.addr hr.shift hr.iter hr.val41 hb
  have hg1 (i) (hi:outer i) :=
    hf1 i hi.1.1 hi.2.2.2.1 hi.2.2.2.2.1 (by unfold outer at hi;lia) hi.1.2.1
  have hr1:=hr.move hg1
  have hv:=hf1 6316 (by decide) (by decide) (by decide) (by decide) (by left;unfold origin;decide)
  rw [← hv] at hw hx
  obtain ⟨h2,hb2,hf2⟩:=norm_spec I h1 (q:=q) hr1.addr hw hx hb1
  have hg2 (i) (hi:outer i) :=
    hf2 i (by unfold outer heldFrame at hi; unfold untouched;lia) hi.1.2.1
  have hr2:=hr1.move hg2
  obtain ⟨h3,hb3,hf3⟩:=erase_spec I h2 (q:=q) (j:=76+t.val) (by lia)
    hr2.addr hr2.col (by rw [shift76];exact hr2.shift) hr2.width hr2.count hr2.start hb2
  rw [passOp,Op.ir,semXIR_seq,Op.ir,semXIR_seq]
  refine ⟨h3,?_,?_⟩
  · rw [← next_eq];exact hb3
  · intro i hi
    rcases hi with hi|hi
    · have hk:keep i:=⟨by unfold outer heldFrame at hi;unfold spare;lia,hi.1.2.1⟩
      exact (hf3 _ hk).trans ((hg2 i hi).trans (hg1 i hi))
    · unfold idbase at hi
      have hk:i < origin∨finish≤ i:=by right;unfold finish origin;exact Nat.le_trans (by decide) hi.1
      exact (hf3 _ ⟨by unfold spare;lia,hk⟩).trans
        ((hf2 _ (by unfold untouched;lia) hk).trans (hf1 _ (Nat.le_trans (by decide) hi.1) (Bounds.above hi.1) (Bounds.above hi.1) (Bounds.above hi.1) hk))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyPass
section SourceV15RestoreTinyPivot
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
open Quad
variable {B A:Block} {σ:Order} {p q:Idx} {t:Fin c} {he:c≤16096}
variable {W:Eliminate.Matrix H c 16096}
def advancePivot:Op := .block [.op .add 6315 6315 6116,.op .add 6313 6313 3006,.op .sub 6314 6314 3006]
def stable (i:Nat):=outer i∧(i < 6313∨6315 < i)
theorem z11_eq (I:Array Word) (s:St) :
    semXIR I Dual.z11.ir s=semXIR I advancePivot.ir (semXIR I passOp.ir (semXIR I exchange.ir s)):=by
  simp only [Dual.z11,exchange,initSwap,setSwap,Swap.swapPair,passOp,mark,markLoad,norm,invert,eraseAll,
    advancePivot,Op.ir,semXIR_seq]
  rfl
theorem sub_toWord {a b:Nat} (h:b≤a):toWord a - toWord b=toWord (a-b):=by
  have e:toWord a=toWord (a-b) + toWord b:=by rw [toWord_add,Nat.sub_add_cancel h]
  rw [e,BitVec.add_sub_cancel]
theorem advancePivot_spec (I:Array Word) (h:Ready s.M) (hr:Common s.M j)
    (hl:j < c) (hf:rd s.M 6314=toWord (c-j)) :
    let N:=(semXIR I advancePivot.ir s).M
    Ready N∧rd N 6315=toWord (ptr (j+1))∧rd N 6313=toWord (j+1) ∧
      rd N 6314=toWord (c-(j+1)) ∧ ∀ i,(i < 6313∨6315 < i)→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [advancePivot,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),?_,?_,?_,?_⟩
  · simp (disch:=first | decide | (refine Nat.lt_of_lt_of_le ?_ hs;decide)) only [runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne,rd_set_self,hr.addr,hr.width,XOp.eval,toWord_add,ptr,add_mul,one_mul,Nat.add_assoc]
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hr.iter,h.one]
    exact toWord_add _ 1
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hf,h.one]
    exact (sub_toWord (by lia:1≤c-j)).trans (by rw [Nat.sub_sub])
  · intro i hi;simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
structure Chosen (M:Mem) (B:Block) (j:Nat) (p:Idx):Prop where
  loc:rd M 5121=toWord (ptr p.val)
  id:rd M 5320=toWord (idbase+p.val)
  half:(rd M 5321).toNat < 2^32
  val:eval32 (rd M 5321)=embed (B p (76+j))
theorem Chosen.move (hc:Chosen M B j p)
    (hf : ∀ i,(i=5121∨i=5320∨i=5321)→ rd N i=rd M i):Chosen N B j p:=by
  constructor
  · rw [hf _ (by decide)];exact hc.loc
  · rw [hf _ (by decide)];exact hc.id
  · rw [hf _ (by decide)];exact hc.half
  · rw [hf _ (by decide)];exact hc.val
structure Running (M:Mem) (he:c≤16096) (W:Eliminate.Matrix H c 16096)
    (A:Block) (j:Nat) (B:Block) (σ:Order):Prop where
  count:rd M 6314=toWord (c-j)
  addr:rd M 6315=toWord (ptr j)
  iter:rd M 6313=toWord j
  hold:Stored M B
  labels:Labelled M σ
  valid:Valid he W A j σ B
attribute [local irreducible] semXIR
theorem pivot_spec (I:Array Word) (h:Ready s.M) (hc:c≤6) (hr:Common s.M t.val)
    (hu:Running s.M he W A t.val B σ)
    (hi:rd s.M 5302=toWord (idbase + t.val)) (hg:Chosen s.M B t.val p)
    (hp:Chooses σ B t.val p) :
    let N:=(semXIR I Dual.z11.ir s).M
    Ready N∧Running N he W A (t.val+1) (next he (fun i => B (swap he t p i)) t)
      ((swap he t p).trans σ) ∧ ∀ i,stable i→ rd N i=rd s.M i:=by
  let q:=Fin.castLE he t
  obtain ⟨h1,hb1,hl1,hx,hf1⟩:=exchange_spec I h hu.hold hu.labels (q:=q) hi hg.id hg.loc hu.addr hr.width
  have hr1:=hr.move hf1
  obtain ⟨h2,hb2,hf2⟩:=pass_spec I h1 hc he hr1 hb1
    (by rw [hx];exact hg.half) (by rw [hx,Equiv.swap_apply_left];exact hg.val)
  have hr2:=hr1.move fun i hi => hf2 i (.inl hi)
  have hn:=hu.count
  rw [← hf1 _ (by unfold outer heldFrame origin idbase;decide),← hf2 _ (.inl
    (by unfold outer heldFrame origin idbase;decide))] at hn
  obtain ⟨h3,ha,hj,hc',hf3⟩:=advancePivot_spec I h2 hr2 t.isLt hn
  rw [z11_eq]
  refine ⟨h3,⟨hc',ha,hj,?_,?_,hu.valid.pivot hc hp⟩,?_⟩
  · exact hb2.move fun i hi _ => hf3 _ (by unfold origin at hi;exact .inr (Nat.lt_of_lt_of_le (by decide) hi))
  · exact (hl1.move fun i hi hj => hf2 _ (.inr ⟨hi,hj⟩)).move
      fun i hi _ => hf3 _ (by unfold idbase at hi;exact .inr (Nat.lt_of_lt_of_le (by decide) hi))
  · exact fun i hi => (hf3 _ hi.2).trans ((hf2 _ (.inl hi.1)).trans (hf1 _ hi.1))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyPivot
