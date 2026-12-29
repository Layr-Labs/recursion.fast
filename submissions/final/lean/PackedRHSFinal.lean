import PackedHybridDecoderRectComplete
section SourceV15RestoreTinyChoose
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {B A:Block} {σ:Order} {p q:Idx}
structure Best (M:Mem) (B:Block) (σ:Order) (j k a:Nat):Prop where
  cap:a≤2^32
  id:rd M 5120=toWord a
  min : ∀ i:Idx,j≤ i.val→i.val < k→B i (76+j)≠0→a≤key σ i
  opt:a < 2^32 → ∃ p,Chosen M B j p∧j≤p.val∧p.val < k∧B p (76+j)≠0∧a=key σ p
theorem Best.move (h:Best M B σ j k a)
    (hf : ∀ i,(i=5120∨i=5121∨i=5320∨i=5321)→ rd N i=rd M i) :
    Best N B σ j k a:=by
  refine ⟨h.cap,(hf _ (by decide)).trans h.id,h.min,?_⟩
  intro ha
  obtain ⟨p,hp,hu⟩:=h.opt ha
  exact ⟨p,hp.move (fun i hi => hf _ (.inr hi)),hu⟩
theorem Best.skip (h:Best M B σ j p.val a) (hg:B p (76+j)=0∨a≤key σ p) :
    Best M B σ j (p.val+1) a:=by
  refine ⟨h.cap,h.id,?_,?_⟩
  · intro i hi he hn
    by_cases hl:i.val < p.val
    · exact h.min i hi hl hn
    have hi':i=p:=Fin.ext (by lia)
    subst i
    exact hg.resolve_left hn
  · intro ha
    obtain ⟨q,hq,hu,hv,hx,hh⟩:=h.opt ha
    exact ⟨q,hq,hu,Nat.lt_of_lt_of_le hv (Nat.le_add_right _ _),hx,hh⟩
theorem Best.take (h:Best M B σ j p.val a) (hp:j≤p.val) (hx:B p (76+j)≠0)
    (hl:key σ p < a) (hc:Chosen N B j p) (hd:rd N 5120=toWord (key σ p)) :
    Best N B σ j (p.val+1) (key σ p):=by
  refine ⟨(key_lt ..).le,hd,?_,fun _ => ⟨p,hc,hp,Nat.lt_succ_self _,hx,rfl⟩⟩
  intro i hi he hn
  by_cases hu:i.val < p.val
  · exact hl.le.trans (h.min i hi hu hn)
  rw [show i=p from Fin.ext (by lia)]
theorem Best.finish (h:Best M B σ j 16096 a) (hex : ∃ i:Idx,j≤ i.val∧B i (76+j)≠0) :
    ∃ p,Chosen M B j p∧Chooses σ B j p:=by
  obtain ⟨i,hi,hx⟩:=hex
  obtain ⟨p,hp,hu,_,hn,he⟩:=h.opt ((h.min i hi i.isLt hx).trans_lt (key_lt ..))
  refine ⟨p,hp,hu,hn,?_⟩
  intro u hj hv
  have hy:=h.min u hj u.isLt hv
  rw [he] at hy
  unfold key at hy
  exact Nat.le_of_add_le_add_left hy
theorem z1_spec (I:Array Word) (h:Ready s.M) :
    let N:=(semXIR I Dual.z1.ir s).M
    Ready N∧rd N 5121=rd s.M 6049∧rd N 5120=rd s.M 5123 ∧
      rd N 5320=rd s.M 5122∧rd N 5321=rd s.M 6316 ∧
      ∀ i,i≠5120→i≠5121→i≠5320→i≠5321→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [Dual.z1,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),?_,?_,?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval];exact BitVec.xor_zero
  · intro i hi hj hk hl
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
def chooseOp:Op := .branch 6316 Dual.z3 Dual.z2
theorem choose_spec (I:Array Word) (h:Ready s.M) (hb:Best s.M B σ j p.val a)
    (hp:j≤p.val) (hl:rd s.M 6049=toWord (ptr p.val))
    (hr:rd s.M 5122=toWord (idbase+p.val))
    (hx:(rd s.M 6316).toNat < 2^32) (hv:eval32 (rd s.M 6316)=embed (B p (76+j)))
    (hd:rd s.M 5123=toWord (key σ p)) (he:rd s.M 5124=0↔a≤key σ p) :
    let N:=(semXIR I chooseOp.ir s).M
    Ready N∧(∃ b,Best N B σ j (p.val+1) b) ∧
      ∀ i,i≠5120→i≠5121→i≠5320→i≠5321→ rd N i=rd s.M i:=by
  have hz:B p (76+j)=0↔rd s.M 6316=0:=by
    rw [← eval32_eq_zero hx,hv,map_eq_zero]
  rw [chooseOp,Op.ir,semXIR]
  split
  · rename_i h0
    rw [empty_eq h]
    exact ⟨h,⟨a,hb.skip (.inl (hz.mpr h0))⟩,fun _ _ _ _ _ => rfl⟩
  · rename_i h0
    rw [Dual.z3,Op.ir,semXIR]
    split
    · rename_i he'
      rw [empty_eq h]
      exact ⟨h,⟨a,hb.skip (.inr (he.mp he'))⟩,fun _ _ _ _ _ => rfl⟩
    · rename_i he'
      obtain ⟨hu,ha,hk,hi,hm,hf⟩:=z1_spec I h
      exact ⟨hu,⟨_,hb.take hp (mt hz.mp h0) (lt_of_not_ge (mt he.mpr he'))
        ⟨ha.trans hl,hi.trans hr,hm.symm ▸ hx,(congrArg eval32 hm).trans hv⟩ (hk.trans hd)⟩,hf⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyChoose
section SourceV15RestoreTinyScan
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {B A:Block} {σ:Order} {p q:Idx}
def scanAdvance:Op := .block [.op .add 5122 5122 3006,.op .add 6049 6049 6116,.op .add 6047 6047 6116]
theorem z4_eq (I:Array Word) (s:St) :
    semXIR I Dual.z4.ir s=semXIR I scanAdvance.ir (semXIR I chooseOp.ir (semXIR I inspect.ir s)):=by
  simp only [Dual.z4,inspect,inspectLoad,inspectId,chooseOp,scanAdvance,Op.ir,semXIR_seq]
structure Cursor (M:Mem) (j k:Nat):Prop where
  loc:rd M 6049=toWord (ptr k)
  addr:rd M 6047=toWord (ptr k + (76+j)/2)
  id:rd M 5122=toWord (idbase+k)
theorem Cursor.move (h:Cursor M j k) (hf : ∀ i,(i=6049∨i=6047∨i=5122) →
    rd N i=rd M i):Cursor N j k :=
  ⟨(hf _ (by decide)).trans h.loc,(hf _ (by decide)).trans h.addr,(hf _ (by decide)).trans h.id⟩
theorem scanAdvance_spec (I:Array Word) (h:Ready s.M) (hc:Cursor s.M j k)
    (hw:rd s.M 6116=toWord 48) :
    let N:=(semXIR I scanAdvance.ir s).M
    Ready N∧Cursor N j (k+1) ∧ ∀ i,i≠6049→i≠6047→i≠5122→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [scanAdvance,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),⟨?_,?_,?_⟩,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only [runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne,rd_set_self,hc.loc,hw,XOp.eval,toWord_add,ptr,add_mul,one_mul,Nat.add_assoc]
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hc.addr,hw,XOp.eval,
       toWord_add,ptr,add_mul,one_mul,Nat.add_assoc]
    rw [Nat.add_comm ((76+j)/2)]
  · simp (disch:=first | decide | (refine Nat.lt_of_lt_of_le ?_ hs;decide)) only [runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne,rd_set_self,hc.id,h.one,XOp.eval]
    exact (toWord_add _ 1).trans (by rw [Nat.add_assoc])
  · intro i hi hj hk
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
def steady (i:Nat):Prop:=256≤ i∧(i < 5120∨5124 < i)∧i≠5320∧i≠5321 ∧
  i≠6047∧i≠6049∧i≠6316
theorem one_row (I:Array Word) (h:Ready s.M) (hb:Stored s.M B) (hl:Labelled s.M σ)
    (hj:j < 6) (hc:Cursor s.M j p.val) (hp:j≤p.val) (hr:rd s.M 6043=shift j)
    (hw:rd s.M 6116=toWord 48) (hg:Best s.M B σ j p.val a) :
    let N:=(semXIR I Dual.z4.ir s).M
    Ready N∧Cursor N j (p.val+1)∧(∃ b,Best N B σ j (p.val+1) b) ∧
      ∀ i,steady i→ rd N i=rd s.M i:=by
  obtain ⟨h1,hx,hd,he,hf⟩:=inspect_spec I h (j:=76+j) (by lia) hc.addr
    ((shift76 j).symm ▸ hr) hc.id hg.id hg.cap hl
  have hm1:=hg.move (N:=(semXIR I inspect.ir s).M)
    fun i hi => hf _ (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide)
  have hc1:=hc.move (N:=(semXIR I inspect.ir s).M)
    fun i hi => hf _ (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide)
  obtain ⟨h2,⟨b,hb'⟩,hg'⟩:=choose_spec I h1 hm1 hp hc1.loc hc1.id
    (by rw [hx];exact half_lt _ _) (by rw [hx];exact hb p _ (by lia)) hd he
  have hc2:=hc1.move (N:=(semXIR I chooseOp.ir (semXIR I inspect.ir s)).M)
    fun i hi => hg' _ (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide)
  obtain ⟨h3,hc3,hh⟩:=scanAdvance_spec I h2 hc2 (by
    rw [hg' _ (by decide) (by decide) (by decide) (by decide),hf _ (by decide) (by decide) (by decide),hw])
  rw [z4_eq]
  refine ⟨h3,hc3,⟨b,hb'.move (fun i hi => hh _ (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide) (by rintro rfl;revert hi;decide))⟩,?_⟩
  intro i hi
  unfold steady at hi
  rw [hh _ (by lia) (hi.2.2.2.2.1) (by lia),hg' _ (by lia) (by lia) (hi.2.2.1) (hi.2.2.2.1),
    hf _ (by lia) (by lia) (by lia)]
structure Scan (M:Mem) (B:Block) (σ:Order) (j n:Nat) (N:Mem):Prop where
  cur:Cursor N j (j+n)
  best : ∃ a,Best N B σ j (j+n) a
  frame : ∀ i,steady i→ rd N i=rd M i
theorem Scan.move (h:Scan M B σ j n N) (he:Pres N R):Scan M B σ j n R:=by
  obtain ⟨a,hb⟩:=h.best
  exact ⟨h.cur.move (fun i hi => he _ (by lia)),⟨a,hb.move fun i hi => he _ (by lia)⟩,
    fun i hi => (he _ hi.1).trans (h.frame _ hi)⟩
def scanned:Op := .repeatK 202 6048 16096 Dual.z4
theorem scan_spec (I:Array Word) (h:Ready s.M) (hb:Stored s.M B) (hl:Labelled s.M σ)
    (hj:j < 6) (hc:Cursor s.M j j) (ha:rd s.M 5120=toWord (2^32))
    (hr:rd s.M 6043=shift j) (hw:rd s.M 6116=toWord 48)
    (hn:rd s.M 6048=toWord (16096-j)) (hex : ∃ i:Idx,j≤ i.val∧B i (76+j)≠0) :
    let N:=(semXIR I scanned.ir s).M
    Ready N∧(∃ p,Chosen N B j p∧Chooses σ B j p) ∧ ∀ i,steady i→ rd N i=rd s.M i:=by
  have h0:Scan s.M B σ j 0 s.M:=⟨hc,⟨2^32,le_rfl,ha,fun _ h h' => by lia,fun h => by lia⟩,
    fun _ _ => rfl⟩
  obtain ⟨hu,⟨_,⟨a,ha'⟩,hf⟩⟩:=run_loop I Dual.z4 (Scan s.M B σ j) h (c:=202) (k:=16096)
    (by decide) (by decide) (by decide) (by lia) (by decide) hn h0
    (fun _ _ _ g e => g.move e) (by
      intro n u hm g hg
      let p:Idx:=⟨j+n,by lia⟩
      obtain ⟨a,ha⟩:=hg.best
      have hb':=hb.move (N:=u.M) (fun i hi _ => hg.frame i (by unfold steady;unfold origin at hi;lia))
      have hl':=hl.move (N:=u.M) (fun i hi _ => hg.frame i (by unfold steady;unfold idbase at hi;lia))
      obtain ⟨hx,hy,hz,hh⟩:=one_row I g hb' hl' hj (p:=p) hg.cur
        (by dsimp [p];exact Nat.le_add_right _ _) ((hg.frame _ (by unfold steady;decide)).trans hr)
        ((hg.frame _ (by unfold steady;decide)).trans hw) ha
      exact ⟨hx,hy,hz,fun i hi => (hh _ hi).trans (hg.frame _ hi)⟩)
  rw [Nat.add_sub_of_le (by lia:j≤16096)] at ha'
  exact ⟨hu,ha'.finish hex,hf⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyScan
section SourceV15RestoreTinySetup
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
def scanInit:Op := .block [.op .shr 6045 6313 3006,.op .add 6045 6045 5238,
  .op .and 6043 6313 3006,.op .shl 6043 6043 5205,.op .xor 6049 6315 3015,
  .op .add 6047 6049 6045,.op .sub 6048 6309 6313,.const 5121 0,.const 5120 4294967296,
  .const 5302 9940500480,.op .add 5302 5302 6313,.op .xor 5122 5302 3015]
def clean (i:Nat):=256≤ i∧(i < 5120∨5124 < i)∧(i < 5302∨5321 < i) ∧
  (i < 6043∨6049 < i)∧i≠6316
def pristine (i:Nat):=stable i∧clean i
structure Inputs (M:Mem):Prop where
  width:rd M 6116=toWord 48
  val38:rd M 5238=toWord 38
  val41:rd M 5241=toWord 41
  count:rd M 6309=toWord 16096
  start:rd M 6311=toWord origin
theorem Inputs.move (h:Inputs M) (hf : ∀ i,pristine i→ rd N i=rd M i):Inputs N:=by
  constructor <;> (rw [hf _ (by unfold pristine stable outer heldFrame clean origin idbase;decide)])
  · exact h.width
  · exact h.val38
  · exact h.val41
  · exact h.count
  · exact h.start
theorem Running.move (h:Running M he W A j B σ) (hf : ∀ i,clean i→ rd N i=rd M i) :
    Running N he W A j B σ :=
  ⟨(hf _ (by unfold clean;decide)).trans h.count,(hf _ (by unfold clean;decide)).trans h.addr,
   (hf _ (by unfold clean;decide)).trans h.iter,
   h.hold.move fun i hi _ => hf _ (by unfold clean;unfold origin at hi;lia),
   h.labels.move fun i hi _ => hf _ (by unfold clean;unfold idbase at hi;lia),h.valid⟩
theorem scanInit_spec (I:Array Word) (h:Ready s.M) (hi:Inputs s.M) (hj:j < 6)
    (hu:Running s.M he W A j B σ) :
    let N:=(semXIR I scanInit.ir s).M
    Ready N∧Cursor N j j∧Common N j∧rd N 5120=toWord (2^32) ∧
      rd N 6048=toWord (16096-j)∧rd N 5302=toWord (idbase+j) ∧
      ∀ i,clean i→ rd N i=rd s.M i:=by
  have hs:=h.size
  let N:=(semXIR I scanInit.ir s).M
  have hf (i:Nat) (h':clean i):rd N i=rd s.M i:=by
    unfold clean at h'
    simp (disch:=omega) only [N,scanInit,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hshift:XOp.shl.eval (XOp.and.eval (toWord j) 1) 5=shift j :=
    (by decide : ∀ j:Fin 6,XOp.shl.eval (XOp.and.eval (toWord j.val) 1) 5=shift j.val) ⟨j,hj⟩
  have hcol:XOp.add.eval (XOp.shr.eval (toWord j) 1) (toWord 38)=toWord ((76+j)/2) :=
    (by decide : ∀ j:Fin 6,XOp.add.eval (XOp.shr.eval (toWord j.val) 1) (toWord 38)
      = toWord ((76+j.val)/2)) ⟨j,hj⟩
  have hv:XOp.xor.eval (toWord (ptr j)) 0=toWord (ptr j):=BitVec.xor_zero
  have hw:XOp.add.eval (toWord idbase) (toWord j)=toWord (idbase+j):=toWord_add _ _
  have ht:XOp.xor.eval (toWord (idbase+j)) 0=toWord (idbase+j):=BitVec.xor_zero
  have he':XOp.sub.eval (toWord 16096) (toWord j)=toWord (16096-j):=sub_toWord (by lia)
  have hr:(9940500480:Word)=toWord idbase:=rfl
  refine ⟨?_,⟨?_,?_,?_⟩,⟨(hf _ (by unfold clean;decide)).trans hu.addr,?_,?_,
    (hf _ (by unfold clean;decide)).trans hu.iter,(hf _ (by unfold clean;decide)).trans hi.width,
    (hf _ (by unfold clean;decide)).trans hi.val41,(hf _ (by unfold clean;decide)).trans hi.count,
    (hf _ (by unfold clean;decide)).trans hi.start⟩,?_,?_,?_,hf⟩
  · simp only [scanInit,Op.ir,semXIR]
    exact h.block (by simp +decide [Prim.dst,frozen])
  all_goals
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [scanInit,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.one,h.zero,
      h.five,hu.iter,hu.addr,hi.val38,hi.count,hcol,hshift,hv,ht,hw,he',hr]
  all_goals first | rfl | exact toWord_add _ _
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinySetup
section SourceV15RestoreTinyPivots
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
def z11Branch:Op := .branch 5121 Dual.z11 Dual.z12
theorem z14_eq (I:Array Word) (s:St) (hc:rd s.M 6314≠0) :
    semXIR I Dual.z14.ir s =
    semXIR I z11Branch.ir (semXIR I scanned.ir (semXIR I scanInit.ir s)):=by
  rw [Dual.z14,Op.ir,semXIR,ite_eq_right hc]
  simp only [Dual.z13,z11Branch,scanned,scanInit,Op.ir,semXIR_seq]
theorem branch_pivot (I:Array Word) (s:St) (hp:rd s.M 5121≠0) :
    semXIR I z11Branch.ir s=semXIR I Dual.z11.ir s:=by
  rw [z11Branch,Op.ir,semXIR,ite_eq_right hp]
theorem posWord (hi:0 < i) (hi':i < 2^64):toWord i≠0:=by
  intro e
  have h:=congrArg BitVec.toNat e
  rw [toNat_toWord hi'] at h
  exact hi.ne' h
def Progress (M:Mem) (he:c≤16096) (W:Eliminate.Matrix H c 16096)
    (A:Block) (j:Nat) (N:Mem):Prop :=
  (∃ B σ,Running N he W A j B σ) ∧ ∀ i,pristine i→ rd N i=rd M i
theorem Progress.move (h:Progress M he W A j N) (hf:Pres N R):Progress M he W A j R:=by
  obtain ⟨⟨B,σ,hu⟩,hi⟩:=h
  exact ⟨⟨B,σ,hu.move fun i h' => hf i h'.1⟩,fun i h' => (hf i h'.2.1).trans (hi i h')⟩
attribute [local irreducible] semXIR
theorem progress_step (I:Array Word) (h:Ready s.M) (hi:Inputs M) (hc:c≤6)
    (hW:Function.Injective W) (hj:j < c) (hg:Progress M he W A j s.M) :
    let N:=(semXIR I Dual.z14.ir s).M
    Ready N∧Progress M he W A (j+1) N:=by
  let t:Fin c:=⟨j,hj⟩
  obtain ⟨⟨B,σ,hu⟩,hf⟩:=hg
  have hx:rd s.M 6314≠0:=by
    rw [hu.count]; exact posWord (by lia) (by lia)
  obtain ⟨h1,hc1,hr,ha,hn,hd,hf1⟩:=scanInit_spec I h (hi.move hf) (Nat.lt_of_lt_of_le hj hc) hu
  have hu1:=hu.move hf1
  obtain ⟨h2,⟨p,hp,hg⟩,hf2⟩:=scan_spec I h1 hu1.hold hu1.labels (Nat.lt_of_lt_of_le hj hc)
    hc1 ha hr.shift hr.width hn (hu.valid.exists_pivot (t:=t) hW)
  have hy:rd (semXIR I scanned.ir (semXIR I scanInit.ir s)).M 5121≠0:=by
    rw [hp.loc]
    exact posWord (by have:=ptr_lo p.val;exact Bounds.below this) (by have:=ptr_hi p;lia)
  have hh (i:Nat) (hi:clean i):=hf2 i (by unfold steady;unfold clean at hi;lia)
  have hu2:=hu1.move hh
  have hr2:Common (semXIR I scanned.ir (semXIR I scanInit.ir s)).M j:=by
    constructor <;> rw [hf2 _ (by unfold steady;decide)]
    · exact hr.addr
    · exact hr.shift
    · exact hr.col
    · exact hr.iter
    · exact hr.width
    · exact hr.val41
    · exact hr.count
    · exact hr.start
  obtain ⟨h3,hu3,hf3⟩:=pivot_spec I h2 hc (t:=t) hr2 hu2
    ((hf2 _ (by unfold steady;decide)).trans hd) hp hg
  rw [z14_eq I s hx,branch_pivot _ _ hy]
  exact ⟨h3,⟨_,_,hu3⟩,fun i hi' => (hf3 _ hi'.1).trans
    ((hh _ hi'.2).trans ((hf1 _ hi'.2).trans (hf _ hi')))⟩
def pivots:Op := .repeatK 201 6314 6 Dual.z14
theorem pivots_spec (I:Array Word) (h:Ready s.M) (hi:Inputs s.M) (hc:c≤6)
    (hW:Function.Injective W) (hu:Running s.M he W A 0 A (Equiv.refl _)) :
    let N:=(semXIR I pivots.ir s).M
    Ready N∧Progress s.M he W A c N :=
  run_loop I Dual.z14 (Progress s.M he W A) h (c:=201) (k:=6) (by decide) (by decide)
    (by decide) hc (by decide) hu.count ⟨⟨_,_,hu⟩,fun _ _ => rfl⟩
    (fun _ _ _ g e => g.move e) (fun _ _ hj g z => progress_step I g hi hc hW hj z)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyPivots
section SourceV15RestoreTinyFinal
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
open Quad
variable {A:Block} {he:c≤16096} {W:Eliminate.Matrix H c 16096}
def seedOp:Op := .block [.const 6313 0,.op .xor 6314 6115 3015,.op .xor 6315 6311 3015]
def tiny:Op := .seq labelsOp (.seq seedOp pivots)
def safe (i:Nat):=pristine i∧i≠5300∧i≠5301
theorem safe_label {i:Nat} (hi:safe i):labelSafe i :=
  ⟨hi.1.2.1,hi.2.1,hi.2.2,hi.1.1.1.1.2.2⟩
theorem safe_seed {i:Nat} (hi:safe i):i < 6313∨6315 < i:=hi.1.1.2
theorem seed_spec (I:Array Word) (h:Ready s.M) (hk:rd s.M 6115=toWord c)
    (ho:rd s.M 6311=toWord origin) :
    let N:=(semXIR I seedOp.ir s).M
    Ready N∧rd N 6313=toWord 0∧rd N 6314=toWord c∧rd N 6315=toWord (ptr 0) ∧
      ∀ i,(i < 6313∨6315 < i)→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [seedOp,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),?_,?_,?_,?_⟩
  · simp (disch:=first | decide | (refine Nat.lt_of_lt_of_le ?_ hs;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne];rfl
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,hk,XOp.eval]
    exact BitVec.xor_zero
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,ho,XOp.eval]
    exact BitVec.xor_zero
  · intro i hi
    simp (disch:=omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem Inputs.safe_move (h:Inputs M) (hf : ∀ i,safe i→ rd N i=rd M i):Inputs N:=by
  constructor <;> (rw [hf _ (by unfold safe pristine stable outer heldFrame clean origin idbase;decide)])
  · exact h.width
  · exact h.val38
  · exact h.val41
  · exact h.count
  · exact h.start
attribute [local irreducible] semXIR
theorem tiny_spec (I:Array Word) (h:Ready s.M) (hi:Inputs s.M)
    (hr:rd s.M 6001=toWord 68096) (hk:rd s.M 6115=toWord c)
    (hc:c≤6) (he:c≤16096) (hW:Function.Injective W) (ha:Stored s.M A)
    (hw : ∀ x i,W x i=action A x i) (hz : ∀ a:Fin c,∀ i,A i (82+a.val)=0) :
    let N:=(semXIR I tiny.ir s).M
    Ready N∧(∃ B σ,Running N he W A c B σ) ∧ ∀ i,safe i→ rd N i=rd s.M i:=by
  obtain ⟨h1,hl1,hf1⟩:=labels_spec I h hr hi.count
  obtain ⟨h2,hj,hn,hp,hf2⟩:=seed_spec I h1
    ((hf1 _ (by unfold labelSafe idbase;decide)).trans hk)
    ((hf1 _ (by unfold labelSafe idbase;decide)).trans hi.start)
  let t:=semXIR I seedOp.ir (semXIR I labelsOp.ir s)
  have hf (i:Nat) (hi:safe i):rd t.M i=rd s.M i :=
    (hf2 i (safe_seed hi)).trans (hf1 i (safe_label hi))
  have hu:Running t.M he W A 0 A (Equiv.refl _):=by
    refine ⟨hn,hp,hj,ha.move ?_,hl1.move ?_,initial he W A hw hz⟩
    · intro i h1 h2
      unfold finish origin at h2;unfold origin at h1
      exact (hf2 _ (.inr (Nat.lt_of_lt_of_le (by decide) h1))).trans (hf1 _ (by unfold labelSafe idbase;omega))
    · intro i hi _
      exact hf2 _ (by unfold idbase at hi;exact .inr (Nat.lt_of_lt_of_le (by decide) hi))
  obtain ⟨h3,hu3,hf3⟩:=pivots_spec I h2 (hi.safe_move hf) hc hW hu
  rw [tiny,Op.ir,semXIR_seq,Op.ir,semXIR_seq]
  exact ⟨h3,hu3,fun i hi => (hf3 i hi.1).trans (hf i hi)⟩
theorem safe_of_high (hi:65536≤ i) (hA:i < origin∨finish≤ i)
    (hB:i < idbase∨idend≤ i):safe i:=by
  unfold safe pristine stable outer heldFrame clean
  omega
theorem safe_of_low (h:256≤ i) (hi:i < 5120):safe i:=by
  unfold safe pristine stable outer heldFrame clean origin idbase
  omega
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyFinal
section SourceOrdinaryKSDualWalk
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
variable {σ:Tiny.Order} {B:Tiny.Block} {f:Tiny.Idx→Cure.Vec}
def slot (i:Tiny.Idx):=ds+12*(68096+i.val)
def Inputs (M:Mem) (σ:Tiny.Order) (B:Tiny.Block) (f:Tiny.Idx→Cure.Vec) (c:Nat) :=
   Tiny.Labelled M σ∧Tiny.Stored M B ∧
   ∀ i:Tiny.Idx,c≤ i.val→Row M (slot (σ i)) (f (σ i))
theorem slot_lo (i:Tiny.Idx):65536≤slot i:=by unfold slot ds;exact Bounds.step (by decide)
theorem slot_hi (i:Tiny.Idx):slot i + 12≤2^34:=by unfold slot ds;lia
theorem Inputs.move (h:Inputs M σ B f c) (hf : ∀ i,65536≤ i→ rd N i=rd M i):Inputs N σ B f c :=
  ⟨h.1.move (fun _ hi _ => hf _ (by unfold Tiny.idbase at hi;exact Nat.le_trans (by decide) hi)),
   h.2.1.move (fun _ hi _ => hf _ (by unfold Tiny.origin at hi;exact Nat.le_trans (by decide) hi)),
   fun i hi => (h.2.2 i hi).move (fun k hk _ => hf _ ((slot_lo _).trans hk))⟩
def advance:=[.load 6052 5300] ++ [inc 5300] ++ strides 5309 6052 5212 5304
def walk:=advance ++ product 6116
def block (i:Nat):=Tiny.ptr i + 41
def SW (i:Nat):=i=5300∨PW i
theorem head_24:flat Dual.z24=walk:=by rfl
theorem sw_small : ∀ k,SW k→small k:=by
  unfold SW PW sites small;intro;lia
theorem advance_spec (h:Good s.M) (hp:rd s.M 5300=toWord addr) (ha:addr<2^34)
    (he:rd s.M addr=toWord n) (hk:rd s.M 5304=toWord ds) :
    let u:=run I advance s
    Shift s.M u.M (fun k => k=5300∨k=6052∨k=5309) ∧
      rd u.M 5300=toWord (addr+1)∧rd u.M 5309=toWord (ds+12*n):=by
  obtain ⟨h1,hv⟩:=get_spec (I:=I) (d:=6052) h (by unfold tmp;decide) hp ha
  obtain ⟨h2,hp'⟩:=inc_spec (I:=I) (d:=5300) h1.ok (by unfold tmp;decide)
    ((h1.frame _ (by decide) (by decide)).trans hp)
  have h12:=h1.merge h2 (Y:=fun k => k=6052∨k=5300) (fun _ h => h)
  obtain ⟨h3,hu⟩:=stride_spec (I:=I) (dst:=5309) (f:=12) (y:=5212)
    h2.ok (by unfold tmp;decide) ((h2.frame _ (by decide) (by decide)).trans (hv.trans he))
    h2.ok.width ((h12.frame _ (by decide) (by decide)).trans hk) (by decide) (by decide)
  rw [advance,append,append]
  exact ⟨h12.merge h3 (by intro;lia),(h3.frame _ (by decide) (by lia)).trans hp',hu⟩
theorem block_read (h:Tiny.Stored M B) (i:Tiny.Idx) (hj:j<6) :
    packedRead M (block i.val) j=B i (82+j):=by
  have he:lane M (block i.val) j=lane M (Tiny.ptr i.val) (82+j):=by
    unfold lane block
    rw [show Tiny.ptr i.val+41+j/2=Tiny.ptr i.val+(82+j)/2 by omega,show (82+j)%2=j%2 by omega]
  apply embed.injective
  rw [← (packed_eq M (block i.val) j).2,he,h i _ (by omega)]
theorem walk_spec (h:Regs s.M) (hi:Inputs s.M σ B f c) (h0:c≤ i) (h1:i<16096)
    (h2:j<6) (ha:rd s.M 5300=toWord (Tiny.idbase+i)) (hg:rd s.M 5304=toWord ds)
    (hu:rd s.M 5308=toWord (block i+j/2)) (hs:rd s.M 5314=Tiny.shift j)
    (hc:Acc s.M p) :
    let u:=step I Dual.z24 s
    let z:Tiny.Idx:=⟨i,h1⟩
    Shift s.M u.M SW∧rd u.M 5300=toWord (Tiny.idbase+(i+1)) ∧
      rd u.M 5308=toWord (block (i+1)+j/2) ∧
      Acc u.M (fun k => p k + f (σ z) k * B z (82+j)):=by
  let z:Tiny.Idx:=⟨i,h1⟩
  obtain ⟨hf,hp,hv⟩:=advance_spec (I:=I) h.toGood ha (by unfold Tiny.idbase;lia) (hi.1 z) hg
  have hlo : ∀ k,(k=5300∨k=6052∨k=5309)→small k:=by unfold small;intro;lia
  have h':=regs h hf hlo
  have hi':=hi.move (N:=_) (high hf.frame hlo)
  obtain ⟨ho,hm,_,hr⟩:=term_spec (I:=I) h' (a:=6116) (c:=48)
     (by decide) (by decide) h'.stride (by unfold block Tiny.ptr Tiny.origin;lia)
     ((hf.frame _ (by decide) (by decide)).trans hu) ((hf.frame _ (by decide) (by decide)).trans hs)
     hv (slot_lo (σ z)) (slot_hi (σ z)) (hi'.2.2 z h0)
     (acc_keep hc (fun _ _ _ => hf.frame _ (by lia) (by lia)))
  rw [show block i+48=block (i+1) by unfold block Tiny.ptr;lia] at hm
  rw [block_read hi'.2.1 z h2] at hr
  rw [step_run,head_24,walk,append]
  refine ⟨hf.merge ho (by unfold SW PW sites;intro;lia),?_,hm,hr⟩
  rw [ho.frame 5300 (by decide) (by unfold PW sites;decide),hp,Nat.add_assoc]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualWalk
section SourceOrdinaryKSDualWalkLoop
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
variable {σ:Tiny.Order} {B:Tiny.Block} {f:Tiny.Idx→Cure.Vec}
def weight (B:Tiny.Block) (σ:Tiny.Order) (f:Tiny.Idx→Cure.Vec) (j i:Nat) (k:Axis) :=
  if hi:i<16096 then f (σ ⟨i,hi⟩) k * B ⟨i,hi⟩ (82+j) else 0
def heldValue (B:Tiny.Block) (σ:Tiny.Order) (f:Tiny.Idx→Cure.Vec) (c j:Nat) (k:Axis) :=
  ∑ t:Tiny.Idx,if c≤t.val then f (σ t) k * B t (82+j) else 0
theorem held_sum (B:Tiny.Block) (σ:Tiny.Order) (f:Tiny.Idx→Cure.Vec)
    (hc:c≤16096) (j:Nat) (k:Axis) :
    heldValue B σ f c j k = ∑ i∈Finset.range (16096-c),weight B σ f j (c+i) k:=by
  let g:=fun i => if c≤ i then weight B σ f j i k else 0
  have he:heldValue B σ f c j k = ∑ i:Fin 16096,g i.val:=by
    unfold heldValue
    apply Finset.sum_congr rfl
    intro i _
    simp only [g,weight,dite_eq_left i.isLt,Fin.eta]
  have h1:=Finset.sum_range_add g c (16096-c)
  rw [Nat.add_sub_of_le hc] at h1
  have hz : ∑ i∈Finset.range c,g i=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (not_le.mpr (Finset.mem_range.mp hi))
  rw [he,Fin.sum_univ_eq_sum_range g,h1,hz,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  exact ite_eq_left (Nat.le_add_right _ _)
theorem walk_loop (h:Regs s.M) (hi:Inputs s.M σ B f c) (hc:c≤6) (hj:j<6)
    (ha:rd s.M 5300=toWord (Tiny.idbase+c)) (hg:rd s.M 5304=toWord ds)
    (hu:rd s.M 5308=toWord (block c+j/2)) (hs:rd s.M 5314=Tiny.shift j)
    (hz:Acc s.M 0) (hn:rd s.M 5321=toWord (16096-c)) :
    let u:=step I (.repeatK 202 5321 16096 Dual.z24) s
    Shift s.M u.M SW∧Acc u.M (heldValue B σ f c j):=by
  let R:=fun n M => rd M 5300=toWord (Tiny.idbase+(c+n)) ∧
    rd M 5308=toWord (block (c+n)+j/2) ∧
    Acc M (fun k => ∑ i∈Finset.range n,weight B σ f j (c+i) k)
  have h0:R 0 s.M:=by
    refine ⟨ha,hu,?_⟩
    simp only [Finset.range_zero,Finset.sum_empty]
    exact hz
  have hmv (i:Nat) (M N:Mem) (hr:R i M) (hf:Tiny.Pres M N):R i N :=
    ⟨(hf _ (by decide)).trans hr.1,(hf _ (by decide)).trans hr.2.1,
     acc_keep hr.2.2 (fun _ _ _ => hf _ (by lia))⟩
  obtain ⟨hh,_,_,hr⟩:=collect (I:=I) (c:=202) (W:=SW) h (by decide) (by decide)
    (by decide) (Nat.sub_le 16096 c) (by decide) hn
    (by unfold SW PW sites constReg protectedReg; intro;omega)
    Dual.z24 R h0 hmv (by
      rintro n u hn hu hf ⟨hp,hm,hv⟩
      have hk:c+n<16096:=by lia
      obtain ⟨ho,hp',hm',hv'⟩:=walk_spec (I:=I) hu (hi.move (high hf sw_small)) (Nat.le_add_right _ _)
        hk hj hp ((hf 5304 (by decide) (by unfold SW PW sites;decide)).trans hg) hm
        ((hf 5314 (by decide) (by unfold SW PW sites;decide)).trans hs) hv
      refine ⟨ho,?_,?_,?_⟩
      · rw [← Nat.add_assoc c,hp']
      · rw [← Nat.add_assoc c,hm']
      simpa only [Finset.sum_range_succ,show weight B σ f j (c+n) =
          (fun k => f (σ ⟨c+n,hk⟩) k * B ⟨c+n,hk⟩ (82+j)) by
          funext k;rw [weight,dite_eq_left hk]] using hv')
  refine ⟨hh,fun k => ?_⟩
  rw [held_sum B σ f (Nat.le_trans hc (by decide))]
  exact hr k
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualWalkLoop
section SourceOrdinaryKSDualFill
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
variable {σ:Tiny.Order} {B:Tiny.Block} {f:Tiny.Idx→Cure.Vec}
def arm:=[const 5300 Tiny.idbase] ++ [plus 5300 5300 6115] ++ strides 5308 6115 6116 6311 ++
   [plus 5308 5308 5241]
def index:=[op .shr 5311 5303 3006] ++ [plus 5308 5308 5311] ++
   [op .and 5314 5303 3006] ++ [op .shl 5314 5314 5205] ++ [op .sub 5321 6309 6115]
def BW (k:Nat):=k=5308∨k=5311∨k=5314∨k=5321
def HW (k:Nat):=SW k∨BW k
theorem hw_small : ∀ i,HW i→small i:=by
  unfold HW SW PW sites BW small;intro;lia
theorem arm_spec (h:Regs s.M) (hn:rd s.M 6115=toWord c)
    (ho:rd s.M 6311=toWord Tiny.origin) (hv:rd s.M 5241=toWord 41) :
    let u:=run I arm s
    Shift s.M u.M (fun k => k=5300∨k=5308) ∧
    rd u.M 5300=toWord (Tiny.idbase+c)∧rd u.M 5308=toWord (block c):=by
  obtain ⟨h1,he⟩:=set_spec (I:=I) (d:=5300) (n:=Tiny.idbase) h.toGood (by unfold tmp;decide)
  obtain ⟨h2,hp⟩:=plus_spec (I:=I) (d:=5300) h1.ok (by unfold tmp;decide) he
      ((h1.frame _ (by decide) (by decide)).trans hn)
  have h12:=h1.merge h2 (Y:=fun k => k=5300) (fun _ h => h.elim id id)
  obtain ⟨h3,hk⟩:=stride_spec (I:=I) (dst:=5308) (f:=48) (y:=6116) h2.ok (by unfold tmp;decide)
      ((h12.frame _ (by decide) (by decide)).trans hn) h2.ok.stride
      ((h12.frame _ (by decide) (by decide)).trans ho) (by decide) (by decide)
  have h13:=h12.merge h3 (Y:=fun k => k=5300∨k=5308) (fun _ h => h)
  obtain ⟨h4,hm⟩:=plus_spec (I:=I) (d:=5308) h3.ok (by unfold tmp;decide) hk
      ((h13.frame _ (by decide) (by decide)).trans hv)
  rw [arm,append,append,append]
  refine ⟨h13.merge h4 (by rintro _ (h|rfl);exact h;decide),?_,?_⟩
  · rw [h4.frame 5300 (by decide) (by decide),h3.frame 5300 (by decide) (by decide),hp]
  rw [hm,block,Tiny.ptr,Nat.mul_comm c 48]
theorem index_spec (h:Regs s.M) (he:rd s.M 5303=toWord j) (hj:j<6)
    (hn:rd s.M 6115=toWord c) (hc:c≤6) (hu:rd s.M 5308=toWord (block c)) :
    let u:=run I index s
    Shift s.M u.M BW∧rd u.M 5308=toWord (block c+j/2)∧rd u.M 5314=Tiny.shift j ∧
      rd u.M 5321=toWord (16096-c):=by
  obtain ⟨h1,ha⟩:=prim_spec (I:=I) (d:=5311) (a:=5303) (b:=3006) .shr h.toGood (by unfold tmp;decide)
  rw [he,h.one,(hbits j (Nat.lt_trans hj (by decide))).1] at ha
  obtain ⟨h2,hb⟩:=plus_spec (I:=I) (d:=5308) h1.ok (by unfold tmp;decide)
     ((h1.frame _ (by decide) (by decide)).trans hu) ha
  have h12:=h1.merge h2 (Y:=fun k => k=5311∨k=5308) (fun _ h => h)
  obtain ⟨h3,he3⟩:=prim_spec (I:=I) (d:=5314) (a:=5303) (b:=3006) .and h2.ok (by unfold tmp;decide)
  obtain ⟨h4,he4⟩:=prim_spec (I:=I) (d:=5314) (a:=5314) (b:=5205) .shl h3.ok (by unfold tmp;decide)
  rw [he3,h3.ok.five,h12.frame 5303 (by decide) (by decide),he,h2.ok.one,(hbits j (Nat.lt_trans hj (by decide))).2] at he4
  have h34:=h3.merge h4 (Y:=fun k => k=5314) (fun _ h => h.elim id id)
  have h14:=h12.merge h34 (Y:=BW) (by unfold BW;intro;lia)
  have h4':=regs h h14 (by unfold BW small; intro;lia)
  obtain ⟨h5,he5⟩:=sub_spec (I:=I) (d:=5321) h4.ok (by unfold tmp;decide) h4'.held
     ((h14.frame _ (by decide) (by unfold BW;decide)).trans hn) (by decide) (Nat.le_trans hc (by decide))
  rw [index,append,append,append,append]
  refine ⟨h14.merge h5 (by unfold BW;rintro _ (h|rfl);exact h;decide),?_,?_,he5⟩
  · rw [h5.frame 5308 (by decide) (by decide),h34.frame 5308 (by decide) (by decide),hb]
  rw [h5.frame 5314 (by decide) (by decide),he4]
def fill:=arm ++ index ++ erase ++ [.repeatK 202 5321 16096 Dual.z24]
theorem fill_spec (h:Regs s.M) (hi:Inputs s.M σ B f c) (hc:c≤6) (hj:j<6)
    (he:rd s.M 5303=toWord j) (hg:rd s.M 5304=toWord ds)
    (hn:rd s.M 6115=toWord c) (ho:rd s.M 6311=toWord Tiny.origin)
    (hv:rd s.M 5241=toWord 41) :
    let u:=run I fill s
    Shift s.M u.M HW∧Acc u.M (heldValue B σ f c j):=by
  obtain ⟨h1,hp,hu⟩:=arm_spec (I:=I) h hn ho hv
  obtain ⟨h2,hm,hs,ht⟩:=index_spec (I:=I) (regs h h1 (by unfold small;intro;lia))
    ((h1.frame _ (by decide) (by decide)).trans he) hj
    ((h1.frame _ (by decide) (by decide)).trans hn) hc hu
  obtain ⟨h3,hz⟩:=erase_spec (I:=I) h2.ok
  have h23:=h2.merge h3 (Y:=fun k => BW k∨clearSet 12 k) (fun _ h => h)
  have h13:=h1.merge h23 (Y:=HW) (by unfold HW SW BW PW sites clearSet;intro;lia)
  obtain ⟨h4,hw⟩:=walk_loop (I:=I) (regs h h13 hw_small)
    (hi.move (high h13.frame hw_small)) hc hj
    ((h23.frame _ (by decide) (by unfold BW clearSet;decide)).trans hp)
    ((h13.frame _ (by decide) (by unfold HW SW BW PW sites;decide)).trans hg)
    ((h3.frame _ (by decide) (by unfold clearSet;decide)).trans hm)
    ((h3.frame _ (by decide) (by unfold clearSet;decide)).trans hs) hz
    ((h3.frame _ (by decide) (by unfold clearSet;decide)).trans ht)
  rw [fill,append,append,append,step_single]
  exact ⟨h13.merge h4 (fun _ h => h.elim id Or.inl),hw⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualFill
section SourceOrdinaryKSDualSend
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
variable {σ:Tiny.Order} {B:Tiny.Block} {f:Tiny.Idx→Cure.Vec}
def dest:=[plus 6052 5303 5302] ++ [.load 6052 6052] ++ strides 5313 6052 5212 5304
def send:=fill ++ dest ++ many (emit false) 12 ++ [inc 5303]
def site (a k:Nat):=small k∨a≤k∧k<a+12
theorem head_25:flat Dual.z25=send:=by rfl
theorem dest_spec (h:Good s.M) (he:rd s.M 5303=toWord j)
    (hb:rd s.M 5302=toWord Tiny.idbase) (hg:rd s.M 5304=toWord ds)
    (hl:Tiny.Labelled s.M σ) (hj:j<16096) :
    let u:=run I dest s
    Shift s.M u.M (fun k => k=6052∨k=5313)∧rd u.M 5313=toWord (slot (σ ⟨j,hj⟩)):=by
  obtain ⟨h1,ha⟩:=plus_spec (I:=I) (d:=6052) h (by unfold tmp;decide) he hb
  rw [Nat.add_comm j] at ha
  obtain ⟨h2,hp⟩:=get_spec (I:=I) (d:=6052) h1.ok (by unfold tmp;decide) ha
    (by unfold Tiny.idbase;omega)
  have h12:=h1.merge h2 (Y:=fun k => k=6052) (fun _ h => h.elim id id)
  have hz:rd s.M (Tiny.idbase+j)=toWord (68096+(σ ⟨j,hj⟩).val):=hl ⟨j,hj⟩
  rw [h1.frame _ (by unfold Tiny.idbase;exact Bounds.step (by decide)) (by unfold Tiny.idbase;exact Bounds.after (by decide)),hz] at hp
  obtain ⟨h3,hv⟩:=stride_spec (I:=I) (dst:=5313) (f:=12) (y:=5212)
    h2.ok (by unfold tmp;decide) hp h2.ok.width
    ((h12.frame _ (by decide) (by decide)).trans hg) (by decide) (by decide)
  rw [dest,append,append]
  exact ⟨h12.merge h3 (fun _ h => h),hv⟩
theorem send_spec (h:Regs s.M) (hi:Inputs s.M σ B f c) (hc:c≤6) (hj:j<c)
    (he:rd s.M 5303=toWord j) (hg:rd s.M 5304=toWord ds)
    (hn:rd s.M 6115=toWord c) (ho:rd s.M 6311=toWord Tiny.origin)
    (hv:rd s.M 5241=toWord 41) (hb:rd s.M 5302=toWord Tiny.idbase) :
    let u:=step I Dual.z25 s
    let a:=slot (σ ⟨j,by lia⟩)
    Shift s.M u.M (site a)∧rd u.M 5303=toWord (j+1) ∧
      rd u.M 5302=toWord Tiny.idbase∧rd u.M 5304=toWord ds ∧
      Row u.M a (heldValue B σ f c j):=by
  let a:=σ ⟨j,by lia⟩
  obtain ⟨h1,hh⟩:=fill_spec (I:=I) h hi hc (Nat.lt_of_lt_of_le hj hc) he hg hn ho hv
  have he':=(h1.frame 5303 (by decide) (by unfold HW SW BW PW sites;decide)).trans he
  obtain ⟨h2,hp⟩:=dest_spec (I:=I) h1.ok he'
    ((h1.frame _ (by decide) (by unfold HW SW BW PW sites;decide)).trans hb)
    ((h1.frame _ (by decide) (by unfold HW SW BW PW sites;decide)).trans hg)
    (hi.move (high h1.frame hw_small)).1 (by lia)
  obtain ⟨h3,_,hr⟩:=emit_all (I:=I) (f:=false) (x:=1) h2.ok
    (acc_keep hh (fun _ _ _ => h2.frame _ (by lia) (by lia))) rfl (slot_lo a) (slot_hi a) hp
  have h23:=h2.merge h3 (Y:=fun k => k=6052∨outputs (slot a) 12 k) (by unfold outputs;intro;lia)
  have h13:=h1.merge h23 (Y:=site (slot a)) (by
    rintro k (hk|hk)
    · exact .inl (hw_small _ hk)
    unfold outputs at hk;unfold site small;lia)
  have hl:=slot_lo a
  obtain ⟨h4,hj'⟩:=inc_spec (I:=I) (d:=5303) h3.ok (by unfold tmp;decide)
    ((h23.frame _ (by decide) (by unfold outputs;lia)).trans he')
  rw [step_run,head_25,send,append,append,append]
  refine ⟨h13.merge h4 (fun _ e => e.elim id (fun h => .inl (by unfold small;lia))),hj',?_,?_,?_⟩
  · rw [h4.frame 5302 (by decide) (by decide),h23.frame 5302 (by decide) (by unfold outputs;lia),
      h1.frame 5302 (by decide) (by unfold HW SW BW PW sites;decide),hb]
  · rw [h4.frame 5304 (by decide) (by decide),h23.frame 5304 (by decide) (by unfold outputs;lia),
      h1.frame 5304 (by decide) (by unfold HW SW BW PW sites;decide),hg]
  simp only [mul_one] at hr
  exact hr.move (fun _ _ _ => h4.frame _ (by lia) (by lia))
def held:=[const 5304 ds] ++ [const 5302 Tiny.idbase] ++ [const 5303 0] ++
  [.repeatK 201 6115 6 Dual.z25]
def changes (σ:Tiny.Order) (n k:Nat):=small k ∨
  ∃ i:Tiny.Idx,i.val<n∧slot (σ i)≤k∧k < slot (σ i)+12
theorem changes_safe : ∀ i,changes σ c i → ¬ constReg i ∧ ¬ protectedReg i:=by
  unfold constReg protectedReg
  rintro k (h|⟨j,_,h,_⟩)
  · unfold small at h;omega
  have:=slot_lo (σ j);omega
theorem separate (σ:Tiny.Order) (a b:Tiny.Idx) (hne:a≠b) :
    slot (σ a)+12≤slot (σ b)∨slot (σ b)+12≤slot (σ a):=by
  have hh:(σ a).val≠(σ b).val:=fun h => hne (σ.injective (Fin.ext h))
  unfold slot;lia
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualSend
section SourceOrdinaryKSDualHeld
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
variable {σ:Tiny.Order} {B:Tiny.Block} {f:Tiny.Idx→Cure.Vec}
theorem not_yet (hf:Keep M N (changes σ c)) (hl:65536≤ i) (hu:i<ds) :
    rd N i=rd M i:=by
  apply hf _ (Nat.le_trans (by decide) hl)
  rintro (h|⟨j,_,h,_⟩)
  · unfold small at h;lia
  unfold slot at h;lia
theorem Inputs.preserve (h:Inputs M σ B f c) (hf:Keep M N (changes σ c)):Inputs N σ B f c:=by
  refine ⟨h.1.move ?_,h.2.1.move ?_,?_⟩
  · intro i hl hu
    exact not_yet hf (by unfold Tiny.idbase at hl;exact Nat.le_trans (by decide) hl)
      (by exact Nat.lt_trans hu (show Tiny.idend < ds by unfold Tiny.idend Tiny.idbase ds;decide))
  · intro i hl hu
    exact not_yet hf (by unfold Tiny.origin at hl;exact Nat.le_trans (by decide) hl)
      (by unfold ds;unfold Tiny.finish Tiny.origin at hu;exact Nat.lt_trans hu (by decide))
  intro i hi
  apply (h.2.2 i hi).move
  intro k hl hu
  have hlo:=slot_lo (σ i)
  apply hf _ (by lia)
  rintro (h|⟨j,hj,he,he'⟩)
  · unfold small at h;lia
  have:=separate σ i j (by intro h;subst j;lia)
  lia
theorem const_change (hf:Keep M N (changes σ c)) (i:Nat) (hl:256≤ i)
    (hu:i < 65536) (hs : ¬small i):rd N i=rd M i:=by
  apply hf i hl
  rintro (h|⟨j,_,h,_⟩)
  · exact hs h
  have:=slot_lo (σ j);lia
theorem held_spec (h:Regs s.M) (hi:Inputs s.M σ B f c) (hc:c≤6)
    (hn:rd s.M 6115=toWord c) (ho:rd s.M 6311=toWord Tiny.origin)
    (hv:rd s.M 5241=toWord 41) :
    let u:=run I held s
    Shift s.M u.M (changes σ c) ∧ ∀ i:Tiny.Idx,i.val<c →
      Row u.M (slot (σ i)) (heldValue B σ f c i.val):=by
  obtain ⟨h1,hg⟩:=set_spec (I:=I) (d:=5304) (n:=ds) h.toGood (by unfold tmp;decide)
  obtain ⟨h2,hb⟩:=set_spec (I:=I) (d:=5302) (n:=Tiny.idbase) h1.ok (by unfold tmp;decide)
  obtain ⟨h3,hz⟩:=set_spec (I:=I) (d:=5303) (n:=0) h2.ok (by unfold tmp;decide)
  have h23:=h2.merge h3 (Y:=fun k => k=5302∨k=5303) (fun _ h => h)
  have h13:=h1.merge h23 (Y:=changes σ c) (by intro i hi; left;unfold small;lia)
  have h3':=h.via h13 (fun _ h => (changes_safe _ h).1)
  let R:=fun j M => rd M 5303=toWord j∧rd M 5302=toWord Tiny.idbase∧rd M 5304=toWord ds ∧
    ∀ i:Tiny.Idx,i.val<j→Row M (slot (σ i)) (heldValue B σ f c i.val)
  have h0:R 0 (run I [const 5303 0] (run I [const 5302 Tiny.idbase] (run I [const 5304 ds] s))).M :=
    ⟨hz,(h3.frame _ (by decide) (by decide)).trans hb,(h23.frame _ (by decide) (by decide)).trans hg,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have hmv (j:Nat) (M N:Mem) (hr:R j M) (hf:Tiny.Pres M N):R j N :=
    ⟨(hf _ (by decide)).trans hr.1,(hf _ (by decide)).trans hr.2.1,
     (hf _ (by decide)).trans hr.2.2.1,fun i hi =>
     (hr.2.2.2 i hi).move (fun _ h _ => hf _ (by have:=slot_lo (σ i);lia))⟩
  have hn':=(const_change h13.frame 6115 (by decide) (by decide) (by unfold small;decide)).trans hn
  obtain ⟨hh,_,_,_,hr⟩:=collect (I:=I) (c:=201) (W:=changes σ c) h3' (by decide) (by decide)
    (by decide) hc (by decide) hn' changes_safe Dual.z25 R h0 hmv (by
      rintro j u hj hu hf ⟨he,hb,hg,hprev⟩
      have hk:=h13.frame.add hf
      let z:Tiny.Idx:=⟨j,by lia⟩
      obtain ⟨hs,he',hb',hg',hrow⟩:=send_spec (I:=I) hu (hi.preserve hk) hc hj he hg
        ((const_change hk _ (by decide) (by decide) (by unfold small;decide)).trans hn)
        ((const_change hk _ (by decide) (by decide) (by unfold small;decide)).trans ho)
        ((const_change hk _ (by decide) (by decide) (by unfold small;decide)).trans hv) hb
      refine ⟨⟨hs.ok,hs.frame.simple (fun _ h => h.elim Or.inl (fun h => .inr ⟨z,hj,h⟩))⟩,
          he',hb',hg',?_⟩
      intro i hi
      by_cases hne:i=z
      · subst i;exact hrow
      apply (hprev i (by have:i.val≠j:=fun h => hne (Fin.ext h);lia)).move
      intro k ha hb
      have:=separate σ i z hne
      have hl:=slot_lo (σ i)
      apply hs.frame _ (by lia)
      change ¬site (slot (σ z)) k
      unfold site small;lia)
  rw [held,append,append,append,step_single]
  exact ⟨⟨hh.ok,h13.frame.add hh.frame⟩,hr⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDualHeld
section SourceOrdinaryKSApplyPad
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Polish
open Lvm6.Hybrid.Decoder.Walk.Dense.Fills
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
variable {s t:St} {M N:Mem} {I:Array Word} {b n a c k j i:Nat}
attribute [local irreducible] semXIR entryK
def Usable (i:Nat):=i≠4∧i≠201∧i≠202∧i≠6321∧i≠6326∧i≠6327∧i≠6328
structure Regs (M:Mem) (j:Nat):Prop where
  cursor:rd M 6328=toWord (j)
  mask:rd M 3017=0xffffffff
  offset:rd M 5237=toWord 37
  stride:rd M 6116=toWord 48
  one:rd M 3006=1
  zero:rd M 3015=0
def update (v:Word) (i:Nat):=if i < 37 then v else if i=37 then v &&& 0xffffffff else 0
def row (j:Nat):=j
def first:=Op.seq (.block [.op .add 6326 6328 5237])
  (.seq (.load 6327 6326) (.block [.op .and 6327 6327 3017]))
def second:=Op.seq (.store 6326 6327) (.block [.const 6321 10])
def third:=Op.repeatK 202 6321 10 Solve.z1
def pad3:=Op.seq first (.seq second third)
def spare (i:Nat):=i≠6326∧i≠6327
theorem head (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hj:65536≤j∧j+48≤2^34) (hr:Regs s.M j) :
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
    rw [rd_set_self (Bounds.below hp),ht,toNat_toWord (by unfold row;lia),hpf (by unfold row;lia)]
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
    (hj:65536≤j∧j+48≤2^34) (hr:Regs s.M j) :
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
    exact (rd_storeM hv (v:=6327) ha (by unfold regs row;exact Nat.le_trans (by decide) (Bounds.step hj.1)) (by unfold row;lia)
      (by change _ < x.M.size;unfold row;lia) (by decide) (by decide) he).trans
        (congrArg (fun v => if i=row j+37 then v else rd x.M i) hb)
  have hz {i:Nat} (he:i≠6321):rd z.M i=rd y.M i:=by
    unfold z;rw [semXIR];exact rd_set_ne (Ne.symm he)
  simp only [second,Op.ir,semXIR_seq]
  refine ⟨inv_sem _ (by simp +decide [WF]) (inv_sem _ (by simp +decide [WF]) hv),?_,?_,?_⟩
  · change rd z.M 6321=_
    unfold z;rw [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (Bounds.below hy)];rfl
  · change Pad _ z.M _
    unfold Pad
    rw [hz (by decide),ht _ (by decide),ite_eq_right (by unfold row;lia),ha,
        hz (by decide),ht _ (by decide),ite_eq_right (by unfold row;lia),hf _ (by simp +decide [spare]),
        hz (by decide),ht _ (by decide),ite_eq_right (by unfold row;lia),hf _ (by simp +decide [spare])]
    exact ⟨rfl,hr.zero,hr.one⟩
  · intro i h4 h1 hsp
    change rd z.M i=_
    rw [hz h1,ht i h4,hf i hsp]; split <;> subst_vars <;> rfl
theorem pads (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hj:65536≤j∧j+48≤2^34) (hr:Regs s.M j) :
    let u:=semXIR I pad3.ir s
    Inv u.M∧Regs u.M j ∧
    (∀ i,Usable i→(i < row j∨row j+48≤ i)→ rd u.M i=rd s.M i) ∧
    (∀ i,i < 48→ rd u.M (row j+i)=update (rd s.M (row j+i)) i):=by
  let v:=semXIR I second.ir (semXIR I first.ir s)
  let t:=semXIR I third.ir v
  obtain ⟨hv,hn,hj',hvf⟩:=first_two I hi hs hj hr
  have hmv:2^34≤v.M.size :=
    ((size_sem ..).trans (size_sem ..)).symm ▸ hs
  have hmt:2^34≤t.M.size:=(size_sem ..).symm ▸ hmv
  have hp:=pad I hv hmv (by unfold row;exact Bounds.step hj.1) (by unfold row;lia) hn hj'
  have hmiddle (i:Nat) (h4:i≠4) (hc:i≠202) (h1:i≠6321) (h6:i≠6326)
      (h7:i≠6327) (hd:i < row j+37∨row j+48≤ i):rd t.M i=rd s.M i:=by
    refine (hp.frame i ⟨h4,hc,h6,h1⟩ (by lia)).trans ?_
    rw [hvf i h4 h1 ⟨h6,h7⟩,ite_eq_right (by lia)]
  have hreg:Regs t.M j:=by
    constructor
    all_goals rw [hmiddle _ (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold row;exact .inl (Nat.lt_of_lt_of_le (by decide) (Bounds.step hj.1)))]
    all_goals first | exact hr.cursor | exact hr.one | exact hr.zero | exact hr.offset | exact hr.stride | exact hr.mask
  rw [pad3,Op.ir,semXIR_seq,Op.ir,semXIR_seq]
  refine ⟨hp.inv,hreg,?_,?_⟩
  · intro i ho hd
    obtain ⟨h4,_,hc,h1,h6,h7,h8⟩:=ho
    exact hmiddle i h4 hc h1 h6 h7 (by lia)
  · intro i hk
    have hb:65536≤row j+i:=by unfold row;exact Bounds.step hj.1
    change rd t.M _=_
    unfold update
    split
    · exact hmiddle _ (Bounds.above hb) (Bounds.above hb) (Bounds.above hb) (Bounds.above hb) (Bounds.above hb) (by lia)
    split
    · subst i
      refine (hp.frame _ (by unfold PadOK;lia) (.inl (Nat.lt_succ_self _))).trans ?_
      rw [hvf _ (Bounds.above hb) (Bounds.above hb) (by unfold spare;lia),ite_eq_left rfl]
    · rw [show row j+i=row j+37+1+(i-38) by lia]
      exact hp.data _ (by lia)
end Lvm6.Hybrid.Decoder.Walk.Dense.Polish
end SourceOrdinaryKSApplyPad
section SourceOrdinaryKSApplyBase
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def aux (d:Nat):=6200≤d∧d < 8200∨d=6011
theorem prim_spec (o:XOp) (h:Good s.M) (hd:aux d) :
    let u:=run I [op o d a b] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=o.eval (rd s.M a) (rd s.M b):=by
  have hs:=h.room
  unfold aux at hd
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by omega)
      simp [op,Op.check,Prim.dst,hd']
    · intro i hi hn
      simp (disch:=omega) only [run,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=omega) only [run,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
theorem set_spec (h:Good s.M) (hd:aux d) :
    let u:=run I [const d n] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=toWord n:=by
  have hs:=h.room
  unfold aux at hd
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by omega)
      simp [const,Op.check,Prim.dst,hd']
    · intro i hi hn
      simp (disch:=omega) only [run,const,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=omega) only [run,const,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
theorem plus_spec (h:Good s.M) (hd:aux d) (hx:rd s.M a=toWord n) (hy:rd s.M b=toWord j) :
    let u:=run I [plus d a b] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=toWord (n+j):=by
  obtain ⟨h1,he⟩:=prim_spec (I:=I) (a:=a) (b:=b) .add h hd
  rw [plus]
  refine ⟨h1,?_⟩
  rw [he,hx,hy];exact toWord_add ..
theorem sub_spec (h:Good s.M) (hd:aux d) (hx:rd s.M a=toWord n) (hy:rd s.M b=toWord j)
    (hn:n < 2^64) (hj:j≤n) :
    let u:=run I [op .sub d a b] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=toWord (n-j):=by
  obtain ⟨h1,he⟩:=prim_spec (I:=I) (a:=a) (b:=b) .sub h hd
  refine ⟨h1,?_⟩
  rw [he,hx,hy,sub_toWord hn hj]
theorem copy_spec (h:Good s.M) (hd:aux d) :
    let u:=run I [cp d a] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=rd s.M a:=by
  obtain ⟨hh,he⟩:=prim_spec (I:=I) (a:=a) (b:=3015) .xor h hd
  rw [cp]
  refine ⟨hh,?_⟩
  rw [he,h.zero];exact BitVec.xor_zero
theorem flat_tiny :
   flat Tiny.tiny =
      [const 5300 9940500480,cp 5301 6001,.repeatK 201 6309 16096 Reconstruct.z41,
       const 6313 0,cp 6314 6115,cp 6315 6311,.repeatK 201 6314 6 Reconstruct.z52]:=rfl
theorem flat_one:flat Reconstruct.z1=flat Polish.pad3 ++ [plus 6328 6328 6116]:=rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
end SourceOrdinaryKSApplyBase
section SourceOrdinaryKSApplyFetch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def offset:=[op .shr 6045 6313 3006] ++ [plus 6045 6045 5238] ++ [op .and 6043 6313 3006] ++
  [op .shl 6043 6043 5205] ++ [plus 6047 6328 6045]
def unpack:=[.load 6062 6047] ++ [op .shr 6062 6062 6043] ++ [op .and 6062 6062 3017]
def key (i:Nat):=i=6045∨i=6043∨i=6047
def fetch (i:Nat):=key i∨i=6062
theorem offset_spec (h:Regs s.M) (he:rd s.M 6313=toWord j) (hj:j<6)
    (ha:rd s.M 6328=toWord a) (hv:rd s.M 5238=toWord 38) :
    let u:=run I offset s
    Shift s.M u.M key∧rd u.M 6047=toWord (a+(76+j)/2) ∧
      rd u.M 6043=Tiny.shift (76+j):=by
  obtain ⟨h1,ha1⟩:=Cure.prim_spec (I:=I) (d:=6045) (a:=6313) (b:=3006) .shr h.toGood (by unfold tmp;decide)
  rw [he,h.one,(hbits j (Nat.lt_trans hj (by decide))).1] at ha1
  obtain ⟨h2,hb⟩:=Adjoint.plus_spec (I:=I) (d:=6045) h1.ok (by unfold tmp;decide)
     ha1 ((h1.frame _ (by decide) (by decide)).trans hv)
  have h12:=h1.merge h2 (Y:=fun k => k=6045) (fun _ h => h.elim id id)
  obtain ⟨h3,he3⟩:=Cure.prim_spec (I:=I) (d:=6043) (a:=6313) (b:=3006) .and h2.ok (by unfold tmp;decide)
  obtain ⟨h4,he4⟩:=Cure.prim_spec (I:=I) (d:=6043) (a:=6043) (b:=5205) .shl h3.ok (by unfold tmp;decide)
  rw [he3,h3.ok.five,h12.frame 6313 (by decide) (by decide),he,h2.ok.one,(hbits j (Nat.lt_trans hj (by decide))).2] at he4
  have h34:=h3.merge h4 (Y:=fun k => k=6043) (fun _ h => h.elim id id)
  have h14:=h12.merge h34 (Y:=key) (by unfold key;intro;lia)
  obtain ⟨h5,he5⟩:=Adjoint.plus_spec (I:=I) (d:=6047) h4.ok (by unfold tmp;decide)
     ((h14.frame _ (by decide) (by unfold key;decide)).trans ha)
     ((h34.frame _ (by decide) (by decide)).trans hb)
  rw [offset,append,append,append,append]
  refine ⟨h14.merge h5 (by unfold key;rintro _ (h|rfl);exact h;decide),?_,?_⟩
  · rw [he5,show j/2+38=(76+j)/2 by lia]
  rw [h5.frame 6043 (by decide) (by decide),he4,Tiny.shift76]
theorem fetch_spec (h:Regs s.M) (he:rd s.M 6313=toWord j) (hj:j<6)
    (ha:rd s.M 6328=toWord a) (hv:rd s.M 5238=toWord 38)
    (hl:65536≤a) (hu:a+48≤2^34) :
    let u:=run I (offset++unpack) s
    Shift s.M u.M fetch∧rd u.M 6062=lane s.M a (76+j):=by
  obtain ⟨h1,hp,hb⟩:=offset_spec (I:=I) h he hj ha hv
  obtain ⟨h2,hq⟩:=get_spec (I:=I) (d:=6062) h1.ok (by unfold tmp;decide) hp (by omega)
  obtain ⟨h3,he3⟩:=Cure.prim_spec (I:=I) (d:=6062) (a:=6062) (b:=6043) .shr h2.ok (by unfold tmp;decide)
  obtain ⟨h4,he4⟩:=Cure.prim_spec (I:=I) (d:=6062) (a:=6062) (b:=3017) .and h3.ok (by unfold tmp;decide)
  have h23:=h2.merge h3 (Y:=fun k => k=6062) (fun _ h => h.elim id id)
  have h24:=h23.merge h4 (Y:=fun k => k=6062) (fun _ h => h.elim id id)
  rw [append,unpack,append,append]
  refine ⟨h1.merge h24 (fun _ h => h),?_⟩
  rw [he4,he3,hq,h2.frame 6043 (by decide) (by decide),hb,
      h23.frame 3017 (by decide) (by decide),h1.frame 3017 (by decide) (by unfold key;decide),
      h.mask,h1.frame _ (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold key;omega),Tiny.read_shr]
  rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
end SourceOrdinaryKSApplyFetch
section SourceOrdinaryKSApplyMid
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def seed:=[cp 6060 6315] ++ [cp 6061 6328] ++ [const 6063 0] ++ [const 6073 75]
def kernel:=Op.repeatK 203 6073 75 Dual.z8
def head:=offset ++ unpack ++ seed
def middle:=head ++ [kernel]
def advance:=[plus 6315 6315 6116] ++ [inc 6313] ++ [op .sub 6314 6314 3006]
theorem flat_53:flat Reconstruct.z53=middle ++ advance:=rfl
def core (i:Nat):=key i∨6060≤ i∧i≤6073
def coreRow (a i:Nat):=core i∨a≤ i∧i<a+38
def counters (i:Nat):=6313≤ i∧i≤6315
def rowOps (a i:Nat):=coreRow a i∨counters i
theorem head_spec (h:Regs s.M) (he:rd s.M 6313=toWord j) (hj:j<6)
    (ha:rd s.M 6328=toWord a) (hv:rd s.M 5238=toWord 38)
    (hl:65536≤a) (hu:a+48≤2^34) (hp:rd s.M 6315=toWord (Tiny.ptr j)) :
    let u:=run I head s
    Shift s.M u.M core∧rd u.M 6060=toWord (Tiny.ptr j)∧rd u.M 6061=toWord a ∧
      rd u.M 6062=lane s.M a (76+j)∧rd u.M 6063=Tiny.shift 0∧rd u.M 6073=toWord 75:=by
  obtain ⟨hf,he⟩:=fetch_spec (I:=I) h he hj ha hv hl hu
  obtain ⟨h1,ha1⟩:=Cure.prim_spec (I:=I) (d:=6060) (a:=6315) (b:=3015) .xor hf.ok (by unfold tmp;decide)
  obtain ⟨h2,hb⟩:=Cure.prim_spec (I:=I) (d:=6061) (a:=6328) (b:=3015) .xor h1.ok (by unfold tmp;decide)
  obtain ⟨h3,he3⟩:=Cure.set_spec (I:=I) (d:=6063) (n:=0) h2.ok (by unfold tmp;decide)
  obtain ⟨h4,he4⟩:=Cure.set_spec (I:=I) (d:=6073) (n:=75) h3.ok (by unfold tmp;decide)
  have h34:=h3.merge h4 (Y:=fun k => k=6063∨k=6073) (fun _ h => h)
  have h24:=h2.merge h34 (Y:=fun k => k=6061∨k=6063∨k=6073) (fun _ h => h)
  have h14:=h1.merge h24 (Y:=fun k => k=6060∨k=6061∨k=6063∨k=6073) (fun _ h => h)
  rw [head,append,seed,append,append,append,cp,cp]
  refine ⟨hf.merge h14 (by unfold fetch core key;intro;lia),?_,?_,?_,?_,he4⟩
  · rw [h24.frame 6060 (by decide) (by decide),ha1,hf.ok.zero,
      hf.frame 6315 (by decide) (by unfold fetch key;decide),hp]
    exact BitVec.xor_zero
  · rw [h34.frame 6061 (by decide) (by decide),hb,h1.ok.zero,h1.frame 6328 (by decide) (by decide),
      hf.frame 6328 (by decide) (by unfold fetch key;decide),ha]
    exact BitVec.xor_zero
  · exact (h14.frame _ (by decide) (by decide)).trans he
  rw [h4.frame 6063 (by decide) (by decide),he3];rfl
theorem mid_spec (h:Regs s.M) (he:rd s.M 6313=toWord j) (hj:j<6)
    (ha:rd s.M 6328=toWord a) (hv:rd s.M 5238=toWord 38)
    (hl:solutionBase≤a) (hu:a+48≤2^34) (hp:rd s.M 6315=toWord (Tiny.ptr j)) :
    let u:=run I middle s
    Shift s.M u.M (coreRow a) ∧ ∀ k,k < 75 →
      eval32 (lane u.M a k)=eval32 (lane s.M a k) +
      eval32 (lane s.M a (76+j)) * eval32 (lane s.M (Tiny.ptr j) k):=by
  unfold solutionBase at hl
  obtain ⟨hs,hb,ha',hz,hg,hn⟩:=head_spec (I:=I) h he hj ha hv (Nat.le_trans (by decide) hl) hu hp
  have hr:=h.via hs (by unfold core key constReg;intro;lia)
  have hp':Tiny.room (Tiny.ptr j) 0 75:=by unfold Tiny.room Tiny.ptr Tiny.origin;lia
  obtain ⟨hr',ht⟩:=Tiny.axpy I hr.ready (c:=203) (by decide) (by decide) (k:=75)
    (by decide) (by decide) hn (a:=a) (by unfold Tiny.room;lia) hp'
    (by unfold Tiny.apart Tiny.ptr Tiny.origin;lia) ha' hb hg (by rw [hz];exact Work.half_lt _ _)
  rw [middle,append,step_single,step,kernel]
  refine ⟨h.toGood.extend hr'.inv ((size_sem ..).trans (size_run ..)) ?_ ?_,?_⟩
  · intro i hi hn
    unfold coreRow core key at hn
    exact (ht.frame i (by unfold Tiny.away;lia) (by unfold Tiny.outside;lia)).trans
      (hs.frame _ hi (by unfold core key;lia))
  · unfold coreRow core key protectedReg;intro;omega
  intro k hk
  rw [ht.changed _ (Nat.zero_le _) (hk),Tiny.result,ite_eq_left rfl,hz]
  unfold lane
  rw [hs.frame (a+k/2) (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold core key;lia),
     hs.frame (Tiny.ptr j+k/2) (by unfold Tiny.ptr Tiny.origin;exact Bounds.offset (by decide))
       (by unfold core key Tiny.ptr Tiny.origin;lia)]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
end SourceOrdinaryKSApplyMid
section SourceOrdinaryKSApply53
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
theorem advance_spec (h:Good s.M) (he:rd s.M 6313=toWord j)
    (hp:rd s.M 6315=toWord (Tiny.ptr j))
    (hc:c≤6) (hj:j<c) (hn:rd s.M 6314=toWord (c-j)) :
    let u:=run I advance s
    Shift s.M u.M counters∧rd u.M 6313=toWord (j+1) ∧
      rd u.M 6314=toWord (c-(j+1))∧rd u.M 6315=toWord (Tiny.ptr (j+1)):=by
  obtain ⟨h1,hp⟩:=plus_spec (I:=I) (d:=6315) h (by unfold aux;decide) hp
    (show rd s.M 6116=toWord 48 from h.stride)
  obtain ⟨h2,he⟩:=plus_spec (I:=I) (d:=6313) h1.ok (by unfold aux;decide)
    ((h1.frame _ (by decide) (by decide)).trans he)
    (show rd _ 3006=toWord 1 from h1.ok.one)
  have h12:=h1.merge h2 (Y:=fun i => i=6315∨i=6313) (fun _ h => h)
  obtain ⟨h3,hn⟩:=sub_spec (I:=I) (d:=6314) h2.ok (by unfold aux;decide)
    ((h12.frame _ (by decide) (by decide)).trans hn)
    (show rd _ 3006=toWord 1 from h2.ok.one) (by lia) (by lia)
  rw [advance,append,append,inc]
  refine ⟨h12.merge h3 (by unfold counters;intro;lia),
    (h3.frame _ (by decide) (by decide)).trans he,?_,?_⟩
  · rw [hn,Nat.sub_sub]
  rw [h3.frame 6315 (by decide) (by decide),h2.frame 6315 (by decide) (by decide),hp,
    show Tiny.ptr j+48=Tiny.ptr (j+1) by unfold Tiny.ptr;lia]
def iter (M:Mem) (c j:Nat):=rd M 6313=toWord j∧rd M 6314=toWord (c-j) ∧
  rd M 6315=toWord (Tiny.ptr j)
theorem z53 (h:Regs s.M) (he:iter s.M c j) (hc:c≤6) (hj:j<c)
    (ha:rd s.M 6328=toWord a) (hv:rd s.M 5238=toWord 38)
    (hl:solutionBase≤a) (hu:a+48≤2^34) :
    let u:=step I Reconstruct.z53 s
    Shift s.M u.M (rowOps a)∧iter u.M c (j+1) ∧ ∀ k,k < 75 →
      eval32 (lane u.M a k)=eval32 (lane s.M a k) +
      eval32 (lane s.M a (76+j)) * eval32 (lane s.M (Tiny.ptr j) k):=by
  obtain ⟨h1,hh⟩:=mid_spec (I:=I) h he.1 (Nat.lt_of_lt_of_le hj hc) ha hv hl hu he.2.2
  unfold solutionBase at hl
  obtain ⟨h2,hj',hn',hp'⟩:=advance_spec (I:=I) h1.ok
    ((h1.frame _ (by decide) (by unfold coreRow core key;lia)).trans he.1)
    ((h1.frame _ (by decide) (by unfold coreRow core key;lia)).trans he.2.2) hc hj
    ((h1.frame _ (by decide) (by unfold coreRow core key;lia)).trans he.2.1)
  rw [step_run,flat_53,append]
  refine ⟨h1.merge h2 (fun _ h => h),⟨hj',hn',hp'⟩,?_⟩
  intro k hk
  refine Eq.trans ?_ (hh _ hk)
  unfold lane;rw [h2.frame _ (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold counters;lia)]
def accumulate (M:Mem) (a c k:Nat) :=
  eval32 (lane M a k) + ∑ j∈Finset.range c,
    eval32 (lane M a (76+j)) * eval32 (lane M (Tiny.ptr j) k)
private theorem write_safe {k:Nat} (hw:(6041≤k∧k≤6073)∨6313≤k) :
    ¬constReg k ∧ ¬protectedReg k:=by
  unfold constReg protectedReg
  omega
theorem rowSafe (hl:solutionBase≤a) :
    ∀ i,rowOps a i → ¬constReg i ∧ ¬protectedReg i:=by
  unfold solutionBase at hl
  intro k hk
  apply write_safe
  unfold rowOps coreRow core key counters at hk
  lia
theorem rowRead (hl:solutionBase≤a) (hf:Keep M N (rowOps a))
    (hi:65536≤ i) (hu:i<a∨a+38≤ i):rd N i=rd M i :=
  hf _ (Nat.le_trans (by decide) hi) (by unfold rowOps coreRow core key counters;omega)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
end SourceOrdinaryKSApply53
section SourceOrdinaryKSApplyOne
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def scratch (k:Nat):=k=6321∨k=6326∨k=6327∨k=6328
def region (a n k:Nat):=a≤k∧k < a+48*n
def pads (a n k:Nat):=scratch k∨region a n k
def Padded (M N:Mem) (a:Nat) := ∀ j,j < 96 →
    lane N a j=if j < 75 then lane M a j else 0
theorem padded_lane (h : ∀ i,i < 48→ rd N (a+i)=Polish.update (rd M (a+i)) i) :
    Padded M N a:=by
  intro j hj
  unfold lane
  rw [h _ (by lia)]
  unfold Polish.update
  split
  · rw [ite_eq_left (by lia)]
  split
  · split
    · rw [show j%2=0 by lia]
      simp [BitVec.and_assoc]
    rw [show j%2=1 by lia]
    generalize rd M _=v
    change (v &&& 0xffffffff) >>> (32:Nat) &&& 0xffffffff=0
    rw [BitVec.ushiftRight_and_distrib,show (0xffffffff:Word) >>> (32:Nat)=0 by decide];simp
  rw [ite_eq_right (by lia)];simp
theorem z1 (h:Regs s.M) (ha:65536≤a) (hu:a+48≤2^34) (hp:rd s.M 6328=toWord a)
    (hv:rd s.M 5237=toWord 37) :
    let u:=step I Reconstruct.z1 s
    Shift s.M u.M (pads a 1)∧rd u.M 6328=toWord (a+48)∧Padded s.M u.M a:=by
  obtain ⟨hi,hr,hf,hd⟩:=Polish.pads I h.inv h.room ⟨ha,hu⟩ ⟨hp,h.mask,hv,h.stride,h.one,h.zero⟩
  let u:=semXIR I Polish.pad3.ir s
  have h1:Shift s.M u.M (pads a 1):=by
    apply h.toGood.extend hi (size_sem ..)
    · intro i hi hh
      unfold pads region scratch at hh
      exact hf _ (by unfold Polish.Usable;lia) (by unfold Polish.row;lia)
    unfold protectedReg pads region scratch;intro;omega
  have hr':rd u.M 6328=toWord a:=hr.cursor
  obtain ⟨h2,hp'⟩:=plus_spec (I:=I) (d:=6328) (s:=u) h1.ok (by unfold aux;decide) hr' hr.stride
  rw [step_run,flat_one,append,← flat_eq]
  refine ⟨h1.merge h2 (fun k h => h.elim id (fun e => by subst k;left;unfold scratch;decide)),hp',padded_lane (fun i hi => ?_)⟩
  exact (h2.frame _ (Nat.le_trans (by decide) (Bounds.step ha)) (Bounds.above (Bounds.step ha))).trans (hd i hi)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
end SourceOrdinaryKSApplyOne
section SourceOrdinaryKSApplyPrefix
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def padding:=[cp 6328 6311] ++ [.repeatK 201 6309 16096 Reconstruct.z1]
theorem Padded.move (h:Padded M N a) (hf : ∀ i,a≤ i→i<a+48→ rd O i=rd N i) :
    Padded M O a:=by
  intro j hj
  refine Eq.trans ?_ (h j hj)
  unfold lane;rw [hf _ (Nat.le_add_right _ _) (by lia)]
def padAll:=pads Tiny.origin 16096
theorem pad_safe : ∀ i,padAll i → ¬ constReg i ∧ ¬protectedReg i:=by
  intro k hk
  apply write_safe
  unfold padAll pads scratch region Tiny.origin at hk
  lia
theorem padding_spec (h:Regs s.M) (hv:rd s.M 5237=toWord 37)
    (ho:rd s.M 6311=toWord Tiny.origin) :
    let t:=run I padding s
    Shift s.M t.M padAll ∧ ∀ j,j<16096→Padded s.M t.M (Tiny.ptr j):=by
  obtain ⟨h1,hp⟩:=copy_spec (I:=I) (a:=6311) (d:=6328) h.toGood (by unfold aux;decide)
  have h0:=h.via h1 (by unfold constReg;intro;lia)
  let R:=fun n M => rd M 6328=toWord (Tiny.ptr n) ∧
       (∀ i,i<n→Padded s.M M (Tiny.ptr i)) ∧ ∀ k,Tiny.ptr n≤k→ rd M k=rd s.M k
  obtain ⟨h2,_,hg,_⟩:=collect (I:=I) (W:=padAll) (c:=201) h0 (by decide) (by decide)
    (by decide) (by decide:16096≤16096) (by decide) h0.held pad_safe Reconstruct.z1 R
    ⟨hp.trans ho,(fun i h => (Nat.not_lt_zero _ h).elim),fun k hk => h1.frame k (by unfold Tiny.ptr Tiny.origin at hk;exact Nat.le_trans (by decide) hk) (by unfold Tiny.ptr Tiny.origin at hk;exact Bounds.above hk)⟩ (by
      rintro j M N ⟨hp,he,ht⟩ hf
      exact ⟨(hf _ (by decide)).trans hp,(fun i hi =>
        (he _ hi).move (fun _ ha _ => hf _ (by unfold Tiny.ptr Tiny.origin at ha;lia))),fun k hk => (hf k (by unfold Tiny.ptr Tiny.origin at hk;lia)).trans (ht k hk)⟩) (by
      rintro j u hj hu hf ⟨hp,he,ht⟩
      obtain ⟨hs,hp',hw⟩:=z1 (I:=I) hu (by unfold Tiny.ptr Tiny.origin;exact Bounds.step (by decide))
        (by unfold Tiny.ptr Tiny.origin;lia) hp
        ((hf 5237 (by decide) (by unfold padAll pads scratch region Tiny.origin;decide)).trans
          ((h1.frame _ (by decide) (by decide)).trans hv))
      refine ⟨⟨hs.ok,hs.frame.simple ?_⟩,?_,?_,?_⟩
      · unfold padAll pads region Tiny.ptr scratch;intro;lia
      · rw [hp',show Tiny.ptr (j+1)=Tiny.ptr j+48 by unfold Tiny.ptr;lia]
      swap
      · intro k hk
        unfold Tiny.ptr Tiny.origin at hk
        exact (hs.frame k (by lia) (by unfold pads scratch region Tiny.ptr Tiny.origin;lia)).trans
          (ht k (by unfold Tiny.ptr Tiny.origin;lia))
      intro i hi
      by_cases hi':i=j
      · subst i
        intro z hz
        rw [hw _ hz]
        unfold lane
        rw [ht _ (Nat.le_add_right _ _)]
      apply (he _ (by lia)).move
      intro k hl hh
      unfold Tiny.ptr Tiny.origin at hl hh
      exact hs.frame k (by lia) (by unfold pads scratch region Tiny.ptr Tiny.origin;lia))
  rw [padding,append,step_single]
  exact ⟨h1.merge h2 (fun _ h => h.elim (fun e => by subst_vars;left;unfold scratch;decide) id),hg⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
end SourceOrdinaryKSApplyPrefix
section SourceOrdinaryKSApplyPhase
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def phase:=flat Tiny.seedOp ++ [.repeatK 202 6314 6 Reconstruct.z53]
def tail:=op .sub 6330 6330 3006
theorem flat_54:flat Reconstruct.z54=phase ++ flat Reconstruct.z1 ++ [tail]:=rfl
theorem phase_spec (h:Regs s.M) (hc:c≤6)
    (hn:rd s.M 6115=toWord c) (ho:rd s.M 6311=toWord Tiny.origin)
    (ha:rd s.M 6328=toWord a) (hv:rd s.M 5238=toWord 38)
    (hl:solutionBase≤a) (hu:a+48≤2^34) :
    let u:=run I phase s
    Shift s.M u.M (rowOps a) ∧ ∀ k,k < 75 →
      eval32 (lane u.M a k)=accumulate s.M a c k:=by
  obtain ⟨hi,he,hn',hp,hf⟩:=Tiny.seed_spec I h.ready hn ho
  let s₁:=semXIR I Tiny.seedOp.ir s
  have h1:Shift s.M s₁.M (rowOps a):=by
    apply h.toGood.extend hi.inv (size_sem ..)
    · exact fun i _ hw => hf i (by unfold rowOps counters at hw;lia)
    exact fun _ hp hw => (rowSafe hl _ hw).2 hp
  have h1':=h.via h1 (fun _ hw => (rowSafe hl _ hw).1)
  have ha':65536≤a:=by unfold solutionBase at hl;exact Nat.le_trans (by decide) hl
  let R:=fun j M => iter M c j ∧
    ∀ k,k<75→eval32 (lane M a k)=accumulate s.M a j k
  have hr:R 0 s₁.M:=by
    refine ⟨⟨he,hn',hp⟩,?_⟩
    intro k hk
    simp only [accumulate,Finset.range_zero,Finset.sum_empty,add_zero]
    unfold lane
    exact congrArg (fun x:Word => eval32 (x >>> (32*(k%2)) &&& 0xffffffff))
      (hf (a+k/2) (.inr (Nat.lt_of_lt_of_le (by decide) (Bounds.step ha'))))
  have hmv (j:Nat) (M N:Mem) (hr:R j M) (hg:Tiny.Pres M N):R j N:=by
    refine ⟨⟨(hg _ (by decide)).trans hr.1.1,(hg _ (by decide)).trans hr.1.2.1,
      (hg _ (by decide)).trans hr.1.2.2⟩,?_⟩
    intro k hk
    refine Eq.trans ?_ (hr.2 k hk)
    unfold lane;rw [hg _ (Nat.le_trans (by decide) (Bounds.step ha'))]
  obtain ⟨h2,_,hh⟩:=collect (s:=s₁) (I:=I) (W:=rowOps a) (c:=202) h1' (by decide) (by decide)
    (by decide) hc (by decide) hn' (rowSafe hl) Reconstruct.z53 R hr hmv (by
    rintro j u hj h2 hk ⟨he,hy⟩
    have ht:=h1.frame.add hk
    have hu':=hl
    unfold solutionBase at hu'
    obtain ⟨hs,he',hy'⟩:=z53 (I:=I) h2 he hc hj
      ((ht _ (by decide) (by unfold rowOps coreRow core key counters;lia)).trans ha)
      ((ht _ (by decide) (by unfold rowOps coreRow core key counters;lia)).trans hv) hl hu
    refine ⟨hs,he',?_⟩
    intro k hk
    rw [hy' k hk,hy k hk,accumulate,accumulate,Finset.sum_range_succ,add_assoc]
    unfold lane
    rw [rowRead hl ht (i:=a+(76+j)/2) (Bounds.step ha') (by lia),
      rowRead hl ht (i:=Tiny.ptr j+k/2) (by unfold Tiny.ptr Tiny.origin;exact Bounds.offset (by decide))
        (by unfold Tiny.ptr Tiny.origin;lia)])
  rw [phase,append,← flat_eq,step_single]
  exact ⟨⟨h2.ok,h1.frame.add h2.frame⟩,hh⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
end SourceOrdinaryKSApplyPhase
section SourceOrdinaryKSApply54
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def marks (i:Nat):=core i∨counters i∨scratch i∨i=6330
def area (a n i:Nat):=marks i∨region a n i
theorem area_safe (hl:solutionBase≤a) :
    ∀ i,area a n i → ¬constReg i ∧ ¬protectedReg i:=by
  unfold solutionBase at hl
  intro k hk
  apply write_safe
  unfold area marks region core key counters scratch at hk
  omega
def Done (M N:Mem) (a c:Nat) :=
  (∀ k,k < 75→eval32 (lane N a k)=accumulate M a c k) ∧
  ∀ k,75≤k→k < 96→lane N a k=0
theorem Done.move (h:Done M N a c) (hf : ∀ i,a≤ i→i<a+48→ rd O i=rd N i) :
    Done M O a c:=by
  constructor
  · intro k hk
    refine Eq.trans ?_ (h.1 k hk)
    unfold lane;rw [hf _ (Nat.le_add_right _ _) (by lia)]
  intro k hk he
  refine Eq.trans ?_ (h.2 k hk he)
  unfold lane;rw [hf _ (Nat.le_add_right _ _) (by lia)]
theorem Done.change (h:Done N O a c) (hf : ∀ i,a≤ i→i<a+48→ rd N i=rd M i)
    (hh : ∀ i,Tiny.origin≤ i→i<Tiny.finish→ rd N i=rd M i)
    (hc:c≤6):Done M O a c:=by
  refine ⟨fun k hk => (h.1 k hk).trans ?_,h.2⟩
  unfold accumulate lane
  rw [hf _ (Nat.le_add_right _ _) (by lia)]
  apply congrArg (_+·)
  apply Finset.sum_congr rfl
  intro j hj
  replace hj:=Finset.mem_range.mp hj
  rw [hf _ (Nat.le_add_right _ _) (by lia),hh _ (by unfold Tiny.ptr;lia)
    (by unfold Tiny.ptr Tiny.finish;lia)]
theorem z54 (h:Regs s.M) (hc:c≤6)
    (hn:rd s.M 6115=toWord c) (ho:rd s.M 6311=toWord Tiny.origin)
    (ha:rd s.M 6328=toWord a) (hv:rd s.M 5238=toWord 38)
    (hl:solutionBase≤a) (hu:a+48≤2^34)
    (hz:rd s.M 5237=toWord 37) (hm:rd s.M 6330=toWord n)
    (hnl:0<n) (hnu:n≤65536) :
    let u:=step I Reconstruct.z54 s
    Shift s.M u.M (area a 1)∧rd u.M 6328=toWord (a+48) ∧
      rd u.M 6330=toWord (n-1)∧Done s.M u.M a c:=by
  obtain ⟨h1,hw⟩:=phase_spec (I:=I) h hc hn ho ha hv hl hu
  have h1':=h.via h1 (fun _ hw => (rowSafe hl _ hw).1)
  unfold solutionBase at hl
  obtain ⟨h2,hp,hd⟩:=z1 (I:=I) h1' (Nat.le_trans (by decide) hl) hu
    ((h1.frame _ (by decide) (by unfold rowOps coreRow core key counters;lia)).trans ha)
    ((h1.frame _ (by decide) (by unfold rowOps coreRow core key counters;lia)).trans hz)
  have h12:=h1.merge h2 (Y:=fun k => rowOps a k∨pads a 1 k) (fun _ h => h)
  obtain ⟨h3,hm'⟩:=sub_spec (I:=I) (d:=6330) h2.ok (by unfold aux;decide)
    ((h12.frame _ (by decide) (by unfold rowOps coreRow core key counters pads region scratch;lia)).trans hm)
    (show rd _ 3006=toWord 1 from h2.ok.one) (Nat.lt_of_le_of_lt hnu (by decide)) (hnl)
  rw [step_run,flat_54,append,append,← step_run,tail]
  refine ⟨h12.merge h3 (by unfold area marks rowOps coreRow core key counters pads scratch region;intro;lia),
    (h3.frame _ (by decide) (by decide)).trans hp,hm',?_⟩
  refine Done.move (N:=(step I Reconstruct.z1 (run I phase s)).M) ?_
    (fun i hh _ => h3.frame i (by lia) (by lia))
  constructor
  · intro k hk
    rw [hd _ (Nat.lt_trans hk (by decide)),ite_eq_left hk,hw _ hk]
  intro k hk he
  rw [hd _ he,ite_eq_right (by lia)]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
end SourceOrdinaryKSApply54
section SourceOrdinaryKSApplyRows
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def start:=[cp 6328 6101] ++ [cp 6330 6002]
def runRows:=start ++ [.repeatK 201 6330 65536 Reconstruct.z54]
def stamp:=[const 7999 1] ++ [const 6011 0]
def applySolution:=runRows ++ stamp
def Yptr (j:Nat):=solutionBase+48*j
def footprint:=area solutionBase 65536
theorem ylo:65536≤solutionBase:=by unfold solutionBase;decide
def InvRows (M:Mem) (c j:Nat) (N:Mem) :=
  rd N 6328=toWord (Yptr j)∧rd N 6330=toWord (65536-j) ∧
    (∀ i,i<j→Done M N (Yptr i) c)∧(∀ i,Yptr j≤ i→ rd N i=rd M i)
theorem InvRows.move (h:InvRows M c j N) (hf:Tiny.Pres N O):InvRows M c j O:=by
  have:=ylo
  refine ⟨(hf _ (by decide)).trans h.1,(hf _ (by decide)).trans h.2.1,
    fun i hi => (h.2.2.1 _ hi).move (fun _ hl _ => hf _ (by unfold Yptr at hl;lia)),
    fun i hi => (hf _ (by unfold Yptr at hi;lia)).trans (h.2.2.2 i hi)⟩
theorem start_spec (h:Regs s.M) (ha:rd s.M 6101=toWord solutionBase) :
    let u:=run I start s
    Shift s.M u.M footprint∧InvRows s.M c 0 u.M:=by
  obtain ⟨h1,hp⟩:=copy_spec (I:=I) (a:=6101) (d:=6328) h.toGood (by unfold aux;decide)
  obtain ⟨h2,hn⟩:=copy_spec (I:=I) (a:=6002) (d:=6330) h1.ok (by unfold aux;decide)
  have h12:=h1.merge h2 (Y:=fun i => i=6328∨i=6330) (fun _ h => h)
  rw [start,append]
  refine ⟨⟨h12.ok,h12.frame.simple ?_⟩,?_,?_,fun i hi => (Nat.not_lt_zero _ hi).elim,?_⟩
  · unfold footprint area marks scratch;intro i hi;left;lia
  · rw [h2.frame 6328 (by decide) (by decide),hp,ha];rfl
  · rw [hn,h1.frame _ (by decide) (by decide),h.dim]
  intro i hi
  have:=ylo
  unfold Yptr at hi
  exact h12.frame _ (by lia) (by lia)
structure Prelude (M:Mem) (c:Nat):Prop where
  count:rd M 6115=toWord c
  origin:rd M 6311=toWord Tiny.origin
  offset:rd M 5238=toWord 38
  last:rd M 5237=toWord 37
  start:rd M 6101=toWord solutionBase
theorem Prelude.move (h:Prelude M c) (hf:Keep M N footprint):Prelude N c:=by
  constructor <;> rw [hf _ (by decide) (by unfold footprint area marks core counters key scratch region solutionBase;decide)]
  · exact h.count
  · exact h.origin
  · exact h.offset
  · exact h.last
  exact h.start
theorem iter_spec (h:Regs s.M) (hp:Prelude M c) (hc:c≤6)
    (hf:Keep M s.M footprint) (hi:InvRows M c j s.M) (hj:j < 65536) :
    let u:=step I Reconstruct.z54 s
    Shift s.M u.M footprint∧InvRows M c (j+1) u.M:=by
  have h':=hp.move hf
  have:=ylo
  obtain ⟨h1,ha,hn,hd⟩:=z54 (I:=I) h hc h'.count h'.origin hi.1 h'.offset
    (by unfold Yptr;exact Nat.le_add_right _ _) (by unfold Yptr solutionBase;lia) h'.last hi.2.1 (by lia) (by lia)
  have hh (k:Nat) (hk:Yptr (j+1)≤k):rd (step I Reconstruct.z54 s).M k=rd s.M k :=
    h1.frame k (by unfold Yptr at hk;lia) (by
      unfold Yptr at hk
      unfold area marks core counters key scratch region Yptr;omega)
  refine ⟨⟨h1.ok,h1.frame.simple ?_⟩,?_,?_,?_,?_⟩
  · unfold footprint area marks core counters key scratch region Yptr;intro;lia
  · rw [ha,show Yptr (j+1)=Yptr j+48 by unfold Yptr;lia]
  · rw [hn,Nat.sub_sub]
  · intro i hi'
    by_cases he:i=j
    · subst i
      refine hd.change (fun _ h _ => hi.2.2.2 _ h) ?_ hc
      intro k hl hu
      unfold Tiny.finish Tiny.origin at hu;unfold Tiny.origin at hl
      exact hf _ (Nat.le_trans (by decide) hl) (by unfold footprint area marks core counters key scratch region solutionBase;omega)
    apply (hi.2.2.1 i (by lia)).move
    intro k hl hu
    unfold Yptr at hl hu
    exact h1.frame _ (by lia) (by unfold area marks core counters key scratch region Yptr;omega)
  intro k hk
  exact (hh _ hk).trans (hi.2.2.2 _ (by unfold Yptr at hk ⊢;lia))
theorem rows_spec (h:Regs s.M) (hp:Prelude s.M c) (hc:c≤6) :
    let u:=run I runRows s
    Shift s.M u.M footprint∧InvRows s.M c 65536 u.M:=by
  obtain ⟨hs,hi⟩:=start_spec (I:=I) (c:=c) h hp.start
  have hsaf : ∀ i,footprint i → ¬constReg i ∧ ¬protectedReg i:=area_safe (le_refl _)
  obtain ⟨hx,hr⟩:=collect (I:=I) (W:=footprint) (c:=201)
    (h.via hs (fun _ hw => (hsaf _ hw).1)) (by decide) (by decide)
    (by decide) (by decide:65536≤65536) (by decide) hi.2.1 hsaf Reconstruct.z54
    (InvRows s.M c) hi (fun _ _ _ h hf => h.move hf)
    (fun _ _ hj h' hf hi => iter_spec h' hp hc (hs.frame.add hf) hi hj)
  rw [runRows,append,step_single]
  exact ⟨⟨hx.ok,hs.frame.add hx.frame⟩,hr⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
end SourceOrdinaryKSApplyRows
section SourceOrdinaryKSApplyFinal
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def touched (i:Nat):=footprint i∨i=7999∨i=6011
def Solved (M:Mem) (Y:Tiny.Table H 65536) :=
    ∀ i,∀ k,k < 96→eval32 (lane M (Yptr i.val) k)=embed (Y i k)
def final (he:c≤16096) (Y:Tiny.Table H 65536) (B:Tiny.Block)
    (k:Fin 75) (i:Fin 65536) :=
    Y i k.val + ∑ t:Fin c,Y i (76+t.val) * B (Fin.castLE he t) k.val
def HighZero (M:Mem) :=
    ∀ i,i < 65536 → ∀ k,75≤k→k < 96→lane M (Yptr i) k=0
theorem stamp_spec (h:Good s.M) :
    let u:=run I stamp s
    Shift s.M u.M (fun i => i=7999∨i=6011)∧rd u.M 7999=1∧rd u.M 6011=0:=by
  obtain ⟨h1,hg⟩:=set_spec (I:=I) (d:=7999) (n:=1) h (by unfold aux;decide)
  obtain ⟨h2,hz⟩:=set_spec (I:=I) (d:=6011) (n:=0) h1.ok (by unfold aux;decide)
  rw [stamp,append]
  exact ⟨h1.merge h2 (fun _ h => h),(h2.frame _ (by decide) (by decide)).trans hg,hz⟩
theorem apply_raw (h:Regs s.M) (hp:Prelude s.M c) (hc:c≤6) :
    let u:=run I applySolution s
    Shift s.M u.M touched∧rd u.M 7999=1∧rd u.M 6011=0 ∧
      ∀ i,i<65536→Done s.M u.M (Yptr i) c:=by
  obtain ⟨h1,hi⟩:=rows_spec (I:=I) h hp hc
  obtain ⟨h2,hg,hz⟩:=stamp_spec (I:=I) h1.ok
  have:=ylo
  rw [applySolution,append]
  refine ⟨h1.merge h2 (fun _ h => h),hg,hz,?_⟩
  intro i hi'
  apply (hi.2.2.1 _ hi').move
  intro k hl _
  unfold Yptr at hl
  exact h2.frame _ (by lia) (by lia)
theorem apply_spec {Y:Tiny.Table H 65536} {B:Tiny.Block}
    (h:Regs s.M) (hp:Prelude s.M c) (hc:c≤6) (he:c≤16096)
    (hy:Solved s.M Y) (hb:Tiny.Stored s.M B) :
    let u:=run I applySolution s
    Shift s.M u.M touched∧rd u.M 7999=1∧rd u.M 6011=0 ∧
      Result u.M (final he Y B)∧HighZero u.M:=by
  obtain ⟨hh,hg,hz,hd⟩:=apply_raw (I:=I) h hp hc
  refine ⟨hh,hg,hz,?_,fun i hi => (hd i hi).2⟩
  intro k i
  change eval32 (lane _ (Yptr i.val) k.val)=_
  rw [(hd _ i.isLt).1 k.val k.isLt,accumulate,hy i k.val (by lia),final,map_add,map_sum]
  apply congrArg (_+·)
  let g:=fun j => eval32 (lane s.M (Yptr i.val) (76+j)) * eval32 (lane s.M (Tiny.ptr j) k.val)
  rw [← Fin.sum_univ_eq_sum_range g]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [g]
  rw [map_mul,hy i _ (by lia)]
  have hh:=hb (Fin.castLE he t) k.val (by lia)
  exact congrArg (embed (Y i (76+t.val)) * ·) hh
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint.Apply
end SourceOrdinaryKSApplyFinal
section SourceOrdinaryKSDiagBase
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR
def yp (i:Nat):=solutionBase+48*i
def ap (i j:Nat):=matrixBase+32768*i+j/2
def ord (up:Bool) (j:Nat):=if up then 63-j else j
def atRow (up:Bool) (a j:Nat):=base up a+ord up j
def dir (up:Bool) (i:Nat):Word:=if up then 0-toWord i else toWord i
def Step (i k:Nat):=(6041≤k∧k<6074)∨k=6110∨k=6111∨yp i≤k∧k < yp i+48
def Reg (k:Nat):=k=6011∨k=5160∨k=6080∨6102≤k∧k≤6107
def Frame (a:Nat) (M N:Mem) := ∀ k,safe k→untouched (yp a) (48*64) k→ rd N k=rd M k
def SetRow (i:Nat) (M N:Mem) := ∀ k,safe k→untouched (yp i) 48 k→ rd N k=rd M k
theorem yp_lo (i:Nat):65536≤yp i:=by unfold yp solutionBase;exact Bounds.step (by decide)
theorem yp_hi (hi:i<65536):yp i+48≤2^34:=by unfold yp solutionBase;lia
theorem ap_lo (i j:Nat):65536≤ap i j:=by unfold ap matrixBase;exact Bounds.offset (by decide)
theorem ap_hi (hi:i<65536) (hj:j<65536):ap i j < solutionBase:=by
  unfold ap matrixBase solutionBase;lia
theorem base_hi (up:Bool) (ha:a≤65472):base up a≤65472:=by unfold base;split <;> omega
theorem ord_lt (up:Bool) (hj:j < 64):ord up j < 64:=by unfold ord;split <;> omega
theorem at_lt (up:Bool) (ha:a≤65472) (hj:j < 64):atRow up a j < 65536:=by
  unfold atRow;have:=base_hi up ha;have:=ord_lt up hj;lia
theorem ord_ne (up:Bool) (hi:i < 64) (hj:j < 64) (hne:i≠j):ord up i≠ord up j:=by
  unfold ord;split <;> omega
theorem at_ne (up:Bool) (a:Nat) (hi:i < 64) (hj:j < 64) (hne:i≠j) :
    atRow up a i≠atRow up a j:=by unfold atRow;exact fun e => ord_ne up hi hj hne (Nat.add_left_cancel e)
theorem room (hi:i<65536):Tiny.room (yp i) 0 96:=⟨yp_lo _,yp_hi hi⟩
theorem apart (h:i≠j):Tiny.apart (yp i) (yp j) 0 96:=by unfold Tiny.apart yp;lia
theorem Y_eq (hf : ∀ k,yp i≤k→k < yp i+48→ rd N k=rd M k) (hl:l<96) :
    Y N i l=Y M i l:=by unfold Y lane;rw [hf _ (by unfold yp;exact Nat.le_add_right _ _) (by unfold yp;lia)]
theorem Frame.trans (h:Frame a M N) (g:Frame a N O):Frame a M O :=
  fun k hk ht => (g _ hk ht).trans (h _ hk ht)
theorem SetRow.frame (hs:SetRow i M N) (ha:a≤ i) (hb:i<a+64):Frame a M N :=
  fun k hk ht => hs _ hk (by unfold untouched yp at *;omega)
theorem SetRow.unchanged (hs:SetRow i M N) (hne:j≠i) (hl:l<96):Y N j l=Y M j l:=by
  apply Y_eq _ hl
  intro k ha hb
  have:=yp_lo j
  exact hs _ (by unfold safe;lia) (by unfold untouched yp at *;lia)
theorem Frame.entry (h:Frame a M N) (hi:i<65536) (hj:j<65536):A N i j=A M i j:=by
  have:=ap_lo i j;have:=ap_hi hi hj
  unfold A lane
  unfold ap at *
  rw [h (matrixBase+32768*i+j/2) (by unfold safe;omega) (by unfold untouched yp;exact .inl (Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)))]
theorem Step.central (i k:Nat) (hk:central k):256≤k ∧ ¬Step i k:=by
  have:=yp_lo i
  unfold Step
  unfold RHS.central protectedReg Adjoint.constReg at hk;omega
theorem Step.reg (i k:Nat) (hk:Reg k):256≤k ∧ ¬Step i k:=by
  have:=yp_lo i
  unfold Step;unfold Reg at hk;omega
theorem Step.row (hf:Keep M N (Step i)):SetRow i M N :=
  fun k hk ht => hf _ (by unfold safe at hk;lia)
    (by unfold Step;unfold safe at hk;unfold untouched at ht;lia)
structure Active (M:Mem) (up:Bool) (aa j:Nat):Prop extends Regs M where
  active:rd M 6011=1
  mode:rd M 6102=1
  dir:rd M 6105=toWord up.toNat
  dst:rd M 6103=toWord aa
  src:rd M 6104=toWord aa
  offset:rd M 6106=0
  col:rd M 6107=0
  start:rd M 5160=0
  idx:rd M 6080=toWord j
theorem Active.move (h:Active M up a j) (g:Regs N) (hf : ∀ k,Reg k→ rd N k=rd M k) :
    Active N up a j:=by
  refine ⟨g,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hf _ (by unfold Reg;decide)]
  all_goals first | exact h.active | exact h.mode | exact h.dir | exact h.dst | exact h.src |
    exact h.offset | exact h.col | exact h.start | exact h.idx
theorem Active.via (h:Active M up a j) (hi:Inv N) (hs:N.size=M.size) (hf:Keep M N (Step i)) :
    Active N up a j :=
  h.move (h.toRegs.by_const hi hs (fun k hk => hf k (Step.central i k hk).1 (Step.central i k hk).2))
    (fun k hk => hf k (Step.reg i k hk).1 (Step.reg i k hk).2)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagBase
section SourceRHSClaim
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
def U (M:Mem) (i l:Nat) :=
  ∑ j∈Finset.range 65536,if i≤j then A M i j * Y M j l else 0
structure Solved (M N:Mem):Prop where
  regs:Regs N
  frame : ∀ k,safe k→untouched solutionBase (65536*48) k →
    untouched Tiny.origin (16096*48) k→ rd N k=rd M k
  lower : ∀ l < 96,∀ i < 65536,Y M i l=U N i l + ∑ j∈Finset.range i,A M i j * U N j l
  residual : ∀ l < 96,∀ i < 16096,Hld N i l=Hld M i l +
    ∑ j∈Finset.range 65536,A M (68096+i) j * Y N j l
def solve:=Op.repeatK 200 5157 24000000 Reconstruct.z40
def Correct:Prop := ∀ (I:Array Word) (s:St),Cursor s.M false 0 0 0 0→Nonzero s.M →
  rd s.M 5157=toWord 24000000→Solved s.M (semXIR I solve.ir s).M
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSClaim
section SourceOrdinaryKSLoop
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
theorem loop (g : ∀ (I:Array Word) (s:St),Cursor s.M false 0 0 0 0→Nonzero s.M →
    Solved s.M (ticks I 24000000 s).M):Correct:=by
  intro I s h hn hz
  let t:St:=⟨entryK 200 5157 (toWord 24000000) s.M,s.o⟩
  have hf (i:Nat) (hi:256≤ i):rd t.M i=rd s.M i :=
    entryK_frame _ (Bounds.apart hi) (by unfold cTmp;exact Bounds.apart hi)
  have hr:Regs t.M:=h.toRegs.by_const (inv_entryK h.inv (by decide)) (size_entryK ..)
    (fun i hi => hf i (by unfold central protectedReg Adjoint.constReg at hi;omega))
  have ht:Cursor t.M false 0 0 0 0:=by
    refine ⟨hr,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hf _ (by decide)]
    all_goals first | exact h.active | exact h.mode | exact h.dir | exact h.dst | exact h.src | exact h.offset | exact h.col | exact h.start | exact h.idx | exact h.more
  have hm (i j:Nat):A t.M i j=A s.M i j:=by unfold A lane;rw [hf _ (by unfold matrixBase;exact Bounds.offset (by decide))]
  have hv:=g I t ht (fun i hi => by rw [hm];exact hn i hi)
  have he:semXIR I solve.ir s=ticks I 24000000 t:=by
    rw [solve,Op.ir,semXIR,entry_limit h.inv (by decide) (by unfold regs;decide) (by decide)
      (by decide) hz (by decide) (by decide),min_self,toNat_toWord (by decide)]
    rfl
  rw [he]
  refine ⟨hv.regs,fun k hk hu hq => (hv.frame k hk hu hq).trans (hf _ (by unfold safe at hk;omega)),?_,?_⟩
  · intro l hl i hi
    have hy:Y t.M i l=Y s.M i l:=by unfold Y lane;rw [hf _ (by unfold solutionBase;exact Bounds.offset (by decide))]
    simpa only [hm,hy] using hv.lower l hl i hi
  intro l hl i hi
  have hh:Hld t.M i l=Hld s.M i l:=by unfold Hld lane;rw [hf _ (by unfold Tiny.origin;exact Bounds.offset (by decide))]
  simpa only [hm,hh] using hv.residual l hl i hi
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceOrdinaryKSLoop
section SourceOrdinaryKSDiagInv
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
open Adjoint
variable {addr:Nat}
def scalar (d a:Nat):Code:=[.load d a] ++ [op .shr d d 6043] ++ [op .and d d 3017]
theorem scalar_spec (h:Adjoint.Regs s.M) (hd:d=6062∨d=6050)
    (hu:addr+j/2 < 2^34) (ha:rd s.M a=toWord (addr+j/2))
    (hj:rd s.M 6043=Tiny.shift j) :
    let u:=run I (scalar d a) s
    Shift s.M u.M (fun k => k=d)∧rd u.M d=lane s.M addr j:=by
  have ht:tmp d:=by unfold tmp;lia
  obtain ⟨h1,he1⟩:=get_spec (I:=I) h.toGood ht ha hu
  obtain ⟨h2,he2⟩:=prim_spec (I:=I) (a:=d) (b:=6043) .shr h1.ok ht
  have h12:=h1.merge h2 (Y:=fun k => k=d) (fun _ h => h.elim id id)
  obtain ⟨h3,he3⟩:=prim_spec (I:=I) (a:=d) (b:=3017) .and h2.ok ht
  rw [scalar,append,append]
  refine ⟨h12.merge h3 (fun _ h => h.elim id id),?_⟩
  rw [he3,he2,he1,h12.frame 3017 (by decide) (by rintro rfl;revert hd;decide),
      h1.frame 6043 (by decide) (by rintro rfl;revert hd;decide),h.mask,hj,Tiny.shift,lane]
  simp only [XOp.eval]
  rw [toNat_toWord (by lia),Nat.mod_eq_of_lt (by lia)]
def IW (k:Nat):=k=6050∨k=6072∨k=6056∨k=6066
def invert:=scalar 6050 6047 ++ [cp 6072 6050] ++ [const 6056 30] ++
    [.repeatK 201 6056 30 z14] ++ mulC 6072 6072 6072
theorem inverse_spec (h:Adjoint.Regs s.M) (hj:rd s.M 6043=Tiny.shift j)
    (hu:rd s.M 6047=toWord (matrixBase+32768*j+j/2)) (hn:j<65536) :
    let u:=run I invert s
    Shift s.M u.M IW∧Read (rd u.M 6072) (packedRead s.M (matrixBase+32768*j) j)⁻¹:=by
  obtain ⟨h1,hx⟩:=scalar_spec (I:=I) h (.inr rfl) (by unfold matrixBase;lia) hu hj
  obtain ⟨h2,hv⟩:=move_spec (I:=I) (d:=6072) (a:=6050) h1.ok (by unfold tmp;decide)
  obtain ⟨h3,he⟩:=set_spec (I:=I) (d:=6056) (n:=30) h2.ok (by unfold tmp;decide)
  have h23:=h2.merge h3 (Y:=fun k => k=6072∨k=6056) (fun _ h => h)
  have h13:=h1.merge h23 (Y:=fun k => k=6050∨k=6072∨k=6056) (fun _ h => h)
  have hh:=regs h h13 (by unfold small;intro;lia)
  have hreg:=((h3.frame 6072 (by decide) (by decide)).trans hv).trans
    (h23.frame 6050 (by decide) (by decide)).symm
  obtain ⟨ho,hr,hf⟩:=Power.inverse (c:=201) I 6050 hh.ready (by unfold Power.safe;decide)
    (by decide) (by decide) (by decide) hreg he
  let v:=run I [const 6056 30] (run I [cp 6072 6050] (run I (scalar 6050 6047) s))
  let w:=semXIR I (Power.loop 6050 201).ir v
  let N:=runPrims (Power.mul 6072) w.M
  have hmul:(run I (mulC 6072 6072 6072) (run I [.repeatK 201 6056 30 z14] v)).M=N:=by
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
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagInv
section SourceOrdinaryKSDiagScale
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
def seed (r:Nat):=[cp 6061 r] ++ [const 6063 0] ++ [const 6073 96]
def seedW (k:Nat):=k=6061∨k=6063∨k=6073
theorem seed_spec (h:Good s.M) (r:Nat) :
    let u:=run I (seed r) s
    Shift s.M u.M seedW∧rd u.M 6061=rd s.M r∧rd u.M 6063=Tiny.shift 0 ∧
      rd u.M 6073=toWord 96:=by
  obtain ⟨h1,he⟩:=move_spec (I:=I) (d:=6061) (a:=r) h (by unfold tmp;decide)
  obtain ⟨h2,hg⟩:=set_spec (I:=I) (d:=6063) (n:=0) h1.ok (by unfold tmp;decide)
  obtain ⟨h3,hn⟩:=set_spec (I:=I) (d:=6073) (n:=96) h2.ok (by unfold tmp;decide)
  have h23:=h2.merge h3 (Y:=fun k => k=6063∨k=6073) (fun _ h => h)
  rw [seed,append,append]
  exact ⟨h1.merge h23 (fun _ h=>h),(h23.frame _ (by decide) (by decide)).trans he,
    (h3.frame _ (by decide) (by decide)).trans hg,hn⟩
def scaleW (i k:Nat):=6050≤k∧k < 6074∨yp i≤k∧k < yp i+48
theorem scale_spec (h:Regs s.M) (hp:rd s.M 6046=toWord (yp i))
    (hj:rd s.M 6043=Tiny.shift i) (hu:rd s.M 6047=toWord (ap i i))
    (hi:i<65536) :
    let N:=(semXIR I z16.ir s).M
    Inv N∧Keep s.M N (scaleW i) ∧ ∀ l < 96,Y N i l=(A s.M i i)⁻¹ * Y s.M i l:=by
  obtain ⟨h1,he⟩:=inverse_spec (I:=I) h.adj hj hu hi
  obtain ⟨h2,hp',hg,hn⟩:=seed_spec (I:=I) h1.ok 6046
  have h12:=h1.merge h2 (Y:=fun k => 6050≤k∧k < 6074) (by unfold IW seedW;intro;omega)
  have hr:=h.adj.via h12 (by unfold Adjoint.constReg;intro;omega)
  rw [h1.frame _ (by decide) (by unfold IW;decide),hp] at hp'
  have hh:=h2.frame 6072 (by decide) (by unfold seedW;decide)
  obtain ⟨hr',ht⟩:=Tiny.scale I hr.ready (c:=201) (by decide) (by decide) (k:=96)
    (by decide) (by decide) hn (room hi) hp' hg (by rw [hh];exact he.1)
  rw [flat_eq,show flat z16=invert ++ seed 6046 ++ [Op.repeatK 201 6073 96 Dual.z7] from rfl,
    append,append,step_single,step]
  refine ⟨hr'.inv,?_,?_⟩
  · intro k hk hn
    unfold scaleW at hn
    exact (ht.frame k (by unfold Tiny.away;omega) (by unfold Tiny.outside;omega)).trans
      (h12.frame _ hk (by omega))
  intro l hl
  change eval32 (lane _ (yp i) l)=_ * eval32 (lane s.M (yp i) l)
  rw [ht.changed _ (Nat.zero_le _) (hl),Tiny.result,ite_eq_right (by decide : ¬false=true),
      hh,he.2,map_inv₀,← (Adjoint.packed_eq s.M (matrixBase+32768*i) i).2]
  have:=yp_lo i
  unfold A lane yp
  unfold yp at *
  rw [h12.frame _ (Nat.le_trans (by decide) (Bounds.step this)) (by omega)]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagScale
section SourceOrdinaryKSDiagAx
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
def ax:=scalar 6062 6047 ++ [cp 6060 6046] ++ seed 6057 ++ [.repeatK 202 6073 96 Dual.z8]
def axW (i k:Nat):=6060≤k∧k < 6074∨yp i≤k∧k < yp i+48
theorem ax_spec (h:Regs s.M) (hp:rd s.M 6046=toWord (yp j))
    (hq:rd s.M 6057=toWord (yp i))
    (hshift:rd s.M 6043=Tiny.shift j) (hu:rd s.M 6047=toWord (ap i j))
    (hi:i<65536) (hj:j<65536) (hne:i≠j) :
    let N:=(run I ax s).M
    Inv N∧Keep s.M N (axW i) ∧ ∀ l < 96,Y N i l=Y s.M i l + A s.M i j * Y s.M j l:=by
  obtain ⟨h1,he⟩:=scalar_spec (I:=I) (d:=6062) (addr:=matrixBase+32768*i) h.adj
    (.inl rfl) (by unfold matrixBase;lia) hu hshift
  obtain ⟨h2,hp'⟩:=move_spec (I:=I) (d:=6060) (a:=6046) h1.ok (by unfold tmp;decide)
  obtain ⟨h3,hq',hg,hn⟩:=seed_spec (I:=I) h2.ok 6057
  have h12:=h1.merge h2 (Y:=fun k => k=6062∨k=6060) (fun _ h=>h)
  have h13:=h12.merge h3 (Y:=fun k => 6060≤k∧k < 6074) (by unfold seedW;intro;lia)
  have hr:=h.adj.via h13 (by unfold Adjoint.constReg;intro;lia)
  rw [h12.frame _ (by decide) (by decide),hq] at hq'
  rw [h1.frame _ (by decide) (by decide),hp] at hp'
  have hh:=(h3.frame 6062 (by decide) (by unfold seedW;decide)).trans
    ((h2.frame _ (by decide) (by decide)).trans he)
  obtain ⟨hr',ht⟩:=Tiny.axpy I hr.ready (c:=202) (by decide) (by decide) (k:=96)
    (by decide) (by decide) hn (room hi) (room hj) (apart hne)
    hq' ((h3.frame _ (by decide) (by unfold seedW;decide)).trans hp') hg
    (by rw [hh];exact Work.half_lt _ _)
  rw [ax,append,append,append,step_single,step]
  refine ⟨hr'.inv,?_,?_⟩
  · intro k hk hn
    unfold axW at hn
    exact (ht.frame k (by unfold Tiny.away;lia) (by unfold Tiny.outside;lia)).trans
      (h13.frame _ hk (by lia))
  intro l hl
  change eval32 (lane _ (yp i) l)=_ + _ * _
  rw [ht.changed _ (Nat.zero_le _) (hl),Tiny.result,ite_eq_left rfl,hh]
  have:=yp_lo i
  have:=yp_lo j
  unfold lane
  rw [h13.frame (yp i+l/2) (by lia) (by lia),h13.frame (yp j+l/2) (Nat.le_trans (by decide) (Bounds.step this)) (by lia)]
  rfl
theorem next_dir (h:i<63) (a gap:Nat) (up:Bool)
    (p:Nat→Nat) (he : ∀ x,p (x+1)=p x+gap) :
    toWord (p (atRow up a i)) + dir up gap=toWord (p (atRow up a (i+1))):=by
  cases up
  · rw [dir,ite_eq_right (by decide : ¬false=true),toWord_add,
      show atRow false a (i+1)=atRow false a i+1 by unfold atRow ord;simp only [Bool.false_eq_true,↓reduceIte];lia,he]
  rw [dir,ite_eq_left rfl,show atRow true a i=atRow true a (i+1)+1 by unfold atRow ord; simp;lia,
    he,←toWord_add,show (0:Word) - toWord gap = -(toWord gap) from rfl,← BitVec.sub_eq_add_neg,BitVec.add_sub_cancel]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagAx
section SourceOrdinaryKSDiagAddr
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
def orient:=Op.branch 6105 z12 z13
def addresses:=[op .and 6043 6041 3006] ++ [op .shl 6043 6043 5205] ++
  strides 6047 6041 6040 6000 ++ [op .shr 6052 6041 3006] ++ [plus 6047 6047 6052] ++
  strides 6046 6041 6116 6101
def orW (k:Nat):=k=6110∨k=6111∨k=6041
def addrW (k:Nat):=k=6043∨k=6046∨k=6047∨k=6052
private theorem orient_reads (I:Array Word) (s:St) (u:Bool) (b j p q:Nat)
    (hr:2^34≤s.M.size) (hd:rd s.M 6105=toWord u.toNat)
    (hi:rd s.M 6080=toWord j) (hz:rd s.M 3015=0)
    (hp:rd s.M 6040=toWord p) (hs:rd s.M 6116=toWord q)
    (he:rd s.M 5263=toWord 63) (hb:rd s.M 6108=toWord b)
    (ht:b≤65472) (hj:j<64) :
    let N:=(semXIR I orient.ir s).M
    rd N 6110=dir u p∧rd N 6111=dir u q∧rd N 6041=toWord (b+ord u j):=by
  cases u <;>
    simp +decide (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hr;decide))) only
      [orient,semXIR,z12,z13,Op.ir,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
       hd,hi,hz,hp,hs,he,hb,dir,ord,ite_false,ite_true,true_and,
       show ∀ x,XOp.xor.eval x 0=x by simp [XOp.eval]]
  all_goals
    try refine ⟨rfl,rfl,?_⟩
  all_goals first | rfl | exact toWord_add .. | skip
  change XOp.sub.eval (toWord _ + toWord 63) (toWord j)=_
  rw [toWord_add,sub_toWord (by lia) (by lia),show b+63-j=b+(63-j) by lia]
theorem orient_spec (h:Active s.M up a j) (hb:rd s.M 6108=toWord (base up a))
    (ha:a≤65472) (hj:j<64) :
    let N:=(semXIR I orient.ir s).M
    Shift s.M N orW∧rd N 6110=dir up 32768∧rd N 6111=dir up 48 ∧
    rd N 6041=toWord (atRow up a j):=by
  have hr:=h.room
  have hi:Inv (semXIR I orient.ir s).M:=inv_sem I (by
    simp +decide [orient,z12,z13,Op.ir,WF]) h.inv
  have hf:Keep s.M (semXIR I orient.ir s).M orW:=by
    intro k hk hn
    simp only [orW,not_or] at hn
    simp only [orient,z12,z13,Op.ir,semXIR]
    split <;> apply rd_runPrims_of_not_writes <;>
      simp [Prim.dst,Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2]
  exact ⟨h.toGood.extend hi (size_sem ..) hf (by unfold orW protectedReg;intro;omega),
    orient_reads I s up _ j 32768 48 hr h.dir h.idx h.zero h.pitch h.stride h.edge hb (base_hi up ha) hj⟩
theorem address_spec (h:Regs s.M) (hp:rd s.M 6041=toWord i) (hi:i<65536) :
    let N:=(run I addresses s).M
    Shift s.M N addrW∧rd N 6043=Tiny.shift i∧rd N 6047=toWord (ap i i) ∧
      rd N 6046=toWord (yp i):=by
  obtain ⟨h1,he⟩:=prim_spec (I:=I) (d:=6043) (a:=6041) (b:=3006) .and h.toGood (by unfold tmp;decide)
  obtain ⟨h2,hg⟩:=prim_spec (I:=I) (d:=6043) (a:=6043) (b:=5205) .shl h1.ok (by unfold tmp;decide)
  rw [he,hp,h.one,h1.ok.five,(Adjoint.hbits _ (Nat.lt_trans hi (by decide))).2] at hg
  have h12:=h1.merge h2 (Y:=fun k => k=6043) (fun _ h => h.elim id id)
  obtain ⟨h3,hu⟩:=stride_spec (I:=I) (dst:=6047) h2.ok (by unfold tmp;decide)
    ((h12.frame _ (by decide) (by decide)).trans hp) ((h12.frame _ (by decide) (by decide)).trans h.pitch)
    ((h12.frame _ (by decide) (by decide)).trans h.matrix) (by decide) (by decide)
  have h13:=h12.merge h3 (Y:=fun k => k=6043∨k=6047) (fun _ h=>h)
  obtain ⟨h4,hh⟩:=prim_spec (I:=I) (d:=6052) (a:=6041) (b:=3006) .shr h3.ok (by unfold tmp;decide)
  rw [h13.frame 6041 (by decide) (by decide),hp,h3.ok.one,(Adjoint.hbits _ (Nat.lt_trans hi (by decide))).1] at hh
  obtain ⟨h5,hv⟩:=Adjoint.plus_spec (I:=I) (d:=6047) h4.ok (by unfold tmp;decide)
    ((h4.frame _ (by decide) (by decide)).trans hu) hh
  have h45:=h4.merge h5 (Y:=fun k => k=6052∨k=6047) (fun _ h=>h)
  have h15:=h13.merge h45 (Y:=fun k => k=6043∨k=6047∨k=6052) (by intro;lia)
  obtain ⟨h6,hq⟩:=stride_spec (I:=I) (dst:=6046) h5.ok (by unfold tmp;decide)
    ((h15.frame _ (by decide) (by decide)).trans hp) (y:=6116) (f:=48) h5.ok.stride
    ((h15.frame _ (by decide) (by decide)).trans h.sol) (by decide) (by decide)
  rw [addresses,append,append,append,append,append]
  exact ⟨h15.merge h6 (by unfold addrW;intro;lia),
    (h6.frame _ (by decide) (by decide)).trans ((h45.frame _ (by decide) (by decide)).trans
      ((h3.frame _ (by decide) (by decide)).trans hg)),
    (h6.frame _ (by decide) (by decide)).trans hv,hq⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagAddr
section SourceOrdinaryKSDiagScan
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
structure Scan (M:Mem) (up:Bool) (a j k:Nat):Prop where
  act:Active M up a j
  pivot:rd M 6046=toWord (yp (atRow up a j))
  slot:rd M 6043=Tiny.shift (atRow up a j)
  strideA:rd M 6110=dir up 32768
  strideY:rd M 6111=dir up 48
  pointerA:rd M 6047=toWord (ap (atRow up a k) (atRow up a j))
  pointerY:rd M 6057=toWord (yp (atRow up a k))
  left:rd M 6048=toWord (63-k)
def beforeAx:=[plus 6047 6047 6110] ++ [plus 6057 6057 6111]
def beforeW (k:Nat):=k=6047∨k=6057
def axWrite (i k:Nat):=beforeW k∨axW i k
def afterAx:=[op .sub 6048 6048 3006]
theorem before_spec (h:Scan s.M up a j k) (hk:k<63) :
    let N:=(run I beforeAx s).M
    Shift s.M N beforeW∧rd N 6047=toWord (ap (atRow up a (k+1)) (atRow up a j)) ∧
      rd N 6057=toWord (yp (atRow up a (k+1))):=by
  obtain ⟨h1,he⟩:=prim_spec (I:=I) (d:=6047) (a:=6047) (b:=6110) .add h.act.toGood (by unfold tmp;decide)
  obtain ⟨h2,hg⟩:=prim_spec (I:=I) (d:=6057) (a:=6057) (b:=6111) .add h1.ok (by unfold tmp;decide)
  rw [beforeAx,append,plus,plus]
  refine ⟨h1.merge h2 (fun _ h=>h),?_,?_⟩
  · rw [h2.frame _ (by decide) (by decide),he,h.pointerA,h.strideA]
    exact next_dir hk a 32768 up (fun i => ap i (atRow up a j)) (by intro i;unfold ap;lia)
  rw [hg,h1.frame 6057 (by decide) (by decide),h1.frame 6111 (by decide) (by decide),h.pointerY,h.strideY]
  exact next_dir hk a 48 up yp (by intro i;unfold yp;lia)
theorem scan_ax (h:Scan s.M up a j k) (ha:a≤65472) (hj:j≤k) (hk:k<63) :
    let N:=(run I (beforeAx ++ ax) s).M
    let i:=atRow up a (k+1)
    let p:=atRow up a j
    Shift s.M N (axWrite i)∧rd N 6047=toWord (ap i p)∧rd N 6057=toWord (yp i) ∧
    ∀ l<96,Y N i l=Y s.M i l + A s.M i p * Y s.M p l:=by
  obtain ⟨hf,hA,hY⟩:=before_spec (I:=I) h hk
  have hr:=h.act.toRegs.by_const hf.ok.inv (size_run ..)
    (fun k hk => hf.frame _ (by unfold central protectedReg Adjoint.constReg at hk;omega)
      (by unfold central protectedReg Adjoint.constReg at hk;unfold beforeW;omega))
  have hi:=at_lt up ha (show k+1<64 by lia)
  have hp:=at_lt up ha (show j<64 by lia)
  have hl:=yp_lo (atRow up a (k+1))
  have hm:=yp_lo (atRow up a j)
  obtain ⟨hi',hv,he⟩:=ax_spec (I:=I) hr
    ((hf.frame _ (by decide) (by unfold beforeW;decide)).trans h.pivot) hY
    ((hf.frame _ (by decide) (by unfold beforeW;decide)).trans h.slot) hA hi hp
    (at_ne up a (by lia) (by lia) (Nat.ne_of_gt (Nat.lt_succ_of_le hj)))
  have h2:=hr.toGood.extend hi' (size_run ..) hv (by unfold axW protectedReg;intro;omega)
  rw [append]
  refine ⟨hf.merge h2 (fun _ h=>h),(hv _ (by decide) (by unfold axW;lia)).trans hA,
    (hv _ (by decide) (by unfold axW;lia)).trans hY,?_⟩
  intro l hl'
  have hrow:SetRow (atRow up a (k+1)) s.M (run I beforeAx s).M :=
    Step.row (hf.frame.simple (by unfold Step beforeW;intro;lia))
  have hfr:=hrow.frame (Nat.le_refl _) (by lia)
  rw [he _ hl',hfr.entry hi hp,Y_eq (fun _ _ _ => hf.frame _ (by lia) (by unfold beforeW;lia)) hl',
    Y_eq (fun _ _ _ => hf.frame _ (by lia) (by unfold beforeW;lia)) hl']
theorem scan_spec (h:Scan s.M up a j k) (ha:a≤65472) (hj:j≤k) (hk:k<63) :
    let N:=(semXIR I z19.ir s).M
    let i:=atRow up a (k+1)
    let p:=atRow up a j
    Scan N up a j (k+1)∧SetRow i s.M N ∧
    ∀ l<96,Y N i l=Y s.M i l + A s.M i p * Y s.M p l:=by
  obtain ⟨hf,hA,hY,he⟩:=scan_ax (I:=I) h ha hj hk
  have hl:=yp_lo (atRow up a (k+1))
  obtain ⟨hg,hn⟩:=Adjoint.sub_spec (I:=I) (d:=6048) (a:=6048) (b:=3006) hf.ok (by unfold tmp;decide)
    ((hf.frame _ (by decide) (by unfold axWrite beforeW axW;lia)).trans h.left)
    (j:=1) hf.ok.one (Bounds.diff (by decide)) (by lia)
  have hm:=hf.merge hg (Y:=Step (atRow up a (k+1))) (by unfold Step axWrite beforeW axW;intro;lia)
  have hs:=h.act.via hm.ok.inv ((size_run ..).trans (size_run ..)) hm.frame
  rw [flat_eq,show flat z19=(beforeAx ++ ax) ++ afterAx from rfl,append,afterAx]
  refine ⟨⟨hs,?_,?_,?_,?_,(hg.frame _ (by decide) (by decide)).trans hA,
    (hg.frame _ (by decide) (by decide)).trans hY,?_⟩,Step.row hm.frame,?_⟩
  · exact (hg.frame _ (by decide) (by decide)).trans
      ((hf.frame _ (by decide) (by unfold axWrite beforeW axW;lia)).trans h.pivot)
  · exact (hg.frame _ (by decide) (by decide)).trans
      ((hf.frame _ (by decide) (by unfold axWrite beforeW axW;lia)).trans h.slot)
  · exact (hg.frame _ (by decide) (by decide)).trans
      ((hf.frame _ (by decide) (by unfold axWrite beforeW axW;lia)).trans h.strideA)
  · exact (hg.frame _ (by decide) (by decide)).trans
      ((hf.frame _ (by decide) (by unfold axWrite beforeW axW;lia)).trans h.strideY)
  · exact hn.trans (congrArg toWord (by lia))
  intro l hl'
  exact (Y_eq (fun _ _ _ => hg.frame _ (by lia) (by lia)) hl').trans (he l hl')
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagScan
section SourceOrdinaryKSDiagStart
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
def factor (M:Mem) (up:Bool) (i:Nat):K:=if up then (A M i i)⁻¹ else 1
def normalizeRow:=Op.branch 6105 z16 z4
def initP:=[orient] ++ addresses ++ [normalizeRow]
def copyPtr:=[cp 6057 6046] ++ [op .sub 6048 5263 6080]
theorem normalize_spec (h:Active s.M up a j) (hp:rd s.M 6046=toWord (yp i))
    (hj:rd s.M 6043=Tiny.shift i) (hu:rd s.M 6047=toWord (ap i i)) (hi:i<65536) :
    let N:=(semXIR I normalizeRow.ir s).M
    Inv N∧Keep s.M N (scaleW i) ∧ ∀ l<96,Y N i l=factor s.M up i * Y s.M i l:=by
  rw [normalizeRow,Op.ir,semXIR,h.dir]
  cases up
  · rw [ite_eq_left (by decide:toWord false.toNat=0),nop I _ h.inv h.room h.zero]
    exact ⟨h.inv,fun _ _ _=>rfl,fun _ _ => (one_mul _).symm⟩
  rw [ite_eq_right (by decide)]
  exact scale_spec h.toRegs hp hj hu hi
theorem begin_spec (h:Active s.M up a j) (hb:rd s.M 6108=toWord (base up a))
    (ha:a≤65472) (hj:j<64) :
    let N:=(run I initP s).M
    let p:=atRow up a j
    Active N up a j∧Keep s.M N (Step p)∧rd N 6110=dir up 32768 ∧
    rd N 6111=dir up 48∧rd N 6043=Tiny.shift p∧rd N 6046=toWord (yp p) ∧
    rd N 6047=toWord (ap p p) ∧ ∀ l<96,Y N p l=factor s.M up p * Y s.M p l:=by
  have hi:=at_lt up ha hj
  let p:=atRow up a j
  have hl:=yp_lo (atRow up a j)
  obtain ⟨h1,hs,hb',hp⟩:=orient_spec (I:=I) h hb ha hj
  have hact:=h.via (i:=p) h1.ok.inv (size_sem ..)
    (h1.frame.simple (by unfold Step orW;intro;lia))
  obtain ⟨h2,hg,hu,hq⟩:=address_spec (I:=I) hact.toRegs hp hi
  have h12:=h1.merge h2 (Y:=fun k => orW k∨addrW k) (fun _ h=>h)
  have h12f:=h12.frame.simple (X:=Step p) (by unfold Step orW addrW;intro;lia)
  have hact':=h.via h2.ok.inv ((size_run ..).trans (size_sem ..)) h12f
  obtain ⟨hv,hf,he⟩:=normalize_spec (I:=I) hact' hq hg hu hi
  have hf':=hf.simple (X:=Step p) (by unfold Step scaleW p;intro;lia)
  have hm:=h12f.add hf'
  rw [initP,append,append,step_single,step_single,step,step]
  refine ⟨hact'.via hv (size_sem ..) hf',hm,?_,?_,?_,?_,?_,?_⟩
  · exact (hf _ (by decide) (by unfold scaleW;lia)).trans
      ((h2.frame _ (by decide) (by unfold addrW;decide)).trans hs)
  · exact (hf _ (by decide) (by unfold scaleW;lia)).trans
      ((h2.frame _ (by decide) (by unfold addrW;decide)).trans hb')
  · exact (hf _ (by decide) (by unfold scaleW;lia)).trans hg
  · exact (hf _ (by decide) (by unfold scaleW;lia)).trans hq
  · exact (hf _ (by decide) (by unfold scaleW;lia)).trans hu
  intro l hl'
  have hmatrix:=((Step.row h12f).frame (Nat.le_refl _) (by lia)).entry hi hi
  rw [he _ hl',factor,hmatrix]
  have hg':=yp_lo (atRow up a j)
  rw [Y_eq (i:=atRow up a j) (fun _ _ _ => h12.frame _ (by lia) (by unfold orW addrW;lia)) hl']
  rfl
theorem start_spec (h:Active s.M up a j) (hb:rd s.M 6108=toWord (base up a))
    (ha:a≤65472) (hj:j<64) :
    let N:=(semXIR I z17.ir s).M
    let p:=atRow up a j
    Scan N up a j j∧SetRow p s.M N ∧
    ∀ l<96,Y N p l=factor s.M up p * Y s.M p l:=by
  obtain ⟨ht,hf,h1,h2,hs,hp,hu,he⟩:=begin_spec (I:=I) h hb ha hj
  obtain ⟨h3,hv⟩:=move_spec (I:=I) (d:=6057) (a:=6046) ht.toGood (by unfold tmp;decide)
  obtain ⟨h4,hn⟩:=Adjoint.sub_spec (I:=I) (d:=6048) h3.ok (by unfold tmp;decide)
    ((h3.frame _ (by decide) (by decide)).trans ht.edge) ((h3.frame _ (by decide) (by decide)).trans ht.idx)
    (by decide) (by lia)
  have h34:=h3.merge h4 (Y:=fun k => k=6057∨k=6048) (fun _ h=>h)
  have hf':=h34.frame.simple (X:=Step (atRow up a j)) (by unfold Step;intro;lia)
  rw [flat_eq,show flat z17=initP ++ copyPtr from rfl,append,copyPtr,append]
  refine ⟨⟨ht.via h4.ok.inv ((size_run ..).trans (size_run ..)) hf',
    (h34.frame _ (by decide) (by decide)).trans hp,(h34.frame _ (by decide) (by decide)).trans hs,
    (h34.frame _ (by decide) (by decide)).trans h1,(h34.frame _ (by decide) (by decide)).trans h2,
    (h34.frame _ (by decide) (by decide)).trans hu,(h4.frame _ (by decide) (by decide)).trans
      (hv.trans hp),hn⟩,Step.row (hf.add hf'),?_⟩
  intro l hl
  have:=yp_lo (atRow up a j)
  exact (Y_eq (fun _ _ _ => h34.frame _ (by lia) (by lia)) hl).trans (he _ hl)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagStart
section SourceOrdinaryKSDiagSweep
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
def Clean (M N:Mem) := ∀ k,safe k→ rd N k=rd M k
theorem Clean.frame (h:Clean M N) (a:Nat):Frame a M N:=fun k hk _ => h k hk
theorem Clean.Y (h:Clean M N) (i:Nat) (hl:l<96):Y N i l=Y M i l :=
  Y_eq (fun _ hu _ => h _ (by have:=yp_lo i;unfold safe;lia)) hl
structure Sweep (M N:Mem) (up:Bool) (a j k:Nat):Prop where
  frame:Frame (base up a) M N
  pivot : ∀ l<96,Y N (atRow up a j) l=factor M up (atRow up a j) * Y M (atRow up a j) l
  other : ∀ i<64,i≠j → ∀ l<96,Y N (atRow up a i) l=Y M (atRow up a i) l +
    if j < i∧i≤k then A M (atRow up a i) (atRow up a j) * Y N (atRow up a j) l else 0
theorem Sweep.move (h:Sweep M N up a j k) (hf:Clean N O):Sweep M O up a j k:=by
  refine ⟨h.frame.trans (hf.frame _),?_,?_⟩
  · intro l hl;rw [hf.Y _ hl,h.pivot _ hl]
  intro i hi hn l hl;rw [hf.Y _ hl,h.other i hi hn _ hl,hf.Y _ hl]
theorem Sweep.before (hf:Clean M N) (h:Sweep N O up a j k):Sweep M O up a j k:=by
  refine ⟨(hf.frame _).trans h.frame,?_,?_⟩
  · intro l hl
    rw [h.pivot _ hl,hf.Y _ hl]
    unfold factor A lane
    rw [hf _ (by unfold safe matrixBase;lia)]
  intro i hi hn l hl
  rw [h.other i hi hn _ hl,hf.Y _ hl]
  unfold A lane
  rw [hf _ (by unfold safe matrixBase;lia)]
theorem start_sweep (h:Active s.M up a j) (hb:rd s.M 6108=toWord (base up a))
    (ha:a≤65472) (hj:j<64) :
    let N:=(semXIR I z17.ir s).M
    Scan N up a j j∧Sweep s.M N up a j j:=by
  obtain ⟨hs,hf,he⟩:=start_spec (I:=I) h hb ha hj
  have:=ord_lt up hj
  refine ⟨hs,hf.frame (by unfold atRow;exact Nat.le_add_right _ _) (by unfold atRow;lia),he,?_⟩
  intro i hi hn l hl
  rw [ite_eq_right (by lia : ¬(j < i∧i≤j)),add_zero,hf.unchanged (at_ne up a hi hj hn) hl]
theorem sweep_step (h:Scan s.M up a j k) (hs:Sweep M s.M up a j k)
    (ha:a≤65472) (hj:j≤k) (hk:k<63) :
    let N:=(semXIR I z19.ir s).M
    Scan N up a j (k+1)∧Sweep M N up a j (k+1):=by
  obtain ⟨hsc,hf,he⟩:=scan_spec (I:=I) h ha hj hk
  have:=ord_lt up (show k+1<64 by lia)
  have hp:=at_lt up ha (show j<64 by lia)
  have hh:=at_lt up ha (show k+1<64 by lia)
  have hv {l:Nat}:=hf.unchanged (l:=l) (at_ne up a (show j<64 by lia) (show k+1<64 by lia) (Nat.ne_of_lt (Nat.lt_succ_of_le hj)))
  refine ⟨hsc,hs.frame.trans (hf.frame (by unfold atRow;exact Nat.le_add_right _ _) (by unfold atRow;lia)),?_,?_⟩
  · intro l hl;rw [hv hl,hs.pivot _ hl]
  intro i hi hn l hl
  rw [hv hl]
  by_cases hb:i=k+1
  · subst i
    rw [he l hl,hs.other _ hi hn _ hl,hs.frame.entry hh hp,ite_eq_right (by lia : ¬(j<k+1∧k+1≤k)),
        add_zero,ite_eq_left (by exact ⟨Nat.lt_succ_of_le hj,Nat.le_refl _⟩:j<k+1∧k+1≤k+1)]
  rw [hf.unchanged (at_ne up a hi (by lia) hb) hl,hs.other _ hi hn _ hl]
  split_ifs <;> first | rfl | lia
theorem Scan.move (h:Scan M up a j k) (hr:Regs N)
    (hf : ∀ i,256≤ i → ¬altered i→ rd N i=rd M i):Scan N up a j k:=by
  refine ⟨h.act.move hr (by intro i hi;unfold Reg at hi;exact hf _ (by lia) (by unfold altered;lia)),
    ?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hf _ (by decide) (by unfold altered;decide)]
  all_goals first | exact h.pivot | exact h.slot | exact h.strideA | exact h.strideY |
    exact h.pointerA | exact h.pointerY | exact h.left
theorem Scan.trans (h:Scan M up a j k) (g:Inv N) (hz:N.size=M.size)
    (hf:Tiny.Pres M N):Scan N up a j k :=
  h.move (h.act.toRegs.by_const g hz (fun _ hk => hf _ (by unfold central protectedReg Adjoint.constReg at hk;omega)))
    (fun i hi _ => hf _ hi)
def go:=Op.repeatK 201 6048 24 z19
def next (k:Nat):=k + min (63-k) 24
theorem sweep_chunk (h:Scan s.M up a j k) (hs:Sweep M s.M up a j k)
    (ha:a≤65472) (hj:j≤k) (hk:k≤63) :
    let N:=(semXIR I go.ir s).M
    Scan N up a j (next k)∧Sweep M N up a j (next k):=by
  let P:=fun i (t:St) => Scan t.M up a j (k+i)∧Sweep M t.M up a j (k+i)
  refine count_limit (k:=24) (c:=201) I z19.ir P s h.act.inv (by decide) (by unfold regs;decide)
    (by decide) (by decide) h.left (Bounds.diff (by decide)) (by decide) ?_ ?_
  · have hf:Tiny.Pres s.M (entryK 201 6048 (toWord 24) s.M) :=
      fun i hi => entryK_frame _ (Bounds.apart hi) (by unfold cTmp;exact Bounds.apart hi)
    exact ⟨h.trans (inv_entryK h.act.inv (by decide)) (size_entryK ..) hf,
      hs.move (fun _ hi => hf _ (by unfold safe at hi;lia))⟩
  intro i t hi ht
  obtain ⟨g,u⟩:=sweep_step (I:=I) ht.1 ht.2 ha (Bounds.step hj) (by lia)
  exact ⟨g.trans (g.act.adj.ready.set (by decide:4<201) (by unfold Tiny.frozen;decide)).inv
    (size_set ..) (fun _ hi => rd_decS (Bounds.apart hi) _),
    u.move (fun _ hi => rd_decS (by unfold safe at hi;lia) _)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagSweep
section SourceOrdinaryKSDiagCfg
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
def cfg (k:Nat):=k=6011∨k=6012∨k=6018∨k=6080∨k=6102∨k=6103∨k=6104∨k=6105 ∨
  6300≤k∧k≤6307
def sheet (M:Mem):=fun i => some (rd M i)
theorem spare (h:Regs M) (ps:List Prim) (hw : ∀ p∈ps,cfg p.dst) :
    let N:=runPrims ps M
    Regs N∧Clean M N∧Static.known N (ps.foldl Static.assign (sheet M)):=by
  have hf (i:Nat) (hn : ¬cfg i):rd (runPrims ps M) i=rd M i :=
    rd_runPrims_of_not_writes (fun p hp e => hn (Eq.mp (congrArg cfg e) (hw p hp))) _
  have hi:Inv (runPrims ps M):=inv_runPrims (fun p hp => by
    have:=hw p hp;unfold cfg at this;omega) h.inv
  have hk:Static.known M (sheet M):=fun i _ e => Option.some.inj e
  refine ⟨h.by_const hi (size_runPrims ..) (fun i hh => hf _ ?_),fun i hh => hf _ ?_,hk.block ps ?_⟩
  · unfold cfg;unfold central protectedReg Adjoint.constReg at hh;omega
  · unfold cfg;unfold safe at hh;omega
  intro p hp
  have:=hw p hp;unfold cfg at this;have:=h.room;omega
def hold:=[Prim.const 6102 2,.const 6011 1,.const 6012 0,.const 6303 0,.const 6304 0,
   .const 6307 0,.const 6306 1,.op .xor 6301 6001 3015,.op .xor 6302 6309 3015,.op .xor 6300 6311 3015]
def reverse:=[Prim.const 6105 1,.const 6103 0]
def reset:=[Prim.const 6080 0,.const 6104 0,.op .add 6103 6103 5264,.op .eq 6018 6103 6002]
def bump:=[Prim.op .add 6080 6080 3006,.op .eq 6018 6080 5264]
theorem copy_word {x y:Word} (hz:y=0):XOp.xor.eval x y=x:=by
  rw [hz];exact BitVec.xor_zero
theorem hold_spec (h:Cursor M true 65536 0 0 0) :
    let N:=runPrims hold M
    Held N 0 0 0∧Clean M N:=by
  obtain ⟨hr,hc,hs⟩:=spare h.toRegs hold (by simp +decide [hold,cfg,Prim.dst])
  refine ⟨⟨hr,hs.get rfl,hs.get rfl,hs.get rfl,hs.get rfl,hs.get rfl,?_,?_,?_,?_⟩,hc⟩
  · exact (hs.get (i:=5160) (v:=rd M 5160) rfl).trans h.start
  · exact (hs.get (v:=XOp.xor.eval (rd M 6001) (rd M 3015)) rfl).trans
      ((copy_word h.zero).trans h.goals)
  · exact (hs.get (v:=XOp.xor.eval (rd M 6309) (rd M 3015)) rfl).trans
      ((copy_word h.zero).trans h.held)
  exact (hs.get (v:=XOp.xor.eval (rd M 6311) (rd M 3015)) rfl).trans
    ((copy_word h.zero).trans h.hold)
theorem reverse_spec (h:Cursor M false 65536 0 0 0) :
    let N:=runPrims reverse M
    Cursor N true 0 0 0 0∧Clean M N:=by
  obtain ⟨hr,hc,hs⟩:=spare h.toRegs reverse (by simp +decide [reverse,cfg,Prim.dst])
  refine ⟨⟨hr,?_,?_,hs.get rfl,hs.get rfl,?_,?_,?_,?_,?_,?_⟩,hc⟩
  all_goals refine (hs.get (v:=rd M _) rfl).trans ?_
  all_goals first | exact h.active | exact h.mode | exact h.src | exact h.offset | exact h.col |
    exact h.start | exact h.idx | exact h.more
theorem eq_word (ha:a < 2^64) (hb:b < 2^64) :
    XOp.eq.eval (toWord a) (toWord b)=if a=b then 1 else 0:=by
  unfold XOp.eval
  have hh:toWord a=toWord b↔a=b:=by
    refine ⟨fun h => ?_,by rintro rfl;rfl⟩
    simpa only [toNat_toWord ha,toNat_toWord hb] using congrArg BitVec.toNat h
  simp only [hh]
theorem reset_spec (h:Active M up a 64) (hz:rd M 6048=0) (ha:a≤65472) :
    let N:=runPrims reset M
    Cursor N up (a+64) 0 0 0∧Clean M N∧rd N 6018=if a+64=65536 then 1 else 0:=by
  obtain ⟨hr,hc,hs⟩:=spare h.toRegs reset (by simp +decide [reset,cfg,Prim.dst])
  have e:XOp.add.eval (rd M 6103) (rd M 5264)=toWord (a+64):=by
    rw [h.dst,h.block];exact toWord_add ..
  have ht:=(hs.get (i:=6018) (v:=XOp.eq.eval (XOp.add.eval (rd M 6103) (rd M 5264)) (rd M 6002)) rfl)
  rw [e,h.dim,eq_word (by lia) (by decide)] at ht
  refine ⟨⟨hr,?_,?_,?_,(hs.get (v:=XOp.add.eval (rd M 6103) (rd M 5264)) rfl).trans e,hs.get rfl,
    ?_,?_,?_,hs.get rfl,?_⟩,hc,ht⟩
  all_goals refine (hs.get (v:=rd M _) rfl).trans ?_
  all_goals first | exact h.active | exact h.mode | exact h.dir | exact h.offset | exact h.col |
    exact h.start | exact hz
theorem bump_spec (h:Active M up a j) (hz:rd M 6048=0) (hj:j<64) :
    let N:=runPrims bump M
    Active N up a (j+1)∧rd N 6048=0∧Clean M N∧rd N 6018=if j+1=64 then 1 else 0:=by
  obtain ⟨hr,hc,hs⟩:=spare h.toRegs bump (by simp +decide [bump,cfg,Prim.dst])
  have e:XOp.add.eval (rd M 6080) (rd M 3006)=toWord (j+1):=by
    rw [h.idx,h.one];exact toWord_add j 1
  have ht:=hs.get (i:=6018) (v:=XOp.eq.eval (XOp.add.eval (rd M 6080) (rd M 3006)) (rd M 5264)) rfl
  rw [e,h.block,eq_word (by lia) (by decide)] at ht
  refine ⟨⟨hr,?_,?_,?_,?_,?_,?_,?_,?_,(hs.get (v:=XOp.add.eval (rd M 6080) (rd M 3006)) rfl).trans e⟩,
    (hs.get (v:=rd M 6048) rfl).trans hz,hc,ht⟩
  all_goals refine (hs.get (v:=rd M _) rfl).trans ?_
  all_goals first | exact h.active | exact h.mode | exact h.dir | exact h.dst | exact h.src |
    exact h.offset | exact h.col | exact h.start
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagCfg
section SourceOrdinaryKSDiagNext
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
def Delivered (M:Mem) (up:Bool) (a j:Nat) :=
  if j=64 then afterDiag M up a else Active M up a j∧rd M 6048=0
theorem Clean.compose (h:Clean M N) (g:Clean N O):Clean M O :=
  fun k hk => (g k hk).trans (h k hk)
theorem terminal_spec (h:Cursor s.M up 65536 0 0 0) :
    let N:=(semXIR I z22.ir s).M
    (if up then Held N 0 0 0 else Cursor N true 0 0 0 0)∧Clean s.M N:=by
  rw [z22,Op.ir,semXIR,h.dir]
  cases up
  · rw [ite_eq_left (by decide:toWord false.toNat=0),z21,Op.ir,semXIR];exact reverse_spec h
  rw [ite_eq_right (by decide : ¬toWord true.toNat=0),z20,Op.ir,semXIR]
  simp only [ite_true]
  exact hold_spec h
theorem next_block (h:Active s.M up a 64) (hz:rd s.M 6048=0) (ha:a≤65472) :
    let N:=(semXIR I z23.ir s).M
    afterDiag N up a∧Clean s.M N:=by
  let t:St:=⟨runPrims reset s.M,s.o⟩
  obtain ⟨hr,hf,he⟩:=reset_spec h hz ha
  rw [z23,Op.ir,semXIR_seq,Op.ir,Op.ir,semXIR]
  change let N:=(semXIR I (.ite 6018 z22.ir z4.ir) t).M; afterDiag N up a∧Clean s.M N
  rw [semXIR,show rd t.M 6018=_ from he]
  dsimp only
  unfold afterDiag
  by_cases hh:a+64=65536
  · rw [ite_eq_left hh,ite_eq_left hh,ite_eq_right (by decide : ¬ (1:Word)=0)]
    rw [hh] at hr
    have hx:=terminal_spec (I:=I) (s:=t) hr
    exact ⟨hx.1,hf.compose hx.2⟩
  rw [ite_eq_right hh,ite_eq_right hh,ite_eq_left rfl,nop I t hr.inv hr.room hr.zero]
  exact ⟨hr,hf⟩
theorem next_pivot (h:Active s.M up a j) (hz:rd s.M 6048=0) (ha:a≤65472) (hj:j<64) :
    let N:=(semXIR I z24.ir s).M
    Delivered N up a (j+1)∧Clean s.M N:=by
  let t:St:=⟨runPrims bump s.M,s.o⟩
  obtain ⟨hr,hz',hf,he⟩:=bump_spec h hz hj
  rw [z24,Op.ir,semXIR_seq,Op.ir,Op.ir,semXIR]
  change let N:=(semXIR I (.ite 6018 z23.ir z4.ir) t).M; Delivered N up a (j+1)∧Clean s.M N
  rw [semXIR,show rd t.M 6018=_ from he]
  dsimp only
  unfold Delivered
  by_cases hh:j+1=64
  · rw [ite_eq_left hh,ite_eq_left hh,ite_eq_right (by decide : ¬ (1:Word)=0)]
    rw [hh] at hr
    have hx:=next_block (I:=I) (s:=t) hr hz' ha
    exact ⟨hx.1,hf.compose hx.2⟩
  rw [ite_eq_right hh,ite_eq_right hh,ite_eq_left rfl,nop I t hr.inv hr.room hr.zero]
  exact ⟨⟨hr,hz'⟩,hf⟩
theorem regs_dec (h:Regs s.M):Regs (decS 200 s).M :=
  h.by_const (inv_decS h.inv (by decide)) (size_decS ..)
    (fun i hi => rd_decS (by unfold central protectedReg Adjoint.constReg at hi;omega) _)
theorem cursor_dec (h:Cursor s.M up a b c d):Cursor (decS 200 s).M up a b c d:=by
  refine ⟨regs_dec h.toRegs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [rd_decS (by decide)]
  all_goals first | exact h.active | exact h.mode | exact h.dir | exact h.dst | exact h.src | exact h.offset | exact h.col | exact h.start | exact h.idx | exact h.more
theorem held_dec (h:Held s.M a b c):Held (decS 200 s).M a b c:=by
  refine ⟨regs_dec h.toRegs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [rd_decS (by decide)]
  all_goals first | exact h.active | exact h.mode | exact h.dst | exact h.src | exact h.col | exact h.start | exact h.off | exact h.limit | exact h.target
theorem Delivered.dec (h:Delivered s.M up a j):Delivered (decS 200 s).M up a j:=by
  unfold Delivered afterDiag at h ⊢
  split_ifs at h ⊢
  · exact held_dec h
  · exact cursor_dec h
  · exact cursor_dec h
  exact ⟨h.1.move (regs_dec h.1.toRegs) (fun _ hi=>rd_decS (by unfold Reg at hi;lia) _),
    (rd_decS (by decide) _).trans h.2⟩
theorem clean_dec (s:St):Clean s.M (decS 200 s).M :=
  fun i hi=>rd_decS (by unfold safe at hi;lia) _
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagNext
section SourceOrdinaryKSDiagPivot
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
def Working (M N:Mem) (up:Bool) (a j k:Nat) :=
  (j=k∧M=N∧Active N up a j∧rd N 6048=0) ∨
  (k<63∧Scan N up a j k∧Sweep M N up a j k)
def entry:=XIR.ite 6048 z4.ir z17.ir
def leave:=XIR.ite 6048 z4.ir z24.ir
def run1 (I:Array Word) (s:St):=decS 200 (semXIR I z40.ir s)
def Final (M N:Mem) (up:Bool) (a j:Nat):=Delivered N up a (j+1)∧Sweep M N up a j 63
theorem launch (h:Working M s.M up a j k) (ha:a≤65472) (hj:j<64) :
    ∃ t,semXIR I z40.ir s=semXIR I leave (semXIR I go.ir t) ∧
      Scan t.M up a j k∧Sweep M t.M up a j k:=by
  have ht:Active s.M up a j:=h.elim (fun g => g.2.2.1) (fun g => g.2.1.act)
  obtain ⟨u,hu,he⟩:=diag_go I ht.toRegs ht.active ht.mode ht.dir ht.dst ht.src ha ht.start
  have hf:Clean s.M u.M:=fun i hi => hu.frame i (by unfold safe at hi;lia)
    (by unfold safe at hi;unfold altered;omega)
  have heq:semXIR I z40.ir s=semXIR I leave (semXIR I go.ir (semXIR I entry u)):=by
    rw [he,z25,Op.ir,semXIR_seq,Op.ir,semXIR_seq]
    rfl
  refine ⟨semXIR I entry u,heq,?_⟩
  unfold entry
  rw [semXIR,hu.frame _ (by decide) (by unfold altered;decide)]
  rcases h with ⟨rfl,rfl,_,hz⟩ | ⟨hk,hs,hg⟩
  · have hv:=ht.move hu.regs (fun _ hi => hu.frame _ (by unfold Reg at hi;lia)
      (by unfold Reg at hi;unfold altered;lia))
    rw [ite_eq_left hz]
    obtain ⟨hv',hw⟩:=start_sweep (I:=I) hv hu.dst ha hj
    exact ⟨hv',hw.before hf⟩
  have hn:rd s.M 6048≠0:=by
    rw [hs.left];intro e
    have:=congrArg BitVec.toNat e
    rw [toNat_toWord (Bounds.diff (by decide))] at this
    change 63-k=0 at this
    lia
  rw [ite_eq_right hn,nop I u hu.regs.inv hu.regs.room hu.regs.zero]
  exact ⟨hs.move hu.regs hu.frame,hg.move hf⟩
theorem tick (h:Working M s.M up a j k) (ha:a≤65472) (hj:j<64) (hl:j≤k) (hk:k≤63) :
    let N:=(run1 I s).M
    if next k=63 then Final M N up a j else Working M N up a j (next k):=by
  obtain ⟨t,he,hs,hg⟩:=launch (I:=I) h ha hj
  let u:=semXIR I go.ir t
  obtain ⟨ht,hv⟩:=sweep_chunk (I:=I) hs hg ha hl hk
  have hu:rd u.M 6048=toWord (63-next k):=ht.left
  rw [run1,he]
  change let N:=(decS 200 (semXIR I leave u)).M
         if next k=63 then Final M N up a j else Working M N up a j (next k)
  rw [leave,semXIR,hu]
  have hx:=ht.act
  have hu':Active u.M up a j:=hx
  by_cases hh:next k=63
  · rw [ite_eq_left hh,hh,ite_eq_left (by decide:toWord (63-63)=0)]
    have hz:rd u.M 6048=0:=by rw [hu,hh];rfl
    obtain ⟨hv',hf⟩:=next_pivot (I:=I) hu' hz ha hj
    rw [hh] at hv
    exact ⟨hv'.dec,(hv.move hf).move (clean_dec _)⟩
  have hl':next k<63:=by unfold next at *;lia
  have hn:toWord (63-next k)≠0:=by
    intro e
    have:=congrArg BitVec.toNat e
    rw [toNat_toWord (Bounds.diff (by decide))] at this
    change 63-next k=0 at this
    lia
  rw [ite_eq_right hh,ite_eq_right hn,nop I u hu'.inv hu'.room hu'.zero]
  exact Or.inr ⟨hl',ht.move (regs_dec (s:=u) hu'.toRegs) (fun _ hi _ => rd_decS (Bounds.apart hi) _),
    hv.move (clean_dec u)⟩
theorem more_ticks (h:Working M s.M up a j k) (ha:a≤65472) (hj:j<64) (hl:j≤k) (hk:k≤63)
    (hn:1≤n) (hr:63-k≤n*24) :
    ∃ r≤n,Final M (ticks I r s).M up a j:=by
  induction n generalizing s k with
  | zero => lia
  | succ n ih =>
    have ht:=tick (I:=I) h ha hj hl hk
    by_cases he:next k=63
    · rw [ite_eq_left he] at ht
      exact ⟨1,by lia,by rw [ticks,iterL,iterL];exact ht⟩
    rw [ite_eq_right he] at ht
    have hx:j≤next k∧next k≤63∧1≤n∧63-next k≤n*24:=by
      unfold next at he ⊢;lia
    obtain ⟨r,hr',hf⟩:=ih ht hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    exact ⟨r+1,by lia,by rw [ticks,iterL];exact hf⟩
theorem pivot (h:Active s.M up a j) (hz:rd s.M 6048=0) (ha:a≤65472) (hj:j<64) :
    ∃ r≤3,Final s.M (ticks I r s).M up a j :=
  more_ticks (k:=j) (Or.inl ⟨rfl,rfl,h,hz⟩) ha hj (le_refl _) (by lia) (by decide) (Nat.le_trans (Nat.sub_le _ _) (by decide))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagPivot
section SourceOrdinaryKSDiagProgress
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
def coefficient (M:Mem) (up:Bool) (a i j:Nat):K :=
  if up∧i<j then A M (atRow up a i) (atRow up a i) else 1
def entryTerm (M N:Mem) (up:Bool) (a i l t:Nat) :=
  A M (atRow up a i) (atRow up a t) * Y N (atRow up a t) l
structure Progress (M N:Mem) (up:Bool) (a j:Nat):Prop where
  frame:Frame (base up a) M N
  solve : ∀ i < 64,∀ l < 96,coefficient M up a i j * Y N (atRow up a i) l +
    ∑ t∈Finset.range (min i j),entryTerm M N up a i l t=Y M (atRow up a i) l
theorem Progress.zero (M:Mem) (up:Bool) (a:Nat):Progress M M up a 0 :=
  ⟨fun _ _ _ => rfl,by intros;simp [coefficient]⟩
theorem Sweep.earlier (h:Sweep N O up a j 63) (ht:i<j) (hj:j<64) (hl:l<96) :
    Y O (atRow up a i) l=Y N (atRow up a i) l:=by
  rw [h.other _ (Nat.lt_trans ht hj) (Nat.ne_of_lt ht) _ hl,ite_eq_right (by omega : ¬(j < i∧i≤63)),add_zero]
theorem Sweep.sum (h:Sweep N O up a j 63) (M:Mem) (i:Nat) (hj:j<64) (hl:l<96) :
    ∑ t∈Finset.range (min i j),entryTerm M O up a i l t =
    ∑ t∈Finset.range (min i j),entryTerm M N up a i l t:=by
  apply Finset.sum_congr rfl
  intro t ht
  have ht':=Finset.mem_range.mp ht
  unfold entryTerm
  rw [h.earlier (by lia) hj hl]
theorem Progress.nonzero (h:Progress M N up a j) (hn:Nonzero M):Nonzero N:=by
  intro i hi;rw [h.frame.entry hi hi];exact hn _ hi
theorem advance_pivot (h:Progress M N up a j) (hn:Nonzero M) (g:Sweep N O up a j 63)
    (ha:a≤65472) (hj:j<64) (hl:l<96) :
    coefficient M up a j (j+1) * Y O (atRow up a j) l=Y N (atRow up a j) l:=by
  have hv:=at_lt up ha hj
  rw [g.pivot _ hl,factor,h.frame.entry hv hv,coefficient]
  cases up
  · simp
  rw [ite_eq_left ⟨rfl,Nat.lt_succ_self _⟩,ite_eq_left rfl,←mul_assoc,mul_inv_cancel₀ (hn _ hv),one_mul]
theorem Progress.advance (h:Progress M N up a j) (hn:Nonzero M) (g:Sweep N O up a j 63)
    (ha:a≤65472) (hj:j<64):Progress M O up a (j+1):=by
  refine ⟨h.frame.trans g.frame,?_⟩
  intro i hi l hl
  have hg:=g.sum M i hj hl
  have he:=h.solve i hi l hl
  rcases lt_trichotomy i j with ht|ht|ht
  · rw [min_eq_left ht.le] at hg he
    rw [min_eq_left (by lia:i≤j+1),hg,g.earlier ht hj hl]
    simpa only [coefficient,ht,show i<j+1 by exact Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _),and_true] using he
  · subst i
    rw [min_self] at hg he
    rw [min_eq_left (by exact Nat.le_add_right _ _:j≤j+1),hg,advance_pivot h hn g ha hj hl]
    simpa [coefficient] using he
  rw [min_eq_right ht.le] at hg he
  rw [min_eq_right (by lia:j+1≤ i),Finset.sum_range_succ,hg,g.other i hi ht.ne' _ hl,
    ite_eq_left ⟨ht,by lia⟩,h.frame.entry (at_lt up ha hi) (at_lt up ha hj),
    coefficient,ite_eq_right (by lia : ¬ (up=true∧i<j+1)),one_mul,entryTerm]
  rw [coefficient,ite_eq_right (by lia : ¬ (up=true∧i<j)),one_mul] at he
  rw [add_add_add_comm,Quad.Tasks.OuterSetup.Geometry.EC.twice,add_zero,he]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagProgress
section SourceOrdinaryKSDiagFinal
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure Reconstruct
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] semXIR run step
theorem reverse_sum (f:Nat→K) (hi:i < 64) :
    (∑ t∈Finset.range 64,if i≤t then f t else 0) =
      f i + ∑ t∈Finset.range (63-i),f (63-t):=by
  let g:=fun t => if i≤t then f t else 0
  change ∑ t∈Finset.range 64,g t=_
  rw [←Finset.sum_range_reflect]
  have he : ∑ t∈Finset.range 64,g (64-1-t) =
      ∑ t∈Finset.range (63-i+1),g (64-1-t):=by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t ht hn
    simp only [Finset.mem_range] at ht hn
    exact ite_eq_right (by omega)
  rw [he,Finset.sum_range_succ,add_comm,show 64-1-(63-i)=i by omega,show g i=f i from ite_eq_left (le_refl _)]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have:=Finset.mem_range.mp ht
  exact ite_eq_left (by omega)
theorem Progress.complete (h:Progress M N up a 64) (hi:i<64) (hl:l<96) :
    diagTerm M N up (base up a) i l=Y M (base up a+i) l:=by
  cases up
  · have he:=h.solve i hi l hl
    simpa [diagTerm,coefficient,entryTerm,atRow,ord,min_eq_left hi.le] using he
  have he:=h.solve (63-i) (Bounds.diff (by decide)) l hl
  rw [diagTerm,ite_eq_left rfl,reverse_sum (fun t => A M (base true a+i) (base true a+t)*Y N (base true a+t) l) hi]
  simpa only [coefficient,entryTerm,atRow,ord,ite_true,show 63-i<64 by exact Bounds.diff (by decide),
    min_eq_left (show 63-i≤64 by exact Nat.le_trans (Nat.sub_le _ _) (by decide)),show 63-(63-i)=i by lia,and_self] using he
theorem iterate (h:Cursor s.M up a a 0 0) (ha:a≤65472)
    (hn:Nonzero s.M) (hj:j≤64) :
    ∃ n≤3*j,Delivered (ticks I n s).M up a j∧Progress s.M (ticks I n s).M up a j:=by
  induction j with
  | zero =>
    refine ⟨0,by decide,?_,?_⟩
    · rw [ticks,iterL,Delivered,ite_eq_right (by decide)]
      exact ⟨⟨h.toRegs,h.active,h.mode,h.dir,h.dst,h.src,h.offset,h.col,h.start,h.idx⟩,h.more⟩
    rw [ticks,iterL]
    exact Progress.zero ..
  | succ j ih =>
    obtain ⟨n,hn',hd,hp⟩:=ih (by lia)
    rw [Delivered,ite_eq_right (by lia:j≠64)] at hd
    obtain ⟨r,hr,he⟩:=pivot (I:=I) hd.1 hd.2 ha (by lia)
    refine ⟨n+r,by lia,?_⟩
    rw [ticks,iterL_add]
    exact ⟨he.1,hp.advance hn he.2 ha (by lia)⟩
theorem diagonal:Diagonal:=by
  intro I s up a h ha hn
  obtain ⟨n,hn',hd,hp⟩:=iterate (I:=I) h (by lia) hn (le_refl 64)
  rw [Delivered,ite_eq_left rfl] at hd
  exact ⟨n,hn',hd,hp.frame,fun _ hi _ hl => hp.complete hi hl⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS.Diag
end SourceOrdinaryKSDiagFinal
section SourceRHSHeader
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
def header:List Prim :=
  [.op .xor 6 6034 3015,.op .xor 7 6035 3015,.op .xor 8 6036 3015,.op .xor 9 6040 3015,
   .op .xor 10 6116 3015,.op .xor 11 6116 3015,.const 24 1,.const 23 12]
theorem head (h:Regs M) (hp:Pointers M a b c) (ho:rd M 6011=1) (hz:rd M 5160=0) :
    let N:=runPrims header M
    Flux M N∧Begins N a b c:=by
  have hr:=h.room
  have hf:Flux M (runPrims header M):=by
    refine Flux.make h (inv_runPrims (by simp +decide [header]) h.inv) (size_runPrims ..) ?_
    intro k hk
    have:=(stay_rng hk).1
    simp (disch:=omega) only [header,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  refine ⟨hf,⟨hf.regs,(hf.frame _ (by unfold stay stable;exact .inl (.inr (.inr (by decide))))).trans ho,
    (hf.frame _ (by unfold stay stable;exact .inl (.inr (.inr (by decide))))).trans hz,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals
    simp (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hr;decide))) only
      [header,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,h.pitch,h.stride,
        hp.left,hp.right,hp.dst,show ∀ w:Word,XOp.xor.eval w 0=w by intro w;exact BitVec.xor_zero]
    try rfl
def gate (I:Array Word) (s:St):=semXIR I initialPhase s
theorem gate_ok (I:Array Word) (h:Regs s.M) :
    Flux s.M (gate I s).M∧rd (gate I s).M 5003=if rd s.M 6102=1 then 1 else 0:=by
  have hr:=h.room
  refine ⟨Flux.make h (inv_sem I (by simp +decide [initialPhase,WF]) h.inv) (size_sem ..)
    (fun k hk => rd_set_ne (stay_rng hk).2.1.symm),?_⟩
  simp (disch:=(refine Nat.lt_of_lt_of_le ?_ hr;decide)) only [gate,initialPhase,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,h.one,XOp.eval]
theorem control_aux (I:Array Word) (p q w r:XIR) (hz:rd s.M 5160=0) :
    decS 200 (semXIR I (.seq (.seq (.ite 5160 p q) w) r) s)=
      decS 200 (semXIR I r (semXIR I w (semXIR I q s))):=by
  rw [semXIR_seq,semXIR_seq,semXIR_ite,hz,ite_eq_left rfl]
theorem control (I:Array Word) (hz:rd s.M 5160=0) :
    decS 200 (semXIR I z38.ir s)=halfTick I (semXIR I z36.ir s):=
  control_aux I z28.ir z36.ir worker rear hz
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSHeader
section SourceRHSBump
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
def tileTail:=XIR.seq (.blk [.const 6012 1,.op .add 6107 6107 5216,.op .eq 6018 6107 5248])
    (.ite 6018 z30.ir z4.ir)
def heldTail:=XIR.seq (.blk [.const 6012 1,.op .add 6304 6304 5216,.op .eq 6018 6304 6116])
    (.ite 6018 z34.ir z4.ir)
def tileA (b r l:Nat):=if l+16=48∧r+32=64 then b+64 else b
def tileR (r l:Nat):=if l+16=48 then (if r+32=64 then 0 else r+32) else r
def nextL (l:Nat):=if l+16=48 then 0 else l+16
def here (k:Nat):=stable k∨pointers k
structure Bump (M N:Mem):Prop where
  regs:Regs N
  keep : ∀ k,here k→ rd N k=rd M k
theorem Bump.make (h:Regs M) (hi:Inv N) (hs:N.size=M.size)
    (hf : ∀ k,here k→ rd N k=rd M k):Bump M N :=
  ⟨h.by_const hi hs (fun _ hk => hf _ (.inl (.inl hk))),hf⟩
theorem eqnat {a b:Nat} (ha:a < 2^64) (hb:b < 2^64) :
    XOp.eq.eval (toWord a) (toWord b)=if a=b then 1 else 0:=by
  have he:toWord a=toWord b↔a=b:=⟨fun e => by
    simpa only [toNat_toWord ha,toNat_toWord hb] using congrArg BitVec.toNat e,fun e => e ▸ rfl⟩
  simp only [XOp.eval,he]
theorem near (hk:here k):k≠6012∧k≠6017∧k≠6018∧k≠6102∧k≠6104∧k≠6106 ∧
    k≠6107∧k≠6303∧k≠6304∧k≠6307:=by
  split_ands <;> rintro rfl <;> revert hk <;>
    unfold here stable safe central protectedReg Adjoint.constReg pointers <;> decide
def nextTail (b r l:Nat) (N:Mem) :=
  rd N 6104=toWord (tileA b r l)∧rd N 6106=toWord (tileR r l)∧rd N 6107=toWord (nextL l)
set_option maxHeartbeats 1400000 in
theorem bumpTile (I:Array Word) (h:Regs s.M) (hb:rd s.M 6104=toWord b)
    (hr:rd s.M 6106=toWord r) (hl:rd s.M 6107=toWord l) (hu:l≤32) (hv:r≤32) :
    let N:=(semXIR I tileTail s).M
    Bump s.M N∧nextTail b r l N ∧
      ∀ k,k=6102∨k=6103∨k=6105→ rd N k=rd s.M k:=by
  have hs:=h.room
  have hx:=eqnat (by lia:l+16 < 2^64) (by decide:48 < 2^64)
  have hy:=eqnat (by lia:r+32 < 2^64) (by decide:64 < 2^64)
  refine ⟨Bump.make h (inv_sem _ (by simp +decide [tileTail,z30,z29,z4,Op.ir,WF]) h.inv)
    (size_sem ..) ?_,⟨?_,?_,?_⟩,?_⟩
  case' refine_1 =>
    intro k hk
    obtain ⟨h12,h17,h18,h2,h4,h6,h7,h03,h04,h07⟩:=near hk
  case' refine_5 => rintro k (rfl|rfl|rfl)
  all_goals
    by_cases he:l+16=48 <;> by_cases hm:r+32=64 <;>
      simp +decide (disch:=first
        | decide | (apply Ne.symm;assumption)
        | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
        [tileTail,z30,z29,z4,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
          hr,hl,hb,h.sixteen,h.halfBlock,h.stepR,h.slice,h.block,add_toWord,hx,hy,he,hm,
          tileA,tileR,nextL,ite_true,ite_false,true_and,false_and]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSBump
section SourceRHSHeld
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
def heldA (a b l:Nat):=if l+16=48∧b+64=65536 then a+32 else a
def heldB (b l:Nat):=if l+16=48 then (if b+64=65536 then 0 else b+64) else b
def nextHeld (a b l:Nat) (N:Mem) :=
  rd N 6303=toWord (heldA a b l)∧rd N 6307=toWord (heldB b l) ∧
    rd N 6304=toWord (nextL l)∧rd N 6102=(if heldA a b l=16096 then 3 else 2)
set_option maxHeartbeats 3500000 in
theorem bumpHeld (I:Array Word) (h:Regs s.M) (ha:rd s.M 6303=toWord a)
    (hb:rd s.M 6307=toWord b) (hl:rd s.M 6304=toWord l) (hm:rd s.M 6102=2)
    (hn:rd s.M 6302=toWord 16096)
    (hu:l≤32) (hv:b≤65472) (hw:a≤16064) :
    let N:=(semXIR I heldTail s).M
    Bump s.M N∧nextHeld a b l N ∧
      ∀ k,k=6300∨k=6301∨k=6302→ rd N k=rd s.M k:=by
  have hs:=h.room
  have ht:rd s.M 6116=toWord 48:=h.stride
  have hx:=eqnat (by lia:l+16 < 2^64) (by decide:48 < 2^64)
  have hy:=eqnat (by lia:b+64 < 2^64) (by decide:65536 < 2^64)
  have hz:=eqnat (by lia:a+32 < 2^64) (by decide:16096 < 2^64)
  have hw':a≠16096:=by exact Nat.ne_of_lt (Nat.lt_of_le_of_lt hw (by decide))
  refine ⟨Bump.make h (inv_sem _ (by simp +decide [heldTail,z34,z33,z32,z4,Op.ir,WF]) h.inv)
    (size_sem ..) ?_,⟨?_,?_,?_,?_⟩,?_⟩
  case' refine_1 =>
    intro k hk
    obtain ⟨h12,h17,h18,h2,h4,h6,h7,h03,h04,h07⟩:=near hk
  case' refine_6 => rintro k (rfl|rfl|rfl)
  all_goals
    by_cases he:l+16=48 <;> by_cases hg:b+64=65536 <;> by_cases hh:a+32=16096 <;>
      simp +decide (disch:=first
        | decide | (apply Ne.symm;assumption)
        | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
        [heldTail,z34,z33,z32,z4,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
          ha,hl,hb,hm,ht,hn,h.sixteen,h.halfBlock,h.dim,h.block,add_toWord,hx,hy,hz,he,hg,hh,hw',
          heldA,heldB,nextL,ite_true,ite_false,true_and,false_and]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSHeld
section SourceRHSSupply
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct Work.Tri.Writer
def supplied (I:Array Word) (headOps:List Prim) (s:St) :=
  semXIR I adv (writeNine I (semXIR I (.blk headOps) s))
theorem advance_ok (I:Array Word) (h:Regs t.M) (hp:Pointers t.M a b c) :
    Flux t.M (semXIR I adv t).M∧Pointers (semXIR I adv t).M a b c:=by
  have hi:Inv (semXIR I adv t).M:=inv_sem I (by simp +decide [adv,WF]) h.inv
  have hf (k:Nat) (hk:k≠6027):rd (semXIR I adv t).M k=rd t.M k:=by
    simp only [adv,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne hk.symm]
  exact ⟨Flux.make h hi (size_sem ..) (fun k hk => hf k (stay_rng hk).2.2.1),
    hp.move (fun k hk => hf k (by unfold pointers at hk;exact Bounds.above hk.1))⟩
theorem supply (I:Array Word) (ops:List Prim) (h:Flux s.M (runPrims ops s.M))
    (hx:rd (runPrims ops s.M) 6027=toWord 6400) (hp:Pointers (runPrims ops s.M) a b c) :
    let N:=(supplied I ops s).M
    Flux s.M N∧Pointers N a b c:=by
  let u:=semXIR I (.blk ops) s
  let t:=writeNine I u
  obtain ⟨ht,ht'⟩:=send (s:=u) I h.regs hp hx
  obtain ⟨hu,hu'⟩:=advance_ok (t:=t) I ht.regs ht'
  exact ⟨(h.comp ht).comp hu,hu'⟩
def protectedIndex (k:Nat):=stable k∨(6102≤k∧k≤6107)∨(6300≤k∧k≤6307)
def steady (k:Nat):=safe k∨k=6011∨k=5160∨k=6080∨k=6048
theorem unaltered (hk:stable k):¬altered k:=by
  rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> revert hk <;>
    unfold stable safe central protectedReg Adjoint.constReg <;> decide
theorem steady_bound (hk:steady k):256≤k ∧ ¬altered k∧stable k:=
  ⟨Nat.le_trans (by decide) (stay_rng (.inl (.inr hk))).1,unaltered (.inr hk),.inr hk⟩
theorem stable_vital (hk:stable k):k=6011∨k=5160∨vital0 k∨65536≤k:=by
  by_cases h1:k=6011
  · exact .inl h1
  by_cases h2:k=5160
  · exact .inr (.inl h2)
  rcases lt_or_ge k 65536 with h|h
  · exact .inr (.inr (.inl ⟨⟨(stay_rng (.inl hk)).1,h,unaltered hk,h2⟩,h1⟩))
  exact .inr (.inr (.inr h))
theorem Bump.pass (h:Bump M N) (hp:Pointers M a b c) :
    Pointers N a b c:=hp.move (fun k hk => h.keep k (.inr hk))
theorem Bump.post (h:Bump M N) (g:Flux O M) (k) (hk:stable k) :
    rd N k=rd O k:=(h.keep k (.inl hk)).trans (g.frame k (.inl hk))
def loadedAt (I:Array Word) (t:St):=semXIR I (.blk header) t
theorem Bump.load (I:Array Word) (h:Bump M s.M) (g:Flux O M) (hp:Pointers M a b c)
    (ho:rd O 6011=1) (hz:rd O 5160=0) :
    let N:=runPrims header s.M
    Flux s.M N∧Begins N a b c:=by
  exact RHS.head h.regs (h.pass hp) ((h.post g 6011 (by unfold stable;exact .inr (.inr (by decide)))).trans ho)
    ((h.post g 5160 (by unfold stable;exact .inr (.inr (by decide)))).trans hz)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSSupply
section SourceRHSAddress
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
def tileInit:List Prim :=
  [.op .add 6013 6108 6106,.op .mul 6034 6013 6040,.op .add 6034 6034 6000,
   .op .shr 6052 6109 3006,.op .add 6034 6034 6052,.op .mul 6035 6109 6116,
   .op .add 6035 6035 6101,.op .mul 6036 6013 6116,.op .add 6036 6036 6101,
   .op .add 6035 6035 6107,.op .add 6036 6036 6107,.op .xor 6027 5001 3015]
theorem tileCompute (M:Mem) (hs:2^34≤M.size) :
    let N:=runPrims tileInit M
    let u:=XOp.add.eval (rd M 6108) (rd M 6106)
    rd N 6034=XOp.add.eval (XOp.add.eval (XOp.mul.eval u (rd M 6040)) (rd M 6000))
      (XOp.shr.eval (rd M 6109) (rd M 3006)) ∧
    rd N 6035=XOp.add.eval (XOp.add.eval (XOp.mul.eval (rd M 6109) (rd M 6116)) (rd M 6101)) (rd M 6107) ∧
    rd N 6036=XOp.add.eval (XOp.add.eval (XOp.mul.eval u (rd M 6116)) (rd M 6101)) (rd M 6107) ∧
    rd N 6027=XOp.xor.eval (rd M 5001) (rd M 3015):=by
  have h:Static.known M (fun i => some (rd M i)):=fun i _ he => Option.some.inj he
  have h1:=h.block tileInit (by
    intro p hp
    have hle:p.dst < 65536 :=
      (show ∀ p∈tileInit,p.dst < 65536 by decide +kernel) p hp
    lia)
  exact ⟨h1.get rfl,h1.get rfl,h1.get rfl,h1.get rfl⟩
theorem tileHead (h:Regs M) (ha:rd M 6108=toWord a)
    (hr:rd M 6106=toWord r) (hb:rd M 6109=toWord b)
    (hl:rd M 6107=toWord l) (hu:b≤65472) :
    let N:=runPrims tileInit M
    Flux M N∧rd N 6027=toWord 6400 ∧
      Pointers N (matrixBase+32768*(a+r)+b/2) (solutionBase+48*b+l)
        (solutionBase+48*(a+r)+l):=by
  have hs:=h.room
  have h₁:rd M 3006=toWord 1:=h.one
  have h₂:rd M 6116=toWord 48:=h.stride
  have h₃:XOp.shr.eval (toWord b) (toWord 1)=toWord (b/2):=shr_toWord (Nat.lt_of_le_of_lt hu (by decide)) (by decide)
  have hg:=tileCompute M hs
  simp only [ha,hr,hb,hl,h₁,h₂,h₃,h.pitch,h.matrix,h.sol,h.grid,h.zero,add_toWord,mul_toWord,
    show ∀ w:Word,XOp.xor.eval w 0=w by intro w;exact BitVec.xor_zero] at hg
  refine ⟨Flux.make h (inv_runPrims (by simp +decide [tileInit]) h.inv)
    (size_runPrims ..) ?_,hg.2.2.2,⟨?_,?_,?_⟩⟩
  · intro k hk
    have hx:=stay_rng hk
    unfold pointers at hx
    exact rd_runPrims_of_not_writes (by simp [tileInit,Prim.dst];lia) M
  · rw [hg.1];congr 1;lia
  · rw [hg.2.1];congr 1;lia
  · rw [hg.2.2.1];congr 1;lia
def separateInit:List Prim :=
  [.op .add 6013 6301 6303,.op .mul 6034 6013 6040,.op .add 6034 6034 6000,
   .op .shr 6052 6307 3006,.op .add 6034 6034 6052,.op .mul 6035 6307 6116,
   .op .add 6035 6035 6101,.op .mul 6036 6303 6116,.op .add 6036 6036 6300,
   .op .add 6035 6035 6304,.op .add 6036 6036 6304,.op .xor 6027 5001 3015]
theorem separateCompute (M:Mem) (hs:2^34≤M.size) :
    let N:=runPrims separateInit M
    let u:=XOp.add.eval (rd M 6301) (rd M 6303)
    rd N 6034=XOp.add.eval (XOp.add.eval (XOp.mul.eval u (rd M 6040)) (rd M 6000))
      (XOp.shr.eval (rd M 6307) (rd M 3006)) ∧
    rd N 6035=XOp.add.eval (XOp.add.eval (XOp.mul.eval (rd M 6307) (rd M 6116)) (rd M 6101)) (rd M 6304) ∧
    rd N 6036=XOp.add.eval (XOp.add.eval (XOp.mul.eval (rd M 6303) (rd M 6116)) (rd M 6300)) (rd M 6304) ∧
    rd N 6027=XOp.xor.eval (rd M 5001) (rd M 3015):=by
  have h:Static.known M (fun i => some (rd M i)):=fun i _ he => Option.some.inj he
  have h1:=h.block separateInit (by
    intro p hp
    have hle:p.dst < 65536 :=
      (show ∀ p∈separateInit,p.dst < 65536 by decide +kernel) p hp
    lia)
  exact ⟨h1.get rfl,h1.get rfl,h1.get rfl,h1.get rfl⟩
theorem separateHead (h:Regs M) (ha:rd M 6301=toWord 68096)
    (hr:rd M 6303=toWord r) (hb:rd M 6307=toWord b)
    (hl:rd M 6304=toWord l) (hh:rd M 6300=toWord Tiny.origin) (hu:b≤65472) :
    let N:=runPrims separateInit M
    Flux M N∧rd N 6027=toWord 6400 ∧
      Pointers N (matrixBase+32768*(68096+r)+b/2) (solutionBase+48*b+l)
        (Tiny.origin+48*r+l):=by
  have hs:=h.room
  have h₁:rd M 3006=toWord 1:=h.one
  have h₂:rd M 6116=toWord 48:=h.stride
  have h₃:XOp.shr.eval (toWord b) (toWord 1)=toWord (b/2):=shr_toWord (Nat.lt_of_le_of_lt hu (by decide)) (by decide)
  have hg:=separateCompute M hs
  simp only [ha,hr,hb,hl,h₁,h₂,h₃,hh,h.pitch,h.matrix,h.sol,h.grid,h.zero,add_toWord,mul_toWord,
    show ∀ w:Word,XOp.xor.eval w 0=w by intro w;exact BitVec.xor_zero] at hg
  refine ⟨Flux.make h (inv_runPrims (by simp +decide [separateInit]) h.inv)
    (size_runPrims ..) ?_,hg.2.2.2,⟨?_,?_,?_⟩⟩
  · intro k hk
    have hx:=stay_rng hk
    unfold pointers at hx
    exact rd_runPrims_of_not_writes (by simp [separateInit,Prim.dst];lia) M
  · rw [hg.1];congr 1;lia
  · rw [hg.2.1];congr 1;lia
  · rw [hg.2.2.1];congr 1;lia
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSAddress
section SourceRHSFeed
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct Work.Tri.Writer
theorem split_adv (I:Array Word) (p:Prim) (ps:List Prim) (s:St) :
    semXIR I (.blk (.op .add 6027 6027 3006 :: p :: ps)) s=semXIR I (.blk (p::ps)) (semXIR I adv s):=by
  simp only [adv,semXIR,runPrims_cons,runPrims_nil]
attribute [local irreducible] semXIR runPrims
theorem tile_eq (I:Array Word) (s:St) :
    semXIR I z31.ir s=semXIR I tileTail (supplied I tileInit s):=by
  simp only [z31,Op.ir,semXIR_seq,tileTail,supplied,writeNine,regsOut,save,advWrite,write,split_adv]
  rfl
theorem separate_eq (I:Array Word) (s:St) :
    semXIR I z35.ir s=semXIR I heldTail (supplied I separateInit s):=by
  simp only [z35,Op.ir,semXIR_seq,heldTail,supplied,writeNine,regsOut,save,advWrite,write,split_adv]
  rfl
theorem heldDispatch (I:Array Word) (h:Held s.M a b l) :
    ∃ t:St,Held t.M a b l∧Work.Same s.M t.M ∧
      (∀ k,safe k→ rd t.M k=rd s.M k)∧semXIR I z40.ir s=semXIR I z38.ir t:=by
  let t:=semXIR I pre s
  have hs:=h.room
  have hg:rd (semXIR I initialPhase s).M 5003=0:=by
    simp (disch:=refine Bounds.below hs ?_;decide) only [initialPhase,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,
      h.mode,h.one,XOp.eval];rfl
  have he:t=semXIR I z11.ir (semXIR I initialPhase s):=by
    unfold t pre
    rw [semXIR_seq,semXIR,hg,ite_eq_left rfl]
  have hf (k) (hk:2560≤k) (hx : ¬altered k):rd t.M k=rd s.M k:=by
    unfold altered at hx
    rw [he]
    simp (disch:=omega) only [z11,Op.ir,initialPhase,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have hr:=h.toRegs.stable (N:=t.M) (by
    rw [he];exact inv_sem _ (by simp +decide [z11,Op.ir,WF])
      (inv_sem _ (by simp +decide [initialPhase,WF]) h.inv)) (size_sem ..) hf
  have ht:Held t.M a b l:=by
    refine ⟨hr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hf _ (by decide) (by unfold altered;decide)]
    all_goals first | exact h.active | exact h.mode | exact h.dst | exact h.src | exact h.col |
      exact h.start | exact h.off | exact h.limit | exact h.target
  have hw:rd t.M 6018=0:=by
    rw [he]
    simp (disch:=first | decide | ((try simp only [size_sem]);refine Bounds.below hs ?_;decide)) only
      [z11,Op.ir,semXIR,runPrims_nil,runPrims_cons,Prim.run,rd_set_self]
  refine ⟨t,ht,fun _ hk => hf _ (Nat.le_trans (by decide) hk) (by unfold altered;omega),
    fun _ hk => hf _ (by unfold safe at hk;omega) (by unfold safe at hk;unfold altered;omega),?_⟩
  rw [z40,Op.ir,semXIR,h.active,ite_eq_right (by decide : ¬(1:Word)=0)]
  change semXIR I (.seq pre (.seq (.ite 5160 z11.ir z4.ir) (.ite 6018 z25.ir z38.ir))) s=_
  rw [semXIR_seq,semXIR_seq]
  change semXIR I _ (semXIR I (.ite 5160 z11.ir z4.ir) t)=_
  rw [semXIR,semXIR,ht.start,ite_eq_left rfl,nop I _ hr.inv hr.room hr.zero,hw,ite_eq_left rfl]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSFeed
section SourceRHSLaunch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
def Heap (M N:Mem) := ∀ k,safe k→ rd N k=rd M k
theorem Heap.same (h:Heap M N):Work.Same M N :=
  fun k hk => h _ (by unfold safe;exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hk)))))))
theorem Heap.comp (h:Heap M N) (g:Heap N O):Heap M O :=
  fun k hk => (g k hk).trans (h k hk)
theorem Flux.heap (h:Flux M N):Heap M N :=
  fun k hk => h.frame _ (.inl (.inr (.inl hk)))
theorem Bump.heap (h:Bump M N):Heap M N :=
  fun k hk => h.keep _ (.inl (.inr (.inl hk)))
theorem Prep.again (h:Prep M N up a b) (g:Cursor M up a b r l):Cursor N up a b r l:=by
  refine ⟨h.regs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [h.frame _ (by decide) (by unfold altered;decide)]
  all_goals first | exact g.active | exact g.mode | exact g.dir | exact g.dst | exact g.src | exact g.offset | exact g.col | exact g.start | exact g.idx | exact g.more
theorem Flux.tile (h:Flux M N) (g:Cursor M up a b r l):Cursor N up a b r l:=by
  refine ⟨h.regs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [h.frame _ (by unfold stay stable moveReg safe central protectedReg Adjoint.constReg;decide)]
  all_goals first | exact g.active | exact g.mode | exact g.dir | exact g.dst | exact g.src | exact g.offset | exact g.col | exact g.start | exact g.idx | exact g.more
theorem Flux.held (h:Flux M N) (g:Held M a b l):Held N a b l:=by
  refine ⟨h.regs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [h.frame _ (by unfold stay stable moveReg safe central protectedReg Adjoint.constReg;decide)]
  all_goals first | exact g.active | exact g.mode | exact g.dst | exact g.src | exact g.col |
    exact g.start | exact g.off | exact g.limit | exact g.target
attribute [local irreducible] semXIR runPrims
theorem tickOf (he:semXIR I z40.ir s=semXIR I z38.ir t)
    (hz:rd t.M 5160=0) (h:rd (gate I t).M 5003=if rd t.M 6102=1 then 1 else 0) :
    ticks I 3 s=run3 I (loadedAt I (if rd t.M 6102=1 then
      semXIR I tileTail (supplied I tileInit (gate I t)) else
      semXIR I heldTail (supplied I separateInit (gate I t)))):=by
  change tick I (tick I (decS 200 (semXIR I z40.ir s)))=_
  rw [he,control I hz]
  have hg:semXIR I z36.ir t=loadedAt I (semXIR I (.ite 5003 z31.ir z35.ir) (gate I t)):=by
    simp only [loadedAt,gate,z36,Op.ir,semXIR_seq]
    rfl
  rw [hg,semXIR,h,run3]
  by_cases hc:rd t.M 6102=1
  · rw [if_pos hc,if_neg (by decide : ¬(1:Word)=0),tile_eq,if_pos hc]
  · rw [if_neg hc,if_pos rfl,separate_eq,if_neg hc]
theorem loadedAt_eq (I:Array Word) (s:St):(loadedAt I s).M=runPrims header s.M:=by
  rw [loadedAt,semXIR]
structure Launch (I:Array Word) (s t:St) (x y z:Nat):Prop where
  starts:Begins t.M x y z
  mem:Heap s.M t.M
  run:ticks I 3 s=run3 I t
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSLaunch
section SourceRHSTile
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
attribute [local irreducible] semXIR runPrims supplied loadedAt
def lhs (i b:Nat):=matrixBase+32768*i+b/2
def dest (c i l:Nat):=c+48*i+l
theorem fireTile (I:Array Word) (h:Cursor s.M up a b r l) (ha:a≤65472) (hb:b < a)
    (hr:r≤32) (hl:l≤32) :
    ∃ t,Launch I s t (lhs (base up a+r) (base up b)) (dest solutionBase (base up b) l)
      (dest solutionBase (base up a+r) l) ∧
      Cursor t.M up a (tileA b r l) (tileR r l) (nextL l):=by
  obtain ⟨p,hp,he⟩:=dispatch I h.toRegs h.active h.mode h.dir h.dst h.src ha (by lia) h.start
  rw [ite_eq_right (by exact Nat.ne_of_gt hb : ¬a=b)] at he
  have hp':=hp.again h
  have hh:Heap s.M p.M:=fun k hk =>
    hp.frame _ (steady_bound (.inl hk)).1 (steady_bound (.inl hk)).2.1
  let q:=gate I p
  obtain ⟨hq,hq'⟩:=gate_ok (s:=p) I hp.regs
  have hc:Cursor q.M up a b r l:=hq.tile hp'
  have hw:=tickOf he hp'.start hq'
  rw [ite_eq_left hp'.mode] at hw
  obtain ⟨hi,hx,hy⟩:=tileHead (M:=q.M) hc.toRegs
    ((hq.frame 6108 (by right;unfold moveReg;decide)).trans hp.dst)
    hc.offset ((hq.frame 6109 (by right;unfold moveReg;decide)).trans hp.src) hc.col
    (by unfold base;split <;> lia)
  let t:=supplied I tileInit q
  obtain ⟨ht,hz⟩:=supply (s:=q) I tileInit hi hx hy
  have ht':Cursor t.M up a b r l:=ht.tile hc
  let u:=semXIR I tileTail t
  obtain ⟨hu,⟨hb',hr',hl'⟩,hf⟩:=bumpTile (s:=t) I ht'.toRegs ht'.src ht'.offset ht'.col hl hr
  have hg (k) (hk:stable k):rd u.M k=rd t.M k:=hu.keep _ (.inl hk)
  have hu':Cursor u.M up a (tileA b r l) (tileR r l) (nextL l) :=
    ⟨hu.regs,(hg 6011 (by unfold stable;exact .inr (.inr (by decide)))).trans ht'.active,
     (hf _ (by decide)).trans ht'.mode,(hf _ (by decide)).trans ht'.dir,
     (hf _ (by decide)).trans ht'.dst,hb',hr',hl',
     (hg 5160 (by unfold stable;exact .inr (.inr (by decide)))).trans ht'.start,(hg 6080 (by unfold stable;exact .inr (.inr (by decide)))).trans ht'.idx,
     (hg 6048 (by unfold stable;exact .inr (.inr (by decide)))).trans ht'.more⟩
  obtain ⟨hv,hv'⟩:=RHS.head hu.regs (hu.pass hz) hu'.active hu'.start
  refine ⟨loadedAt I u,⟨?_,?_,hw⟩,?_⟩
  · rw [loadedAt_eq];exact hv'
  · rw [loadedAt_eq];exact ((((hh.comp hq.heap).comp ht.heap).comp hu.heap).comp hv.heap)
  · rw [loadedAt_eq];exact hv.tile hu'
theorem Finished.tile {B:Nat→Nat→K} (h:Finished M N x z B)
    (g:Cursor M up a b r l):Cursor N up a b r l:=by
  refine ⟨h.regs,?_,?_,?_,?_,?_,?_,?_,h.sub,?_,?_⟩
  · rw [h.on,stopped,g.mode];decide
  all_goals rw [h.keep _ (by unfold vital0 vital altered;decide)]
  all_goals first | exact g.mode | exact g.dir | exact g.dst | exact g.src | exact g.offset | exact g.col | exact g.idx | exact g.more
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSTile
section SourceRHSResidual
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
attribute [local irreducible] semXIR runPrims supplied loadedAt
structure Halt (M:Mem):Prop extends Regs M where
  off:rd M 6011=0
def going (M:Mem) (a b l:Nat):=if a=16096 then Halt M else Held M a b l
def queued (M:Mem) (a b l:Nat):=if a=16096 then rd M 6102=3 else Held M a b l
theorem fireHeld (I:Array Word) (h:Held s.M a b l) (ha:a≤16064) (hb:b≤65472)
    (hl:l≤32) :
    ∃ t,Launch I s t (lhs (68096+a) b) (dest solutionBase b l)
      (dest Tiny.origin a l)∧queued t.M (heldA a b l) (heldB b l) (nextL l):=by
  obtain ⟨p,hp,_,hh,he⟩:=heldDispatch I h
  have hh':Heap s.M p.M:=hh
  let q:=gate I p
  obtain ⟨hq,hq'⟩:=gate_ok (s:=p) I hp.toRegs
  have hc:Held q.M a b l:=hq.held hp
  have hw:=tickOf he hp.start hq'
  rw [ite_eq_right (by rw [hp.mode];decide)] at hw
  obtain ⟨hi,hx,hy⟩:=separateHead hc.toRegs hc.off hc.dst hc.src hc.col hc.target hb
  let t:=supplied I separateInit q
  obtain ⟨ht,hz⟩:=supply (s:=q) I separateInit hi hx hy
  have ht':Held t.M a b l:=ht.held hc
  let u:=semXIR I heldTail t
  obtain ⟨hu,⟨ha',hb',hl',hm⟩,hf⟩ :=
    bumpHeld (s:=t) I ht'.toRegs ht'.dst ht'.src ht'.col ht'.mode ht'.limit hl hb ha
  have ho:rd u.M 6011=1:=(hu.keep _ (by left;unfold stable;exact .inr (.inr (by decide)))).trans ht'.active
  have hs:rd u.M 5160=0:=(hu.keep _ (by left;unfold stable;exact .inr (.inr (by decide)))).trans ht'.start
  obtain ⟨hv,hv'⟩:=RHS.head hu.regs (hu.pass hz) ho hs
  refine ⟨loadedAt I u,⟨?_,?_,hw⟩,?_⟩
  · rw [loadedAt_eq];exact hv'
  · rw [loadedAt_eq];exact ((((hh'.comp hq.heap).comp ht.heap).comp hu.heap).comp hv.heap)
  · rw [loadedAt_eq,queued]
    split
    next he => exact (hv.frame 6102 (by right;unfold moveReg;decide)).trans (hm.trans (ite_eq_left he))
    next he =>
      exact hv.held ⟨hu.regs,ho,hm.trans (ite_eq_right he),ha',hb',hl',hs,
        (hf _ (by decide)).trans ht'.off,(hf _ (by decide)).trans ht'.limit,(hf _ (by decide)).trans ht'.target⟩
theorem Finished.held {B:Nat→Nat→K} (h:Finished M N x z B)
    (g:queued M a b l):going N a b l:=by
  unfold queued at g;unfold going
  split at g
  next he =>
    rw [ite_eq_left he];exact ⟨h.regs,by rw [h.on,stopped,g,ite_eq_left rfl]⟩
  next he =>
    rw [ite_eq_right he]
    refine ⟨h.regs,?_,?_,?_,?_,?_,h.sub,?_,?_,?_⟩
    · rw [h.on,stopped,g.mode];decide
    all_goals rw [h.keep _ (by unfold vital0 vital altered;decide)]
    all_goals first | exact g.mode | exact g.dst | exact g.src | exact g.col | exact g.off | exact g.limit | exact g.target
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSResidual
section SourceRHSStripe
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Work
attribute [local irreducible] semXIR ticks run3
variable {o:Nat}
def R (M:Mem) (c i l:Nat):=eval32 (lane M (c+48*i) l)
def dProd (M:Mem) (i b l:Nat) :=
  ∑ q∈Finset.range 64,A M i (b+q) * Y M (b+q) l
structure Strip (M N:Mem) (c o a b l:Nat):Prop where
  frame : ∀ k,safe k→Outside (dest c a l) 48 32 k→ rd N k=rd M k
  eqn : ∀ i < 32,∀ j < 32,
    R N c (a+i) (2*l+j)=R M c (a+i) (2*l+j) + dProd M (o+(a+i)) b (2*l+j)
theorem lane_off (M:Mem) (c l j:Nat):lane M (c+l) j=lane M c (2*l+j):=by
  unfold lane
  rw [show (2*l+j)/2=l+j/2 by lia,show (2*l+j)%2=j%2 by lia,Nat.add_assoc]
theorem heapLane (h:Heap M N) (hc:65536≤c) (j:Nat):lane N c j=lane M c j:=by
  unfold lane;rw [h _ (by unfold safe;lia)]
theorem stripB (h:Heap M N) (b l:Nat):Grid N (dest solutionBase b l) 48
    (fun i j => Y M (b+i) (2*l+j)):=by
  intro i _ j _
  unfold Y dest
  rw [show solutionBase+48*b+l+i*48=solutionBase+48*(b+i)+l by lia,lane_off,
    heapLane h (by unfold solutionBase;exact Bounds.step (by decide))]
theorem stripA (h:Heap M N) (o a i:Nat) (hb:b%2=0) (j:Nat) :
    leftValues N (lhs (o+a) b + i*32768) j=A M (o+(a+i)) (b+j):=by
  unfold leftValues lhs A
  rw [show matrixBase+32768*(o+a)+b/2+i*32768=matrixBase+32768*(o+(a+i))+b/2 by lia,
      lane_off,show 2*(b/2)+j=b+j by lia,heapLane h (by unfold matrixBase;exact Bounds.step (by decide))]
theorem stripC (M:Mem) (c a i l j:Nat) :
    eval32 (lane M (dest c a l + i*48) j)=R M c (a+i) (2*l+j):=by
  unfold dest R
  rw [show c+48*a+l+i*48=c+48*(a+i)+l by lia,lane_off]
theorem Launch.strip (h:Launch I s t (lhs (o+a) b) (dest solutionBase b l) (dest c a l))
    (ha:o+a≤84160) (hb:b≤65472) (hl:l≤32) (he:b%2=0)
    (hc:7200000000≤c) (hd:c≤solutionBase) :
    Finished t.M (ticks I 3 s).M (lhs (o+a) b) (dest c a l) (fun i j => Y s.M (b+i) (2*l+j)) ∧
      Strip s.M (ticks I 3 s).M c o a b l:=by
  have hp:Place (lhs (o+a) b) (dest c a l):=by
    unfold dest lhs matrixBase;unfold solutionBase at hd;constructor <;> omega
  rw [h.run]
  have hf:=issue I h.starts hp (by unfold dest solutionBase;exact Bounds.offset (by decide))
    (by unfold dest solutionBase;omega) (stripB h.mem b l)
  refine ⟨hf,⟨?_,?_⟩⟩
  · intro k hk hv
    apply Eq.trans _ (h.mem _ hk)
    by_cases hn:65536≤k
    · exact hf.done.keep _ hn hv
    exact hf.keep _ (by unfold safe at hk;unfold vital0 vital altered;omega)
  intro i hi j hj
  have hh:=hf.done.out i hi j hj
  rw [stripC,stripC] at hh
  have hs:R t.M c (a+i) (2*l+j)=R s.M c (a+i) (2*l+j):=by
    unfold R;rw [heapLane h.mem (Nat.le_trans (by decide) (Bounds.step hc))]
  rw [hh,hs,dProd,← Fin.sum_univ_eq_sum_range,product]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [stripA h.mem _ _ _ he]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSStripe
section SourceRHSAction
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
variable {o:Nat}
def Keep (M N:Mem) (c a n:Nat) :=
  ∀ k,safe k→untouched (c+48*a) (48*n) k→ rd N k=rd M k
def Aperture (c a n b:Nat):=solutionBase+48*(b+64)≤c+48*a∨c+48*(a+n)≤solutionBase+48*b
structure Update (M N:Mem) (c o a n b:Nat):Prop where
  frame:Keep M N c a n
  eqn : ∀ i < n,∀ j < 96,R N c (a+i) j=R M c (a+i) j + dProd M (o+(a+i)) b j
theorem Keep.same (h:Keep M N c a n) (g:Keep N O c a n):Keep M O c a n :=
  fun k hk hv => (g k hk hv).trans (h k hk hv)
theorem Keep.next {m:Nat} (h:Keep M N c a n) (g:Keep N O c (a+n) m) :
    Keep M O c a (n+m):=by
  intro k hk hv
  unfold untouched at hv
  exact (g k hk (by unfold untouched;omega)).trans (h k hk (by unfold untouched;omega))
theorem Keep.cell (h:Keep M N c a n) (hd:65536≤d) (hl:l < 96)
    (hf:d+48*(i+1)≤c+48*a∨c+48*(a+n)≤d+48*i) :
    R N d i l=R M d i l:=by
  unfold R lane
  rw [h _ (by unfold safe;lia) (by unfold untouched;lia)]
theorem Keep.mat (h:Keep M N c a n) (hc:7200000000≤c) (hi:i < 84192) (hj:j < 65536) :
    A N i j=A M i j:=by
  unfold A lane matrixBase
  rw [h _ (by unfold safe;lia) (by unfold untouched;lia)]
theorem Keep.prod (h:Keep M N c a n) (hc:7200000000≤c) (hi:i < 84192)
    (hb:b≤65472) (hj:j < 96) (hw:Aperture c a n b) :
    dProd N i b j=dProd M i b j:=by
  apply Finset.sum_congr rfl
  intro q hq;have:=Finset.mem_range.mp hq
  have he:Y N (b+q) j=Y M (b+q) j :=
    h.cell (d:=solutionBase) (i:=b+q) (by unfold solutionBase;decide) hj
      (by unfold Aperture at hw;lia)
  rw [h.mat hc hi (by lia),he]
theorem Strip.keep (h:Strip M N c o a b l) (hl:l≤32):Keep M N c a 32:=by
  intro k hk hv
  unfold untouched at hv
  exact h.frame _ hk (by intro x hx;unfold dest;omega)
theorem Strip.skips (h:Strip M N c o a b l) (hc:7200000000≤c) (hl:l≤32)
    (hj:j < 96) (hz:j < 2*l∨2*l+32≤j) (i:Nat) :
    R N c (a+i) j=R M c (a+i) j:=by
  unfold R lane
  rw [h.frame _ (by unfold safe;lia) (by
    intro x hx;unfold dest
    rcases lt_trichotomy x i with h|h|h <;> lia)]
theorem Strip.three {P:Mem} (h:Strip M N c o a b 0) (g:Strip N O c o a b 16)
    (f:Strip O P c o a b 32) (hc:7200000000≤c) (hi:o+a≤84160)
    (hb:b≤65472) (hw:Aperture c a 32 b):Update M P c o a 32 b:=by
  have h₁:=h.keep (by decide)
  have h₂:=h₁.same (g.keep (by decide))
  refine ⟨h₂.same (f.keep (by decide)),?_⟩
  intro i hi' j hj
  by_cases hu:j<32
  · rw [f.skips hc le_rfl hj (.inl (Nat.lt_trans hu (by decide))),g.skips hc (by decide) hj (.inl hu)]
    simpa using h.eqn i hi' j hu
  by_cases hv:j<64
  · have hg:=g.eqn i hi' (j-32) (by lia)
    rw [show 2*16+(j-32)=j by lia] at hg
    rw [f.skips hc le_rfl hj (.inl hv),hg,h.skips hc (by decide) hj (.inr (Nat.le_of_not_lt hu)),
      h₁.prod hc (by lia) hb hj hw]
  have hf:=f.eqn i hi' (j-64) (by lia)
  rw [show 2*32+(j-64)=j by lia] at hf
  rw [hf,g.skips hc (by decide) hj (.inr (Nat.le_of_not_lt hv)),
    h.skips hc (by decide) hj (.inr (Nat.le_of_not_lt hu)),
    h₂.prod hc (by lia) hb hj hw]
theorem Update.two (h:Update M N c o a 32 b) (g:Update N O c o (a+32) 32 b)
    (hc:7200000000≤c) (hi:o+a≤84128) (hb:b≤65472)
    (hw:Aperture c a 64 b):Update M O c o a 64 b:=by
  refine ⟨h.frame.next g.frame,?_⟩
  intro i hi' j hj
  by_cases hu:i<32
  · rw [g.frame.cell (d:=c) (Nat.le_trans (by decide) hc) hj (i:=a+i) (by omega),h.eqn i hu j hj]
  have hg:=g.eqn (i-32) (by omega) j hj
  rw [show a+32+(i-32)=a+i by omega] at hg
  rw [hg,h.frame.cell (d:=c) (Nat.le_trans (by decide) hc) hj (i:=a+i) (by omega),
    h.frame.prod hc (by omega) hb hj (by unfold Aperture at hw ⊢;omega)]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSAction
section SourceRHSStep
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
theorem ticks_zero (I:Array Word) (s:St):ticks I 0 s=s:=rfl
theorem ticks_cons (I:Array Word) (s:St) (n:Nat):ticks I (n+1) s=ticks I n (tick I s):=rfl
theorem ticks_add (I:Array Word) (a b:Nat) (s:St) :
    ticks I (a+b) s=ticks I b (ticks I a s):=by
  induction a generalizing s with
  | zero => rw [Nat.zero_add,ticks_zero]
  | succ a ih => rw [Nat.succ_add,ticks_cons,ticks_cons I s a,ih]
theorem ticks_join {m:Nat} (I:Array Word) (h:n+m=k) (s:St) :
    ticks I m (ticks I n s)=ticks I k s:=by rw [← ticks_add,h]
attribute [local irreducible] ticks semXIR
theorem base_le (h:a≤65472):base up a≤65472:=by unfold base;split <;> omega
theorem base_even (h:a%2=0):base up a % 2=0:=by unfold base;split <;> omega
theorem tile3 (I:Array Word) (h:Cursor s.M up a b r l) (ha:a≤65472)
    (hb:b < a) (he:b%2=0) (hr:r≤32) (hl:l≤32) :
    Cursor (ticks I 3 s).M up a (tileA b r l) (tileR r l) (nextL l) ∧
    Strip s.M (ticks I 3 s).M solutionBase 0 (base up a+r) (base up b) l:=by
  obtain ⟨t,ht,ht'⟩:=fireTile I h ha hb hr hl
  have hv:=base_le (up:=up) ha
  rw [← Nat.zero_add (base up a+r)] at ht
  have ht'':Launch I s t (lhs (0+(base up a+r)) (base up b)) (dest solutionBase (base up b) l)
      (dest solutionBase (base up a+r) l):=by simpa only [Nat.zero_add] using ht
  obtain ⟨hf,hg⟩:=Launch.strip (o:=0) ht'' (by lia) (base_le (by lia)) hl (base_even he)
    (by unfold solutionBase;decide) le_rfl
  exact ⟨hf.tile ht',hg⟩
theorem held3 (I:Array Word) (h:Held s.M a b l) (ha:a≤16064)
    (hb:b≤65472) (he:b%2=0) (hl:l≤32) :
    going (ticks I 3 s).M (heldA a b l) (heldB b l) (nextL l) ∧
    Strip s.M (ticks I 3 s).M Tiny.origin 68096 a b l:=by
  obtain ⟨t,ht,ht'⟩:=fireHeld I h ha hb hl
  obtain ⟨hf,hg⟩:=ht.strip (by omega) hb hl he (by unfold Tiny.origin;decide)
    (by unfold solutionBase Tiny.origin;decide)
  exact ⟨hf.held ht',hg⟩
theorem apart (h:b+64≤a) (ha:a≤65472) :
    Aperture solutionBase (base up a) 64 (base up b):=by
  unfold Aperture base
  cases up <;> simp <;> omega
theorem tile9 (I:Array Word) (h:Cursor s.M up a b r 0) (ha:a≤65472)
    (hb:b+64≤a) (he:b%2=0) (hr:r≤32) :
    Cursor (ticks I 9 s).M up a (tileA b r 32) (tileR r 32) 0 ∧
    Update s.M (ticks I 9 s).M solutionBase 0 (base up a+r) 32 (base up b):=by
  obtain ⟨h₁,g₁⟩:=tile3 I h ha (by lia) he hr (by decide)
  change Cursor _ up a b r 16 at h₁
  obtain ⟨h₂,g₂⟩:=tile3 I h₁ ha (by lia) he hr (by decide)
  change Cursor _ up a b r 32 at h₂
  obtain ⟨h₃,g₃⟩:=tile3 I h₂ ha (by lia) he hr (by decide)
  have:=base_le (up:=up) ha
  have hw:=apart (up:=up) hb ha
  rw [← ticks_join (n:=6) (m:=3) (k:=9) I (by decide),← ticks_join (n:=3) (m:=3) (k:=6) I (by decide)]
  exact ⟨h₃,g₁.three g₂ g₃ (by unfold solutionBase;decide) (by lia) (base_le (by lia))
    (by unfold Aperture at hw ⊢;lia)⟩
theorem held9 (I:Array Word) (h:Held s.M a b 0) (ha:a≤16064)
    (hb:b≤65472) (he:b%2=0) :
    going (ticks I 9 s).M (if b+64=65536 then a+32 else a)
      (if b+64=65536 then 0 else b+64) 0 ∧
    Update s.M (ticks I 9 s).M Tiny.origin 68096 a 32 b:=by
  obtain ⟨h₁,g₁⟩:=held3 I h ha hb he (by decide)
  change going _ a b 16 at h₁
  rw [going,ite_eq_right (Nat.ne_of_lt (Nat.lt_of_le_of_lt ha (by decide)))] at h₁
  obtain ⟨h₂,g₂⟩:=held3 I h₁ ha hb he (by decide)
  change going _ a b 32 at h₂
  rw [going,ite_eq_right (Nat.ne_of_lt (Nat.lt_of_le_of_lt ha (by decide)))] at h₂
  obtain ⟨h₃,g₃⟩:=held3 I h₂ ha hb he (by decide)
  rw [← ticks_join (n:=6) (m:=3) (k:=9) I (by decide),← ticks_join (n:=3) (m:=3) (k:=6) I (by decide)]
  refine ⟨?_,g₁.three g₂ g₃ (by unfold Tiny.origin;decide) (by lia) hb
    (by unfold Aperture Tiny.origin solutionBase;lia)⟩
  simpa only [heldA,heldB,nextL,show 32+16=48 by decide,true_and,ite_true] using h₃
theorem tile18 (I:Array Word) (h:Cursor s.M up a b 0 0) (ha:a≤65472)
    (hb:b+64≤a) (he:b%2=0) :
    Cursor (ticks I 18 s).M up a (b+64) 0 0 ∧
    Update s.M (ticks I 18 s).M solutionBase 0 (base up a) 64 (base up b):=by
  obtain ⟨h₁,g₁⟩:=tile9 I h ha hb he (by decide)
  change Cursor _ up a b 32 0 at h₁
  obtain ⟨h₂,g₂⟩:=tile9 I h₁ ha hb he (by decide)
  have:=base_le (up:=up) ha
  rw [← ticks_join (n:=9) (m:=9) (k:=18) I (by decide)]
  exact ⟨h₂,g₁.two g₂ (by unfold solutionBase;decide) (by lia) (base_le (by lia)) (apart hb ha)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSStep
section SourceRHSSweep
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
attribute [local irreducible] ticks
variable {o:Nat}
def terms (M:Mem) (i j:Nat) (up:Bool) (b:Nat) :=
  ∑ q∈Finset.range b,(let x:=if up then 65536-b+q else q; A M i x * Y M x j)
theorem terms_next (M:Mem) (i j:Nat) (up:Bool) (hb:b≤65472) :
    terms M i j up b + dProd M i (base up b) j=terms M i j up (b+64):=by
  cases up
  · simp only [terms,base,Bool.false_eq_true,ite_false,dProd,Finset.sum_range_add]
  · simp only [terms,base,ite_true,dProd]
    rw [Nat.add_comm b 64,Finset.sum_range_add,add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl;intro i _;rw [show 65472-b=65536-(64+b) by lia]
    · apply Finset.sum_congr rfl;intro i _
      rw [show 65536-b+i=65536-(64+b)+(64+i) by lia]
structure Cross (M N:Mem) (c o a n:Nat) (up:Bool) (b:Nat):Prop where
  frame:Keep M N c a n
  eqn : ∀ i < n,∀ j < 96,R N c (a+i) j=R M c (a+i) j + terms M (o+(a+i)) j up b
theorem Cross.refl:Cross M M c o a n up 0:=by
  exact ⟨fun _ _ _ => rfl,by intros;simp [terms]⟩
theorem Cross.grow (h:Cross M N c o a n up b) (g:Update N O c o a n (base up b))
    (ha:o+a+n≤84192) (hc:7200000000≤c) (hb:b≤65472)
    (hw:Aperture c a n (base up b)):Cross M O c o a n up (b+64):=by
  refine ⟨h.frame.same g.frame,?_⟩
  intro i hi j hj
  rw [g.eqn i hi j hj,h.eqn i hi j hj,
    h.frame.prod hc (by omega) (base_le hb) hj hw,add_assoc,terms_next M _ _ up hb]
theorem sweep (I:Array Word) (h:Cursor s.M up a 0 0 0) (ha:a≤65472)
    (n:Nat) (hn:64*n≤a) :
    Cursor (ticks I (18*n) s).M up a (64*n) 0 0 ∧
    Cross s.M (ticks I (18*n) s).M solutionBase 0 (base up a) 64 up (64*n):=by
  induction n with
  | zero => simp only [Nat.mul_zero,ticks_zero];exact ⟨h,.refl⟩
  | succ n ih =>
    obtain ⟨hc,hg⟩:=ih (by lia)
    obtain ⟨hc',hg'⟩:=tile18 I hc ha (by lia) (by lia)
    have:=base_le (up:=up) ha
    rw [Nat.mul_succ,Nat.mul_succ,ticks_add]
    exact ⟨hc',hg.grow hg' (by lia) (by unfold solutionBase;decide) (by lia)
      (apart (by lia) ha)⟩
def afterResidual (M:Mem) (a b:Nat) :=
  if b=65536 then going M (a+32) 0 0 else Held M a b 0
theorem residualSweep (I:Array Word) (h:Held s.M a 0 0) (ha:a≤16064)
    (n:Nat) (hn:n≤1024) :
    afterResidual (ticks I (9*n) s).M a (64*n) ∧
    Cross s.M (ticks I (9*n) s).M Tiny.origin 68096 a 32 false (64*n):=by
  induction n with
  | zero => simp only [Nat.mul_zero,ticks_zero];exact ⟨h,.refl⟩
  | succ n ih =>
    obtain ⟨hc,hg⟩:=ih (by lia)
    rw [afterResidual,ite_eq_right (by lia)] at hc
    obtain ⟨hc',hg'⟩:=held9 I hc ha (by lia) (by lia)
    rw [Nat.mul_succ,Nat.mul_succ,ticks_add]
    refine ⟨?_,hg.grow hg' (by lia) (by unfold Tiny.origin;decide) (by lia)
      (by unfold Aperture base Tiny.origin solutionBase;simp;lia)⟩
    unfold afterResidual;split
    next he => rw [ite_eq_left he,ite_eq_left he] at hc';exact hc'
    next he => rw [ite_eq_right he,ite_eq_right he,going,ite_eq_right (Nat.ne_of_lt (Nat.lt_of_le_of_lt ha (by decide)))] at hc';exact hc'
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSSweep
section SourceRHSMaintain
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
theorem Keep.solved (h:Keep M N Tiny.origin a n) (ha:a+n≤16096) (j:Nat)
    (hj:j < 96) (k:Nat):Y N k j=Y M k j :=
  h.cell (d:=solutionBase) (i:=k) (by unfold solutionBase;decide) hj
    (by unfold solutionBase Tiny.origin;omega)
theorem Keep.residual (h:Keep M N Tiny.origin a n) (ha:a+n≤16096)
    (hi:i < 16096) (hj:j < 96):terms N (68096+i) j false 65536=terms M (68096+i) j false 65536:=by
  simp only [terms,Bool.false_eq_true,ite_false]
  apply Finset.sum_congr rfl
  intro q hq
  rw [h.mat (by unfold Tiny.origin;decide) (by omega) (Finset.mem_range.mp hq),h.solved ha _ hj]
theorem Keep.held (h:Keep M N Tiny.origin a n)
    (hl:l < 96) (hi:i < a∨a+n≤ i):Hld N i l=Hld M i l :=
  h.cell (d:=Tiny.origin) (i:=i) (by unfold Tiny.origin;decide) hl (by lia)
structure Remain (M N:Mem) (a:Nat):Prop where
  stage:going N a 0 0
  frame:Keep M N Tiny.origin 0 a
  eqn : ∀ i<a,∀ j<96,Hld N i j=Hld M i j + terms M (68096+i) j false 65536
theorem Remain.next (h:Remain M N a) (g:Cross N O Tiny.origin 68096 a 32 false 65536)
    (hg:going O (a+32) 0 0) (ha:a≤16064):Remain M O (a+32):=by
  refine ⟨hg,h.frame.next (by rw [Nat.zero_add];exact g.frame),?_⟩
  intro i hi j hj
  by_cases he:i<a
  · rw [g.frame.held hj (.inl he),h.eqn i he j hj]
  have hx:=g.eqn (i-a) (by omega) j hj
  rw [show a+(i-a)=i by omega] at hx
  change Hld O i j=Hld N i j + _ at hx
  rw [hx,h.frame.held hj (by omega),h.frame.residual (by omega) (by omega) hj]
attribute [local irreducible] ticks
theorem tail (I:Array Word) (h:Held s.M 0 0 0) (n:Nat) (hn:n≤503) :
    Remain s.M (ticks I (9216*n) s).M (32*n):=by
  induction n with
  | zero =>
    simp only [Nat.mul_zero,ticks_zero]
    exact ⟨h,fun _ _ _ => rfl,by intros;lia⟩
  | succ n ih =>
    have hp:=ih (by lia)
    have hc:=hp.stage
    rw [going,ite_eq_right (by lia)] at hc
    obtain ⟨hf,hg⟩:=residualSweep I hc (by lia) 1024 le_rfl
    rw [afterResidual,ite_eq_left (by decide)] at hf
    rw [Nat.mul_succ,Nat.mul_succ,ticks_add]
    exact hp.next hg hf (by lia)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSMaintain
section SourceRHSIdle
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
theorem idle_step (I:Array Word) (h:Halt s.M) :
    Halt (tick I s).M∧Heap s.M (tick I s).M:=by
  rw [tick,z40,Op.ir,semXIR,h.off,ite_eq_left rfl,nop I s h.inv h.room h.zero]
  have hf (k:Nat) (hk:256≤k):rd (decS 200 s).M k=rd s.M k :=
    rd_decS (Bounds.apart hk) _
  have hs:(decS 200 s).M.size=s.M.size:=size_set ..
  exact ⟨⟨h.toRegs.by_const (inv_decS h.inv (by decide)) hs
    (fun i hi => hf i (by unfold central protectedReg Adjoint.constReg at hi;omega)),
    (hf _ (by decide)).trans h.off⟩,fun _ hk => hf _ (by unfold safe at hk;omega)⟩
attribute [local irreducible] ticks
theorem idle (I:Array Word) (h:Halt s.M) (n:Nat) :
    Halt (ticks I n s).M∧Heap s.M (ticks I n s).M:=by
  induction n generalizing s with
  | zero => rw [ticks_zero];exact ⟨h,fun _ _ => rfl⟩
  | succ n ih =>
    rw [ticks_cons]
    obtain ⟨ht,hf⟩:=idle_step I h
    obtain ⟨hu,hg⟩:=ih ht
    exact ⟨hu,hf.comp hg⟩
theorem maintain (I:Array Word) (h:Held s.M 0 0 0) (n:Nat) (hn:9216*503≤n) :
    Remain s.M (ticks I n s).M 16096:=by
  have hp:=tail I h 503 le_rfl
  have ht:Halt (ticks I (9216*503) s).M:=by
    have he:=hp.stage
    rw [going,ite_eq_left (by decide)] at he
    exact he
  obtain ⟨hu,hf⟩:=idle I ht (n-9216*503)
  rw [← ticks_join (n:=9216*503) (m:=n-9216*503) (k:=n) I (by omega)]
  refine ⟨by rw [going,ite_eq_left rfl];exact hu,fun k hk hv => (hf k hk).trans (hp.frame k hk hv),?_⟩
  intro i hi j hj
  unfold Hld
  rw [heapLane hf (by unfold Tiny.origin;exact Bounds.step (by decide))]
  exact hp.eqn i hi j hj
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSIdle
section SourceRHSEquations
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
def rule (M:Mem) (up:Bool) (i j:Nat) :=
  if up then U M i j else Y M i j + ∑ k∈Finset.range i,A M i k * Y M k j
theorem rule_split (M:Mem) (up:Bool) (ha:a≤65472) (hi:i < 64) (j:Nat) :
    rule M up (base up a+i) j =
      diagTerm M M up (base up a) i j + terms M (base up a+i) j up a:=by
  cases up
  · simp only [base,rule,diagTerm,terms,Bool.false_eq_true,ite_false]
    rw [Finset.sum_range_add,add_comm (∑ _∈Finset.range a,_),add_assoc]
  simp only [base,rule,U,diagTerm,terms,ite_true]
  let p:=65472-a
  let f:=fun k => if p+i≤k then A M (p+i) k * Y M k j else 0
  have hf : ∑ k∈Finset.range p,f k=0:=by
    apply Finset.sum_eq_zero
    intro k hk;have:=Finset.mem_range.mp hk
    exact ite_eq_right (by omega : ¬p+i≤k)
  have he:=Finset.sum_range_add f p (64+a)
  rw [show p+(64+a)=65536 by unfold p;omega,hf,zero_add,Finset.sum_range_add] at he
  change ∑ k∈Finset.range 65536,f k=_
  rw [he]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro k _
    simp only [f,p,Nat.add_le_add_iff_left]
  · apply Finset.sum_congr rfl
    intro k _
    rw [show f (p+(64+k))=A M (p+i) (p+(64+k)) * Y M (p+(64+k)) j from ite_eq_left (by omega)]
    rw [show p+(64+k)=65536-a+k by unfold p;omega]
theorem Keep.nonzero (h:Keep M N solutionBase a n) (g:Nonzero M):Nonzero N:=by
  intro i hi
  rw [h.mat (by unfold solutionBase;decide) (Nat.lt_trans hi (by decide)) hi]
  exact g i hi
theorem Keep.ys (h:Keep M N solutionBase a n) (hl:l < 96) (hi:i < a∨a+n≤ i) :
    Y N i l=Y M i l :=
  h.cell (d:=solutionBase) (i:=i) (by unfold solutionBase;decide) hl (by lia)
theorem Keep.terms (h:Keep M N solutionBase (base up a) 64)
    (ha:a≤65472) (hi:i < 65536) (hj:j < 96) :
    RHS.terms N i j up a=RHS.terms M i j up a:=by
  apply Finset.sum_congr rfl
  intro q hq;have:=Finset.mem_range.mp hq
  let r:=if up then 65536-a+q else q
  change A N i r * Y N r j=A M i r * Y M r j
  have hx:r<65536:=by unfold r;split <;> lia
  rw [h.mat (by unfold solutionBase;decide) (Nat.lt_trans hi (by decide)) hx,h.ys hj (by unfold base r;split <;> lia)]
theorem Keep.diag (h:Keep M N solutionBase a 64)
    (ha:a≤65472) (hi:i < 64) (j:Nat) (up:Bool) :
    diagTerm M N up a i j=diagTerm N N up a i j:=by
  have hf (q) (hq:q<64):A N (a+i) (a+q)=A M (a+i) (a+q) :=
    h.mat (by unfold solutionBase;decide) (by lia) (by lia)
  unfold diagTerm
  split
  · apply Finset.sum_congr rfl
    intro q hq;rw [hf q (Finset.mem_range.mp hq)]
  · apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro q hq;rw [hf q (lt_trans (Finset.mem_range.mp hq) hi)]
structure Done (M N:Mem) (up:Bool) (a:Nat):Prop where
  stage:afterDiag N up a
  frame:Keep M N solutionBase (base up a) 64
  eqn : ∀ i < 64,∀ j < 96,Y M (base up a+i) j=rule N up (base up a+i) j
theorem Cross.finish (h:Cross M N solutionBase 0 (base up a) 64 up a)
    (g:Block N O up a) (ha:a≤65472):Done M O up a:=by
  have hg:Keep N O solutionBase (base up a) 64:=g.frame
  have hf:=h.frame.same hg
  refine ⟨g.stage,hf,?_⟩
  intro i hi j hj
  have hb:=base_le (up:=up) ha
  have he:=h.eqn i hi j hj
  rw [Nat.zero_add] at he
  change Y N _ _=Y M _ _ + _ at he
  rw [rule_split O up ha hi j,hf.terms ha (by lia) hj,← hg.diag hb hi,g.eqn i hi j hj,
    he,add_assoc,Quad.Tasks.OuterSetup.Geometry.EC.twice,add_zero]
attribute [local irreducible] ticks
theorem row (hd:Diagonal) (I:Array Word) (h:Cursor s.M up (64*a) 0 0 0)
    (ha:a < 1024) (hn:Nonzero s.M) :
    ∃ n≤18*a+192,Done s.M (ticks I n s).M up (64*a):=by
  obtain ⟨hc,hg⟩:=sweep I h (by lia) a le_rfl
  obtain ⟨n,hn',hb⟩:=hd I _ up (64*a) hc (by lia) (hg.frame.nonzero hn)
  refine ⟨18*a+n,by lia,?_⟩
  rw [ticks_add]
  exact hg.finish hb (by lia)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSEquations
section SourceRHSPhase
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
def origin (up:Bool) (a:Nat):=if up then 65536-a else 0
def state (M:Mem) (up:Bool) (a:Nat) :=
  if a=65536 then
    if up then Held M 0 0 0 else Cursor M true 0 0 0 0
  else Cursor M up a 0 0 0
structure Phase (M N:Mem) (up:Bool) (a:Nat):Prop where
  stage:state N up a
  frame:Keep M N solutionBase (origin up a) a
  eqn : ∀ i,origin up a≤ i→i < origin up a+a → ∀ j<96,Y M i j=rule N up i j
theorem Keep.rule_same (h:Keep M N solutionBase (base up a) 64)
    (ha:a≤65472) (hi:origin up a≤ i) (hi':i < origin up a+a) (hj:j<96) :
    rule N up i j=rule M up i j:=by
  have hx:i<65536:=by cases up <;> simp [origin] at hi' <;> omega
  have hf (q) (hq:q < 65536):A N i q=A M i q :=
    h.mat (by unfold solutionBase;decide) (Nat.lt_trans hx (by decide)) hq
  cases up
  · simp only [origin,base,Bool.false_eq_true,ite_false,Nat.zero_add] at h hi'
    simp only [rule,Bool.false_eq_true,ite_false]
    rw [h.ys hj (.inl hi')]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro q hq;have:=Finset.mem_range.mp hq
    rw [hf q (Nat.lt_trans this hx),h.ys hj (.inl (Nat.lt_trans this hi'))]
  · simp only [origin,base,ite_true] at h hi
    simp only [rule,ite_true,U]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hw:i≤q
    · rw [hf q (Finset.mem_range.mp hq),h.ys hj (by lia)]
    · rw [ite_eq_right hw,ite_eq_right hw]
theorem Phase.next (h:Phase M N up a) (g:Done N O up a) (ha:a≤65472) :
    Phase M O up (a+64):=by
  have hg:Keep M O solutionBase (origin up (a+64)) (a+64):=by
    intro k hk hv
    have hp:untouched (solutionBase+48*(base up a)) (48*64) k ∧
        untouched (solutionBase+48*(origin up a)) (48*a) k:=by
      unfold untouched origin at hv
      unfold untouched base origin
      cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hv ⊢ <;> omega
    exact (g.frame k hk hp.1).trans (h.frame k hk hp.2)
  refine ⟨g.stage,hg,?_⟩
  intro i hi hi' j hj
  by_cases he:origin up a≤ i∧i < origin up a+a
  · rw [g.frame.rule_same ha he.1 he.2 hj,h.eqn i he.1 he.2 j hj]
  have hp:base up a≤ i∧i < base up a + 64∧(i < origin up a∨origin up a+a≤ i):=by
    unfold origin at hi hi' he
    unfold origin base
    cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hi hi' he ⊢ <;> omega
  have hx:=g.eqn (i-base up a) (by omega) j hj
  rw [Nat.add_sub_of_le hp.1,h.frame.ys hj hp.2.2] at hx
  exact hx
def budget (n:Nat):=9*n*n+183*n
theorem budget_succ (n:Nat):budget (n+1)=budget n + (18*n+192):=by
  unfold budget
  simp only [Nat.mul_succ,Nat.add_mul]
  lia
attribute [local irreducible] ticks
theorem phase (hd:Diagonal) (I:Array Word)
    (h:Cursor s.M up 0 0 0 0) (hz:Nonzero s.M) (n:Nat) (hn:n≤1024) :
    ∃ k≤budget n,Phase s.M (ticks I k s).M up (64*n):=by
  induction n with
  | zero =>
    refine ⟨0,Nat.zero_le _,?_⟩
    rw [ticks_zero,Nat.mul_zero]
    exact ⟨h,fun _ _ _ => rfl,by intros;lia⟩
  | succ n ih =>
    obtain ⟨k,hk,hp⟩:=ih (by lia)
    have hc:=hp.stage
    rw [state,ite_eq_right (by lia)] at hc
    obtain ⟨m,hm,hm'⟩:=row hd I hc (by lia) (hp.frame.nonzero hz)
    refine ⟨k+m,by rw [budget_succ];lia,?_⟩
    rw [ticks_add,Nat.mul_succ]
    exact hp.next hm' (by lia)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSPhase
section SourceRHSFinish
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
theorem assembled {P:Mem} (h:Phase M N false 65536) (g:Phase N O true 65536)
    (f:Remain O P 16096):Solved M P:=by
  have hf:Halt P:=by
    have he:=f.stage
    rw [going,ite_eq_left rfl] at he;exact he
  have he:Keep M O solutionBase 0 65536:=h.frame.same g.frame
  have hy (i j:Nat) (hj:j<96):Y P i j=Y O i j :=
    f.frame.solved (by decide) j hj i
  have hu (i j:Nat) (hi:i<65536) (hj:j<96):Y N i j=U P i j:=by
    have hg:Y N i j=U O i j:=g.eqn i (Nat.zero_le _) hi j hj
    rw [hg]
    unfold U
    apply Finset.sum_congr rfl
    intro k hk
    rw [f.frame.mat (by unfold Tiny.origin;decide) (Nat.lt_trans hi (by decide)) (Finset.mem_range.mp hk),hy _ _ hj]
  refine ⟨hf.toRegs,fun k hk hm hv => (f.frame k hk hv).trans (he k hk hm),?_,?_⟩
  · intro l hl i hi
    have hlower:Y M i l=Y N i l + ∑ j∈Finset.range i,A N i j * Y N j l :=
      h.eqn i (Nat.zero_le _) hi l hl
    rw [hlower,hu i l hi hl]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro j hj
    have hv:=lt_trans (Finset.mem_range.mp hj) hi
    rw [hu _ _ hv hl,h.frame.mat (by unfold solutionBase;decide) (Nat.lt_trans hi (by decide)) hv]
  intro l hl i hi
  have hh:Hld O i l=Hld M i l :=
    he.cell (d:=Tiny.origin) (i:=i) (by unfold Tiny.origin;decide) hl
      (by unfold solutionBase Tiny.origin;omega)
  rw [f.eqn i hi l hl,hh]
  apply congrArg (_ + ·)
  simp only [terms,Bool.false_eq_true,ite_false]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he.mat (by unfold solutionBase;decide) (by omega) (Finset.mem_range.mp hj),hy _ _ hl]
attribute [local irreducible] ticks
theorem complete (hd:Diagonal) (I:Array Word) (s:St)
    (h:Cursor s.M false 0 0 0 0) (hn:Nonzero s.M) :
    Solved s.M (ticks I 24000000 s).M:=by
  obtain ⟨n,hn₁,hp⟩:=phase hd I h hn 1024 le_rfl
  have hc:Cursor (ticks I n s).M true 0 0 0 0:=hp.stage
  obtain ⟨m,hm,hq⟩:=phase hd I hc (hp.frame.nonzero hn) 1024 le_rfl
  have hd':Held (ticks I m (ticks I n s)).M 0 0 0:=hq.stage
  have hx:n+m+9216*503≤24000000:=by unfold budget at hn₁ hm;lia
  have fr:=maintain I hd' (24000000-(n+m)) (by lia)
  have hg:=assembled hp hq fr
  rw [← ticks_add,← ticks_add,← Nat.add_assoc,Nat.add_sub_of_le (by lia)] at hg
  exact hg
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSFinish
section SourceRHSFinal
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
theorem correct (hd:Diagonal):Correct:=RHS.loop (complete hd)
theorem certified:Correct:=correct Diag.diagonal
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSFinal
