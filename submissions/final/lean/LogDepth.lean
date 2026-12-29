import LogWords
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.Compiled
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3000
def Admissible (x:Digest) (π:Proof) (L:Log):Prop :=
  π.size≤8 * outCap∧(∀ e∈L,e.1.size < 2^64)∧(extractorInput x π L).length≤2^64
instance (x:Digest) (π:Proof) (L:Log):Decidable (Admissible x π L):=by
  unfold Admissible
  infer_instance
end ProjectedRow.Compiled
namespace ProjectedRow.Output
open RecursionFast Lvm.X
variable {mm:Mem}
theorem ofLE_append (a b:List UInt8) :
    ofLE (a ++ b)=ofLE a + 256^a.length * ofLE b:=by
  induction a with
  | nil => simp [ofLE]
  | cons x a ih =>
    rw [List.cons_append,ofLE_cons,ih,ofLE_cons,List.length_cons,pow_succ]
    ring
end ProjectedRow.Output
namespace ProjectedRow.LogTree
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3000
set_option maxHeartbeats 500000
def Ptr (pos:Nat) (s:St):=Inv s.M∧rd s.M 255=toWord pos
def Same (pos:Nat) (p q:XIR):Prop :=
  ∀ (I:Array Word) (t:Nat) (s:St),Ptr pos s →
    semXIR I p s=semXIR I q s∧Ptr pos (semXIR I q s) ∧
    (BoundsOk I t q s→BoundsOk I t p s)
section
variable {pos:Nat} {p q u v:XIR}
theorem preserve (I:Array Word) (s:St) (h:Ptr pos s) (hp:WF p)
    (hw : ¬ Writes p 255):Ptr pos (semXIR I p s) :=
  ⟨inv_sem I hp h.1,(frame I p s hp h.1 255 (by decide) hw).trans h.2⟩
theorem Same.seq (h:Same pos p q) (g:Same pos u v) :
    Same pos (.seq p u) (.seq q v):=by
  intro I t s hs
  obtain ⟨he,hq,hk⟩:=h I t s hs
  obtain ⟨he',hv,hk'⟩:=g I t _ hq
  rw [Lvm.X.semXIR_seq,Lvm.X.semXIR_seq,he,BoundsOk,BoundsOk,he]
  exact ⟨he',hv,fun h' => ⟨hk h'.1,hk' h'.2⟩⟩
end
def read (d:Nat):XIR := .seq (.blk [.op .or rA 255 255]) (.input d rA)
theorem read_eq (pos d:Nat) (hd:4≤d) (hd':d < 255):Same pos (read d) (readAt d pos):=by
  intro I t s hs
  refine ⟨?_,preserve _ _ hs ?_ ?_,fun _ => ⟨trivial,trivial⟩⟩
  · simp only [read,readAt,semXIR,runPrims,List.foldl,Prim.run,XOp.eval,hs.2,BitVec.or_self]
    rfl
  · exact ⟨by simp [WF,Prim.dst,rA],hd⟩
  · simp [readAt,Writes,Prim.dst,rA]
    omega
def base:=2^34
def walkStart:XIR := .blk [.op .add rP 255 cOne,.const rXA (toWord base)]
theorem walkStart_eq (pos:Nat):Same pos walkStart
    (.blk [.const rP (toWord (pos+1)),.const rXA (toWord base)]):=by
  intro I t s hs
  refine ⟨?_,preserve _ _ hs ?_ ?_,fun _ => trivial⟩
  · have h1:rd s.M cOne=1:=hs.1.2 0 (by decide)
    simp only [walkStart,semXIR,runPrims,List.foldl,Prim.run,XOp.eval,hs.2,h1,toWord_add_one]
  · simp [WF,Prim.dst,rP,rXA]
  · simp [Writes,Prim.dst,rP,rXA]
def targetWords (s:St):=[rd s.M rQ0,rd s.M rQ1,rd s.M rQ2,rd s.M rQ3]
def pos (π:Proof):=5 + (π.size + 7) / 8
def locateLog:XIR := .seq (readAt 255 4)
  (.blk [.const 254 7,.op .add 255 255 254,.const 254 3,.op .shr 255 255 254,
    .const 254 5,.op .add 255 255 254])
theorem wf_init:WF locateLog:=by simp +decide [locateLog,readAt,WF]
theorem pos_le {π:Proof} (h:π.size≤8*outCap):pos π≤2^60:=by
  unfold pos
  unfold outCap at h
  omega
variable {π:Proof} {x:Digest} {L:Log} {s:St}
theorem init_sem (x:Digest) (L:Log) (hs:Inv s.M) (hπ:π.size≤8 * outCap) :
    Ptr (pos π) (semXIR (extractorInput x π L).toArray locateLog s):=by
  refine ⟨inv_sem _ wf_init hs,?_⟩
  have hm:=hs.1
  have hl:=pos_le hπ
  have hd:π.size < 2^64:=hπ.trans_lt (by decide)
  have hj:π.size+7 < 2^64:=by unfold outCap at hπ;omega
  simp only [locateLog,readAt,semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,rA,regs] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,XOp.eval,getD_toArray,show (BitVec.ofNat 64 4).toNat=4 by rfl,
      tape_getD4]
  rw [← BitVec.toNat_inj,BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_add,
    toNat_toWord hd,toNat_toWord (by omega:pos π < 2^64),Nat.shiftRight_eq_div_pow,
    show (7:Word).toNat=7 by rfl,show (3:Word).toNat=3 by rfl,
    show (5:Word).toNat=5 by rfl,Nat.mod_eq_of_lt hj,pos,show 2 ^ (3 % 64)=(8:Nat) by rfl]
  omega
end ProjectedRow.LogTree
namespace ProjectedRow.LogTree
open RecursionFast Lvm.X
variable {mm:Mem}
open Lvm6.ProjectedLedger (Stage)
open Lvm6.ProjectedShort (Loc)
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
abbrev Merkle.Entry:=ByteArray × Digest
structure Location where
  level:Nat
  depth:Nat
  pos:Nat
  deriving DecidableEq
namespace Location
variable (z:Location)
def height:=if z.level=0 then 22 else 21
def Valid:Prop:=z.level < 2∧z.depth≤z.height∧z.pos < 2^z.depth
def parent:Location:=⟨z.level,z.depth - 1,z.pos / 2⟩
def header :=
  (if z.depth=z.height then 0x6c65616600000000 else 0x6e6f646500000000)
    + z.level * 2^29 + z.depth * 2^23 + z.pos
def unpack (w:Nat):Location :=
  ⟨w / 2^29 % 8,w / 2^23 % 64,w % 2^23⟩
theorem unpack_header (hv:z.Valid) :
    z.header < 2^64∧unpack z.header=z:=by
  obtain ⟨hl,hd,hp⟩:=hv
  have hd':z.depth≤22:=hd.trans (by unfold height; split <;> decide)
  have hp':=hp.trans_le (Nat.pow_le_pow_right (by decide:0 < 2) hd')
  cases z
  simp only [unpack,header,Location.mk.injEq] at *
  split <;> omega
def stage:=if z.level=0 then Stage.outer else Stage.middle
def loc:Loc:=⟨z.stage,z.depth,z.pos⟩
end Location
def ok (q:ByteArray):=((q.size=225∨q.size=289)∧q.data.toList.getLast? = some 0x44)
    ∨ (q.size=73∧q.data.toList.getLast? = some 0x45)
def parse (q:ByteArray):Option Location :=
  let w:=ofLE (q.data.toList.take 8)
  let z:=Location.unpack w
  if z.Valid∧w=z.header∧ok q then some z else none
structure Clock where
  L:Log
  left:Digest
  right:Digest
def Clock.value (r:Clock) (z:Location):=if z.level=0 then r.left else r.right
structure Snapshot where
  root:Clock
def Snapshot.log (b:Snapshot):=b.root.L
def slice:=Lvm.FS.win
def labelWidth (z:Location):=z.loc.b
end
end ProjectedRow.LogTree
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
variable {mm:Mem}
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 500000
abbrev Cells:=Location→Option Merkle.Entry
def accepts (r:Clock) (z:Location) (p:Option Merkle.Entry) (e:Merkle.Entry):Bool :=
  if z.depth=0 then decide (e.2=r.value z)
  else match p with
    | none => false
    | some q => decide (Lvm6.ProjectedParser.trim (labelWidth z) e.2 =
        Lvm6.ProjectedShort.child z.pos q∧r.L.idxOf e < r.L.idxOf q)
def insert (r:Clock) (h:Nat) (m:Cells) (e:Merkle.Entry):Cells :=
  match parse e.1 with
  | none => m
  | some z =>
    if z.depth=h∧m z=none∧accepts r z (m z.parent) e then
      Function.update m z (some e)
    else m
def pass (b:Snapshot) (h:Nat) (m:Cells):Cells :=
  b.log.foldl (insert b.root h) m
def scan (b:Snapshot):Nat→Cells
  | 0 => fun _ => none
  | h+1 => pass b h (scan b h)
variable {z:Location} {m:Cells} {h:Nat} {r:Clock} {b:Snapshot}
theorem at_cell (e:Merkle.Entry) :
    insert r h m e z =
      if parse e.1=some z∧z.depth=h∧m z=none∧accepts r z (m z.parent) e then
        some e else m z:=by
  unfold insert
  cases parse e.1 with
  | none => simp
  | some l =>
    by_cases he:l=z
    · subst l
      simp only [true_and]
      split <;> simp_all
    · simp [he]
      split <;> simp [Function.update_of_ne (Ne.symm he)]
theorem elsewhere (L:Log) (hz:z.depth≠h):L.foldl (insert r h) m z=m z:=by
  induction L generalizing m with
  | nil => rfl
  | cons e L ih =>
    rw [List.foldl_cons,ih,at_cell]
    simp [hz]
theorem kept (L:Log) (hz:m z≠none):L.foldl (insert r h) m z=m z:=by
  induction L generalizing m with
  | nil => rfl
  | cons e L ih =>
    have hh:insert r h m e z=m z:=by rw [at_cell];simp [hz]
    rw [List.foldl_cons,ih (hh.symm ▸ hz),hh]
theorem first (L:Log) (hd:z.depth=h) (hz:m z=none) :
    L.foldl (insert r h) m z =
      L.find? fun e => decide (parse e.1=some z∧accepts r z (m z.parent) e):=by
  induction L generalizing m with
  | nil => exact hz
  | cons e L ih =>
    have hp (q:Merkle.Entry) :
        accepts r z (insert r h m e z.parent) q=accepts r z (m z.parent) q:=by
      by_cases h':z.depth=0
      · simp [accepts,h']
      have hn:z.parent.depth≠h:=by simp only [Location.parent];omega
      rw [at_cell]
      simp [hn]
    rw [List.foldl_cons,List.find?_cons]
    by_cases he:parse e.1=some z∧accepts r z (m z.parent) e
    · have hm:insert r h m e z=some e:=by
        rw [at_cell,ite_eq_left ⟨he.1,hd,hz,he.2⟩]
      rw [kept L (by rw [hm];simp),hm]
      simp [he.1,he.2]
    · have hm:insert r h m e z=none:=by rw [at_cell];simp [hd,hz,he]
      rw [ih hm]
      simp only [hp,decide_eq_false he]
end
end ProjectedRow.LogTree.Depth
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
variable {mm:Mem}
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 500000
def slot (z:Location):=2^31 + z.level * 2^29 + z.depth * 2^23 + z.pos
variable {z w:Location} {x:Digest} {π:Proof} {L:Log} {m:Cells} {s:St}
theorem bounded (hz:z.Valid):z.depth≤22∧z.pos < 2^22:=by
  have hd:=hz.2.1.trans (by unfold Location.height;split <;> decide:z.height≤22)
  exact ⟨hd,hz.2.2.trans_le (Nat.pow_le_pow_right (by decide) hd)⟩
theorem slot_range (hz:z.Valid):2^31≤slot z∧slot z < 2^32:=by
  obtain ⟨hd,hp⟩:=bounded hz
  have:=hz.1
  unfold slot
  omega
theorem slot_injective (hz:z.Valid) (hw:w.Valid) (he:slot z=slot w):z=w:=by
  obtain ⟨hd,hp⟩:=bounded hz
  obtain ⟨hi,hq⟩:=bounded hw
  unfold slot at he
  have h₁:z.level=w.level:=by omega
  have h₂:z.depth=w.depth:=by omega
  have h₃:z.pos=w.pos:=by omega
  cases z
  cases w
  simp_all
theorem slot_header (hz:z.Valid):slot z=2^31 + z.header % 2^32:=by
  have:=slot_range hz
  unfold slot Location.header at *
  split <;> omega
theorem parsed {q:ByteArray} (h:parse q=some z):z.Valid:=by
  unfold parse at h
  dsimp only at h
  split at h
  · rename_i hv
    exact (Option.some.inj h) ▸ hv.1
  · contradiction
def Stored (π:Proof) (L:Log):Option Merkle.Entry→Word→Prop
  | none,v => v=0
  | some e,v => ∃ i,∃ hi:i < L.length,L[i]=e∧v=toWord (posE4 (pos π) L i)
structure Represents (x:Digest) (π:Proof) (L:Log) (mm:Mem) (m:Cells) (s:St):Prop where
  tape:Compiled.Admissible x π L
  ptr:Ptr (pos π) s
  roomy:2^32≤s.M.size
  record : ∀ z:Location,z.Valid→Stored π L (m z) (rd s.M (slot z))
  located : ∀ z e,m z=some e→parse e.1=some z
  keep : ∀ k,regs≤k→(k < 2^31∨2^32≤k)→ rd s.M k=rd mm k
theorem Represents.domain (h:Represents x π L mm m s):RdDom (pos π) x π L :=
  ⟨rfl,h.tape.2.1,h.tape.2.2⟩
theorem Represents.vacant (h:Represents x π L mm m s) (hz:z.Valid) :
    rd s.M (slot z)=0↔m z=none:=by
  have hr:=h.record z hz
  cases he:m z with
  | none => exact iff_of_true (by rw [he] at hr;exact hr) rfl
  | some e =>
    rw [he] at hr
    obtain ⟨i,hi,_,hv⟩:=hr
    have hle:posE4 (pos π) L i < 2^64:=by have:=h.domain.posE_lt hi;omega
    refine iff_of_false ?_ (by simp)
    intro hc
    have hh:=congrArg BitVec.toNat (hv.symm.trans hc)
    rw [toNat_toWord hle,show (0:Word).toNat=0 by rfl] at hh
    unfold posE4 at hh
    omega
theorem Represents.store (h:Represents x π L mm m s) (hz:z.Valid)
    {i:Nat} (hi:i < L.length) {a v:Nat} (ha:a≠cTmp) (hv:v≠cTmp)
    (hx:rd s.M a=toWord (slot z)) (he:rd s.M v=toWord (posE4 (pos π) L i))
    (hp:parse L[i].1=some z)
    (I:Array Word) :
    Represents x π L mm (Function.update m z (some L[i])) (semXIR I (.store a v) s):=by
  obtain ⟨hl,hh⟩:=slot_range hz
  have hf:=fun {j:Nat} (hj:j≠cTmp) =>
    rd_storeM h.ptr.1 hx (le_trans (by decide:regs≤2^31) hl)
      (hh.trans (by decide:2^32 < 2^64)) (hh.trans_le h.roomy) ha hv hj
  refine ⟨h.tape,⟨inv_sem I (show WF (.store a v) from ha) h.ptr.1,?_⟩,?_,?_,?_,?_⟩
  · rw [semXIR,hf (by decide:255≠cTmp),ite_eq_right (by omega)]
    exact h.ptr.2
  · rw [size_sem]
    exact h.roomy
  · intro w hw
    have hn:slot w≠cTmp:=by have:=(slot_range hw).1;unfold cTmp;omega
    rw [semXIR,hf hn]
    by_cases heq:w=z
    · subst w
      rw [Function.update_self,ite_eq_left rfl]
      exact ⟨i,hi,rfl,he⟩
    rw [Function.update_of_ne heq,ite_eq_right (fun h' => heq (slot_injective hw hz h'))]
    exact h.record w hw
  · intro w e hm
    by_cases hw:w=z
    · subst w
      rw [Function.update_self] at hm
      exact (Option.some.inj hm) ▸ hp
    rw [Function.update_of_ne hw] at hm
    exact h.located w e hm
  · intro k hk hb
    rw [semXIR,hf (by unfold cTmp regs at *;omega:k≠cTmp),ite_eq_right (by omega)]
    exact h.keep k hk hb
end
end ProjectedRow.LogTree.Depth
