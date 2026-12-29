import ProjectedSwitchRig

-- ProjectedSwitchPieces.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open Delivery Recode
open Lvm6.Hybrid
open ProjectedRow.Collect (length)
open ProjectedOuterRecovery
open Physical.Machine
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
attribute [local irreducible] rd semXIR runPrims scalar
variable {j:Side} {p m:ℕ} {f:Terms p m} {s:St} {M N:Mem}
def piece:(j:Side)→E2→Fin (lanes j)→K
  | .first => outerPiece
  | .middle => middlePiece
theorem split_cast (x:E2) (l:Fin 4) :
    Physical.split (cast x) l=Lanes.convert (ProjectedPack.coord x l):=by
  let a:=ProjectedSwitch.coords x 0
  let b:=ProjectedSwitch.coords x 1
  have hv:cast x=Physical.join (scalar (Channels.raw a)) (scalar (Channels.raw b)):=by
    rw [cast_eq,Channels.raw_eq,Channels.raw_eq]
  obtain ⟨ha,hb⟩:=Channels.split_wide a
  obtain ⟨hc,hd⟩:=Channels.split_wide b
  rw [hv,Lut.components]
  fin_cases l
  · exact ha
  · exact hb
  · exact hc
  · exact hd
theorem separate_spec (I:Array Word) (j:Side) {x:E2} (hi:Inv s.M)
    (hz:readPair s.M 32=0) (hx:readPair s.M 144=cast x) :
    let N:=(semXIR I (separate j).ir s).M
    Inv N∧(∀ l:Fin (lanes j),Geo.Cell (small j) N (148+l.val) (piece j x l)) ∧
      ∀ k,32≤k→(k < 148∨152≤k)→ rd N k=rd s.M k:=by
  have hs:256≤s.M.size:=hi.1
  cases j with
  | first =>
    change Inv (semXIR I (Lut.kernel 148 144) s).M∧_
    refine ⟨inv_sem _ (Lut.kernel_wf (by decide)) hi,?_,?_⟩
    · intro l
      change Fin 4 at l
      have e:=Lut.kernel_word (I:=I) (d:=148) (a:=144) hi
        (by decide) (by omega) (by decide) (by decide) l
      rw [hx,split_cast] at e
      change Geo.Cell true (semXIR I (Lut.kernel 148 144) s).M (148+l.val)
        (embed (Lanes.convert (ProjectedPack.coord x l)))
      rw [Geo.Cell,e]
      exact ⟨fun _ => Lut.encode32_lt _,Lut.eval32_encode _⟩
    exact fun k hl hu => Lut.kernel_keep (by omega) hu
  | middle =>
    simp only [separate,Dense.Op.ir,semXIR]
    refine ⟨inv_runPrims (pairAdd_wf (by decide)) hi,?_,?_⟩
    · have he:readPair (runPrims (pairAdd 148 144 32) s.M) 148 =
          Physical.join (middlePiece x 0) (middlePiece x 1):=by
        rw [pairAdd_spec (by omega) (by decide) (by decide),hz,add_zero,hx,cast_eq]
        rfl
      rw [readPair] at he
      obtain ⟨ha,hb⟩:=join_injective he
      intro l
      refine ⟨fun h => False.elim ((by decide:small .middle≠true) h),?_⟩
      change Fin 2 at l
      fin_cases l
      · exact ha
      · exact hb
    exact fun k _ hu => pairAdd_keep (by omega)
theorem folded_place (l:Fin (lanes j)) (i:Fin (length j)) :
    256≤foldedAt j l.val i.val∧Recode.folded j≤foldedAt j l.val i.val ∧
    foldedAt j l.val i.val < encoded j∧encoded j < 2^34:=by
  have:=l.isLt
  have:=i.isLt
  cases j <;> norm_num [Recode.lanes,foldedAt,Recode.folded,encoded,flags,length] at * <;> omega
theorem folded_unique {l b:Fin (lanes j)} {i a:Fin (length j)}
    (h:foldedAt j l.val i.val=foldedAt j b.val a.val):l=b∧i=a:=by
  have:=i.isLt
  have:=a.isLt
  cases j <;> simp only [foldedAt,length] at * <;> constructor <;> apply Fin.ext <;> omega
theorem save_one (I:Array Word) (i:Fin (length j)) (l:Fin (lanes j))
    (hi:Inv s.M) (hr:2^34≤s.M.size) (hp:rd s.M 131=toWord i.val) :
    let N:=(semXIR I (save j l.val).ir s).M
    Inv N∧rd N (foldedAt j l.val i.val)=rd s.M (148+l.val) ∧
      ∀ k,32≤k→k≠132→k≠foldedAt j l.val i.val→ rd N k=rd s.M k:=by
  let A:=runPrims [.const 132 (toWord (foldedAt j l.val 0)),.op .add 132 131 132] s.M
  have hs:2^34≤A.size:=by unfold A;rw [size_runPrims];exact hr
  have ha:Inv A:=inv_runPrims (by simp +decide [Prim.dst]) hi
  have hc:rd A 132=toWord (foldedAt j l.val i.val):=by
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [A,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hp,add_toWord,foldedAt,Nat.add_zero]
    rw [Nat.add_comm]
  have keep (k) (h:k≠132):rd A k=rd s.M k:=by
    simp (disch:=omega) only [A,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  obtain ⟨hl,_,hu,hu'⟩:=folded_place l i
  have he (k) (hk:32≤k):rd (storeM A 132 (148+l.val)) k =
      if k=foldedAt j l.val i.val then rd A (148+l.val) else rd A k :=
    rd_storeM ha hc (by unfold regs;omega) (by omega) (by omega)
      (by decide) (by unfold cTmp;omega) (by unfold cTmp;omega)
  refine ⟨inv_sem _ (by simp +decide [save,Dense.Op.ir,WF,Prim.dst]) hi,?_,?_⟩
  · simp only [save,Dense.Op.ir,semXIR_seq,semXIR]
    exact (he _ (by omega)).trans ((ite_eq_left rfl).trans (keep _ (by omega)))
  intro k hk hn hd
  simp only [save,Dense.Op.ir,semXIR_seq,semXIR]
  exact (he k hk).trans ((ite_eq_right hd).trans (keep k hn))
structure Saved (j:Side) (i:Fin (length j)) (n:ℕ) (M N:Mem):Prop where
  inv:Inv N
  cells : ∀ l:Fin (lanes j),l.val < n→ rd N (foldedAt j l.val i.val)=rd M (148+l.val)
  frame : ∀ k,32≤k→k≠132→(∀ l:Fin (lanes j),l.val < n→k≠foldedAt j l.val i.val) →
    rd N k=rd M k
theorem save_spec (I:Array Word) (i:Fin (length j))
    (hi:Inv s.M) (hr:2^34≤s.M.size) (hp:rd s.M 131=toWord i.val)
    (n:ℕ) (hn:n≤lanes j) :
    Saved j i n s.M (semXIR I (each (save j) n).ir s).M:=by
  induction n with
  | zero =>
    simp only [each,Dense.Op.ir,semXIR,runPrims_nil]
    exact ⟨hi,fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let q:=semXIR I (each (save j) n).ir s
    have h:Saved j i n s.M q.M:=ih (by omega)
    let a:Fin (lanes j):=⟨n,hn⟩
    have hq:2^34≤q.M.size:=by unfold q;rw [size_sem];exact hr
    have hb:lanes j≤4:=by cases j <;> decide
    have small (k) (hl:32≤k) (hne:k≠132) (hu:k < 256):rd q.M k=rd s.M k :=
      h.frame k hl hne (fun l _ => by have:=(folded_place l i).1;omega)
    obtain ⟨hv,he,hk⟩:=save_one (s:=q) I i a h.inv hq ((small _ (by decide)
      (by decide) (by decide)).trans hp)
    rw [each,Dense.Op.ir,semXIR_seq]
    refine ⟨hv,?_,?_⟩
    · intro b h'
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ h') with heq|hlt
      · have e:b=a:=Fin.ext heq
        subst b
        exact he.trans (small _ (by omega) (by omega) (by omega))
      have:=(folded_place b i).1
      exact (hk _ (by omega) (by omega) (fun e =>
        (Nat.ne_of_lt hlt) (congrArg Fin.val (folded_unique e).1))).trans (h.cells b hlt)
    exact fun k hl hne hg =>
      (hk k hl hne (hg a (Nat.lt_succ_self n))).trans
        (h.frame k hl hne (fun l hh => hg l (by omega)))
end
end ProjectedRow.Fold
end

-- ProjectedSwitchFetch.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open Delivery Recode
open Lvm6.Hybrid
open ProjectedRow.Collect (length)
open ProjectedOuterRecovery
open Physical.Machine
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
attribute [local irreducible] rd semXIR runPrims scalar
variable {j:Side} {p m:ℕ} {f:Terms p m} {s:St} {M N:Mem}
def cacheAddr (j:Side) (i:ℕ):=cacheBase j+i*Rhs.sourceWidth j
def fromCache (j:Side) (i:ℕ) (M:Mem) (k:ℕ):=rd M (cacheAddr j i+k)
def outside (j:Side) (k:ℕ):=k < Recode.folded j∨encoded j≤k
variable {i:Fin (length j)} {k:ℕ}
theorem cache_bounds (i:Fin (length j)) (hk:k < Rhs.sourceWidth j) :
    256≤cacheAddr j i.val+k∧cacheAddr j i.val+k < Recode.folded j ∧
    cacheAddr j i.val+k < 2^64:=by
  have:=i.isLt
  cases j <;> norm_num [cacheAddr,cacheBase,Rhs.sourceWidth,length,bigMap,midMap,
    defaultMap,Recode.folded,flags] at * <;> omega
def skip (n k:ℕ):=32≤k∧(k < 96∨96+n≤k)∧k≠132
theorem fetch_one (I:Array Word) (i:Fin (length j)) (a:Fin 32)
    (hi:Inv s.M) (hc:rd s.M 130=toWord (cacheAddr j i.val)) :
    let N:=(semXIR I (fetch j a.val).ir s).M
    Inv N∧rd N (96+a.val)=item (fromCache j i.val s.M) (link j a) ∧
      ∀ k,32≤k→k≠96+a.val→k≠132→ rd N k=rd s.M k:=by
  have hs:256≤s.M.size:=hi.1
  rw [fetch,dite_eq_left a.isLt,Fin.eta]
  cases he:link j a with
  | none =>
    refine ⟨inv_sem _ (by simp [fetchCell,Dense.Op.ir,WF,Prim.dst];omega) hi,?_,?_⟩
    · simp only [fetchCell,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,item]
      exact rd_set_self (by omega)
    intro k _ h _
    simp only [fetchCell,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run]
    exact rd_set_ne h.symm
  | some u =>
    obtain ⟨hl,_,hu⟩:=cache_bounds i (link_lt j a he)
    let A:=runPrims [.const 132 (toWord u),.op .add 132 130 132] s.M
    have ha:rd A 132=toWord (cacheAddr j i.val+u):=by
      simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [A,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hc,XOp.eval,toWord_add]
    have keep (k) (h:k≠132):rd A k=rd s.M k:=by
      simp (disch:=omega) only [A,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    refine ⟨inv_sem _ (by simp +decide [fetchCell,Dense.Op.ir,WF,Prim.dst];omega) hi,?_,?_⟩
    · simp only [fetchCell,Dense.Op.ir,semXIR_seq,semXIR,item,fromCache]
      change rd (A.setIfInBounds _ (rd A (rd A 132).toNat)) _=_
      rw [rd_set_self (by unfold A;rw [size_runPrims];omega),ha,toNat_toWord hu,keep _ (by omega)]
    intro k _ h h'
    simp only [fetchCell,Dense.Op.ir,semXIR_seq,semXIR]
    exact (rd_set_ne h.symm).trans (keep k h')
structure Fetched (j:Side) (i:Fin (length j)) (n:ℕ) (M N:Mem):Prop where
  inv:Inv N
  read : ∀ a:Fin 32,a.val < n →
    rd N (96+a.val)=item (fromCache j i.val M) (link j a)
  frame : ∀ k,skip n k→ rd N k=rd M k
theorem fetch_spec (I:Array Word) (i:Fin (length j)) (hi:Inv s.M)
    (hc:rd s.M 130=toWord (cacheAddr j i.val)) (n:ℕ) (hn:n≤32) :
    Fetched j i n s.M (semXIR I (each (fetch j) n).ir s).M:=by
  induction n with
  | zero =>
    simp only [each,Dense.Op.ir,semXIR,runPrims_nil]
    exact ⟨hi,fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ => rfl⟩
  | succ n ih =>
    let q:=semXIR I (each (fetch j) n).ir s
    have h:Fetched j i n s.M q.M:=ih (by omega)
    let a:Fin 32:=⟨n,hn⟩
    obtain ⟨hv,hr,hk⟩:=fetch_one (s:=q) I i a h.inv
      ((h.frame _ (by unfold skip;omega)).trans hc)
    rw [each,Dense.Op.ir,semXIR_seq]
    refine ⟨hv,?_,?_⟩
    · intro b hb
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with he|hl
      · have he':b=a:=Fin.ext he
        subst b
        rw [hr]
        cases hu:link j a with
        | none => rfl
        | some u =>
          have:=(cache_bounds i (link_lt j a hu)).1
          exact h.frame _ (by unfold skip;omega)
      exact (hk (96+b.val) (by omega) (by unfold a;dsimp;omega) (by omega)).trans (h.read b hl)
    intro k he
    unfold skip at he
    exact (hk k he.1 (by unfold a;dsimp;omega) he.2.2).trans (h.frame _ (by unfold skip;omega))
def vector (j:Side) (W:ℕ→Word) (i:Fin 16):E2 :=
  cast.symm (Physical.join (scalar (item W (link j (finProdFinEquiv (i,(0:Fin 2))))))
    (scalar (item W (link j (finProdFinEquiv (i,(1:Fin 2)))))))
def answer (j:Side) (f:Terms p m) (W:ℕ→Word) :=
  cast.symm (value f (vector j W))
theorem vector_eq {v:Fin 16→E2} {W:ℕ→Word} (h:Image j W v) :
    vector j W=v:=by
  funext i
  rw [vector,h i,RingEquiv.symm_apply_apply]
structure Weights (f:Terms p m) (M:Mem):Prop where
  zero:readPair M 32=0
  coeffs:table 64 (cast ∘ coeff f) M
theorem Weights.move (h:Weights f M) (hk : ∀ k,32≤k→k < 96→ rd N k=rd M k) :
    Weights f N:=by
  have hp (k) (hl:32≤k) (hu:k+1 < 96):readPair N k=readPair M k:=by
    rw [readPair,readPair,hk k hl (by omega),hk (k+1) (by omega) hu]
  exact ⟨(hp _ (by decide) (by decide)).trans h.zero,
    fun i => (hp (64+2*i.val) (by omega) (by omega)).trans (h.coeffs i)⟩
theorem Fetched.pair (h:Fetched j i 32 M N) (a:Fin 16) :
    readPair N (96+2*a.val)=cast (vector j (fromCache j i.val M) a):=by
  have hx (b:Fin 2) :
      rd N (96+(2*a.val+b.val)) =
        item (fromCache j i.val M) (link j (finProdFinEquiv (a,b))):=by
    have e:(finProdFinEquiv (a,b)).val=2*a.val+b.val:=Nat.add_comm _ _
    exact (congrArg (fun t => rd N (96+t)) e.symm).trans (h.read _ (Fin.isLt _))
  rw [vector,RingEquiv.apply_symm_apply,readPair,Nat.add_assoc]
  exact congrArg₂ Physical.join (congrArg scalar (hx 0)) (congrArg scalar (hx 1))
theorem combine_spec (hw:Weights f M) (h:Fetched j i 32 M N) :
    let R:=runPrims combine N
    Inv R∧readPair R 144=cast (answer j f (fromCache j i.val M)) ∧
    ∀ k,32≤k→(k < 144∨145 < k)→ rd R k=rd N k:=by
  have hN:Weights f N :=
    hw.move (fun k hl hu => h.frame k (by unfold skip;omega))
  have hs:256≤N.size:=h.inv.1
  have he (a:Fin 16) :
      (inner a).eval N=cast (coeff f a) * cast (vector j (fromCache j i.val M) a):=by
    simp only [inner,Product.eval,h.pair,hN.zero,add_zero,hN.coeffs a,Function.comp_apply]
  obtain ⟨hi,hk,hv⟩:=roll_spec inner
    (fun a => by simp only [Product.legal,inner];omega) h.inv
  simp only [combine,runPrims_append]
  refine ⟨inv_runPrims (pairAdd_wf (by decide)) hi,?_,?_⟩
  · rw [pairAdd_spec (by rw [size_runPrims];omega) (by decide) (by decide),hv,
      hk.pair 32 le_rfl,hN.zero,add_zero,answer,RingEquiv.apply_symm_apply,value]
    exact Finset.sum_congr rfl fun a _ => he a
  exact fun k hl hu => (pairAdd_keep hu).trans (hk k hl)
end
end ProjectedRow.Fold
end

-- ProjectedSwitchProgram.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open Delivery Recode
open Lvm6.Hybrid
open ProjectedRow.Collect (length)
open ProjectedOuterRecovery
open Physical.Machine
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
attribute [local irreducible] rd semXIR runPrims scalar
variable {j:Side} {p m:ℕ} {f:Terms p m} {s:St} {M N:Mem}
theorem bump_spec (j:Side) (n:ℕ) (hi:Inv M)
    (hc:rd M 130=toWord (cacheAddr j n)) (hp:rd M 131=toWord n) :
    let N:=runPrims (bump j) M
    Inv N∧rd N 130=toWord (cacheAddr j (n+1))∧rd N 131=toWord (n+1) ∧
      ∀ k,k < 130∨132 < k→ rd N k=rd M k:=by
  have hs:256≤M.size:=hi.1
  have ho:rd M cOne=toWord 1:=hi.2 _ (by decide)
  refine ⟨inv_runPrims (by simp +decide [bump,Prim.dst]) hi,?_,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hc,
       add_toWord,cacheAddr,Nat.succ_mul,Nat.add_assoc]
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hp,ho,add_toWord]
  intro k hk
  simp (disch:=omega) only [bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
structure Done (j:Side) (f:Terms p m) (i:Fin (length j)) (M N:Mem):Prop where
  inv:Inv N
  weights:Weights f N
  cache:rd N 130=toWord (cacheAddr j (i.val+1))
  index:rd N 131=toWord (i.val+1)
  cells : ∀ l:Fin (lanes j),Geo.Cell (small j) N (foldedAt j l.val i.val)
    (piece j (answer j f (fromCache j i.val M)) l)
  frame : ∀ k,256≤k→(∀ l:Fin (lanes j),k≠foldedAt j l.val i.val)→ rd N k=rd M k
theorem body_spec (I:Array Word) (i:Fin (length j)) (hi:Inv s.M)
    (hr:2^34≤s.M.size) (hw:Weights f s.M)
    (hc:rd s.M 130=toWord (cacheAddr j i.val)) (hp:rd s.M 131=toWord i.val) :
    Done j f i s.M (semXIR I (body j).ir s).M:=by
  let A:=semXIR I (each (fetch j) 32).ir s
  let B:=semXIR I (.blk combine) A
  let C:=semXIR I (separate j).ir B
  let D:=semXIR I (each (save j) (lanes j)).ir C
  have hA:Fetched j i 32 s.M A.M:=fetch_spec I i hi hc 32 le_rfl
  have hB:B.M=runPrims combine A.M:=by simp only [B,semXIR]
  obtain ⟨hb,hx,kb⟩:=combine_spec hw hA
  rw [← hB] at hb hx kb
  have frameB (k) (hl:32≤k) (hu:k < 96∨k=130∨k=131∨256≤k) :
      rd B.M k=rd s.M k :=
    (kb _ hl (by omega)).trans (hA.frame _ (by unfold skip;omega))
  have wB:Weights f B.M:=hw.move (fun k hl hu => frameB _ hl (.inl hu))
  obtain ⟨hc',hs,kc⟩:=separate_spec (s:=B) I j hb wB.zero hx
  have frameC (k) (hl:32≤k) (hu:k < 96∨k=130∨k=131∨256≤k) :
      rd C.M k=rd s.M k :=
    (kc _ hl (by omega)).trans (frameB _ hl hu)
  have hroom:2^34≤C.M.size:=by
    unfold C B A;rw [size_sem,size_sem,size_sem];exact hr
  have hd:Saved j i (lanes j) C.M D.M :=
    save_spec I i hc' hroom ((frameC _ (by decide) (by decide)).trans hp) _ le_rfl
  have frameD (k) (hl:32≤k) (hu:k < 96∨k=130∨k=131) :
      rd D.M k=rd s.M k :=
    (hd.frame _ hl (by omega) (fun l _ => by have:=(folded_place l i).1;omega)).trans
      (frameC _ hl (by omega))
  obtain ⟨he,hec,hep,ke⟩:=bump_spec j i.val hd.inv
    ((frameD _ (by decide) (by decide)).trans hc) ((frameD _ (by decide) (by decide)).trans hp)
  simp only [body,Dense.Op.ir,semXIR_seq]
  change Done _ _ _ _ (semXIR I (.blk (bump j)) D).M
  rw [semXIR]
  refine ⟨he,hw.move ?_,hec,hep,?_,?_⟩
  · exact fun k hl hu => (ke _ (by omega)).trans (frameD _ hl (.inl hu))
  · intro l
    have:=(folded_place l i).1
    exact (hs l).move ((ke _ (by omega)).trans (hd.cells l l.isLt))
  intro k hk hn
  exact (ke k (by omega)).trans ((hd.frame k (by omega) (by omega)
    (fun l _ => hn l)).trans (frameC k (by omega) (by omega)))
theorem answer_ext {W V:ℕ→Word} (h : ∀ k,k < Rhs.sourceWidth j→W k=V k) :
    answer j f W=answer j f V:=by
  have he (a:Fin 32):item W (link j a)=item V (link j a):=by
    cases hh:link j a with
    | none => rfl
    | some u => exact h u (link_lt j a hh)
  have hq:vector j W=vector j V:=by funext i;rw [vector,vector,he,he]
  rw [answer,answer,hq]
structure Status (j:Side) (f:Terms p m) (M:Mem) (n:ℕ) (s:St):Prop where
  inv:Inv s.M
  room:2^34≤s.M.size
  weights:Weights f s.M
  cache:rd s.M 130=toWord (cacheAddr j n)
  index:rd s.M 131=toWord n
  cells : ∀ i:Fin (length j),i.val < n → ∀ l:Fin (lanes j),
    Geo.Cell (small j) s.M (foldedAt j l.val i.val) (piece j (answer j f (fromCache j i.val M)) l)
  frame : ∀ k,256≤k→ outside j k→ rd s.M k=rd M k
variable {n:ℕ}
theorem Status.move {q:St} (h:Status j f M n s)
    (hi:Inv q.M) (hs:q.M.size=s.M.size)
    (hk : ∀ k,32≤k→k≠200→ rd q.M k=rd s.M k):Status j f M n q:=by
  refine ⟨hi,hs.symm ▸ h.room,h.weights.move (fun k hl hu => hk k hl (by omega)),
    (hk _ (by decide) (by decide)).trans h.cache,(hk _ (by decide) (by decide)).trans h.index,?_,?_⟩
  · intro i hn l
    have:=(folded_place l i).1
    exact (h.cells i hn l).move (hk _ (by omega) (by omega))
  exact fun k hl hu => (hk k (by omega) (by omega)).trans (h.frame k hl hu)
theorem advance (I:Array Word) (hn:n < length j) (h:Status j f M n s) :
    Status j f M (n+1) (decS 200 (semXIR I (body j).ir s)):=by
  let i:Fin (length j):=⟨n,hn⟩
  let q:=semXIR I (body j).ir s
  have a:Done j f i s.M q.M:=body_spec I i h.inv h.room h.weights h.cache h.index
  have hq:Status j f M (n+1) q:=by
    refine ⟨a.inv,by unfold q;rw [size_sem];exact h.room,a.weights,a.cache,a.index,?_,?_⟩
    · intro b hb l
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with he|hl
      · have e:b=i:=Fin.ext he
        subst b
        have hc:answer j f (fromCache j i.val s.M)=answer j f (fromCache j i.val M) :=
          answer_ext (fun k hk => h.frame _ (cache_bounds i hk).1 (.inl (cache_bounds i hk).2.1))
        rw [← hc]
        exact a.cells l
      exact (h.cells b hl l).move (a.frame _ (folded_place l b).1
        (fun u e => (Nat.ne_of_lt hl) (congrArg Fin.val (folded_unique e).2)))
    intro k hk hp
    refine (a.frame k hk ?_).trans (h.frame k hk hp)
    intro l
    obtain ⟨_,hlo,hhi,_⟩:=folded_place l i
    unfold outside at hp;omega
  exact hq.move (inv_decS a.inv (by decide)) (size_decS ..) (fun k _ he => rd_decS he.symm _)
def start (j:Side):XIR := .seq (.blk (prepareWeights (step j))) (.blk (beginAt j))
private theorem start_state (Q:Mem) (a:St)
    (h:Config (step j) f 64 (coeff f) Q) (hm:a.M=runPrims (beginAt j) Q)
    (hsz:2^34≤a.M.size) (hkeep:∀ k,256≤k→ rd Q k=rd M k) :
    Status j f M 0 a∧rd a.M 133=toWord (length j):=by
  let R:=runPrims (beginAt j) Q
  have hw:Weights f Q:=⟨h.zero,h.prior⟩
  have hs:256≤Q.size:=h.inv.1
  have hk (k) (hu:k < 130∨133 < k):rd R k=rd Q k:=by
    simp (disch:=omega) only [R,beginAt,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  refine ⟨⟨?_,hsz,?_,?_,?_,fun b hb => False.elim (Nat.not_lt_zero b.val hb),?_⟩,?_⟩
  · rw [hm]
    exact inv_runPrims (by simp +decide [beginAt,Prim.dst]) h.inv
  · rw [hm]
    exact hw.move (fun k _ hu => hk k (by omega))
  · rw [hm]
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [beginAt,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,cacheAddr,Nat.zero_mul,Nat.add_zero]
  · rw [hm]
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [beginAt,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
    rfl
  · intro k hl _
    rw [hm]
    exact (hk _ (by omega)).trans (hkeep k hl)
  · rw [hm]
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [beginAt,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
private theorem blocks (I:Array Word) (p q:List Prim) (a:St) :
    (semXIR I (.seq (.blk p) (.blk q)) a).M=runPrims q (runPrims p a.M):=by
  simp only [semXIR_seq,semXIR]
theorem start_spec (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (ht:Loaded (step j) f s.M) :
    let t:=semXIR I (start j) s
    Status j f s.M 0 t∧rd t.M 133=toWord (length j):=by
  exact start_state _ _ (prepareWeights_spec hi ht) (blocks I _ _ s)
    (by rw [size_sem]; exact hr) (prepare_keep _ _)
private theorem prefix_loop (I:Array Word) (p q r:XIR) (a:St) (P:St→Prop)
    (h:P (semXIR I r (semXIR I (.seq p q) a))) :
    P (semXIR I (.seq p (.seq q r)) a):=by
  simp only [semXIR_seq] at h ⊢
  exact h
theorem sweep (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (ht:Loaded (step j) f s.M) :
    Status j f s.M (length j) (semXIR I (program j).ir s):=by
  let t:=semXIR I (start j) s
  let q:St:=⟨entryK 200 133 (toWord (length j)) t.M,t.o⟩
  obtain ⟨h,hc⟩:=start_spec I hi hr ht
  have hq:Status j f s.M 0 q :=
    h.move (inv_entryK h.inv (by decide)) (size_entryK ..)
      (fun k hk he => entryK_frame _ he.symm (by unfold cTmp;omega))
  have hn:length j < 2^64:=by cases j <;> decide
  refine prefix_loop I (.blk (prepareWeights (step j))) (.blk (beginAt j))
    (.loopK 200 133 (toWord (length j)) (body j).ir) s (Status j f s.M (length j)) ?_
  change Status _ _ _ _ (semXIR I _ t)
  rw [loopK_eq I (c:=200) (n:=133) (K:=toWord (length j)) (body j).ir t h.inv (by decide) (by unfold regs;decide) (by decide) hc,toNat_toWord hn]
  simpa only [Nat.zero_add] using iterL_ind (m:=length j)
    (Status j f s.M) (fun _ _ hl hh => advance I hl hh) (length j) 0 q (by omega) hq
attribute [local irreducible] Fintype.card Finset.univ
open Channels (bigCache midCache)
theorem outer_answer (z:First) (i:ProjectedSwitch.Site) (h:i∈ProjectedPack.sites z.Y) :
    answer .first z.terms (bigCache z.Y i) =
      ProjectedSwitch.folded z.two (FE2.toE2 z.terms.x) i:=by
  apply cast.injective
  rw [answer,RingEquiv.apply_symm_apply,vector_eq (image_outer z.Y i h),outer_value]
theorem middle_answer (z:Second) (i:ProjectedSwitch.Last.Index) :
    answer .middle z.terms (midCache z.init.Y i) =
      ProjectedSwitch.Last.folded z.two (FE2.toE2 z.terms.x) i:=by
  apply cast.injective
  rw [answer,RingEquiv.apply_symm_apply,vector_eq (image_middle z.init.Y i),
    ← cast_eq_dot,ProjectedSwitch.atPoint_eq]
  rfl
theorem outer_spec (z:First) (L:Log) (I:Array Word) {s:St}
    (hi:Inv s.M) (hr:2^34≤s.M.size) (ht:Loaded .outer z.terms s.M)
    (hc : ∀ i∈z.available L,∀ k,k < Rhs.sourceWidth .first →
       rd s.M (bigMap.c+i.val*Rhs.sourceWidth .first+k)=bigCache z.Y i k) :
    let N:=(semXIR I (program .first).ir s).M
    Inv N∧Received .first (z.available L) (outerLanes z) N ∧
      ∀ k,256≤k→(k < Recode.folded .first∨encoded .first≤k)→ rd N k=rd s.M k:=by
  have h:=sweep (j:=.first) I hi hr ht
  refine ⟨h.inv,?_,h.frame⟩
  intro i ha l
  have he:answer .first z.terms (fromCache .first i.val s.M) =
      answer .first z.terms (bigCache z.Y i):=answer_ext (hc i ha)
  have hx:=h.cells i i.isLt l
  rw [he,outer_answer z i (Finset.mem_inter.mp ha).1] at hx
  exact hx
theorem middle_spec (z:Second) (L:Log) (I:Array Word) {s:St}
    (hi:Inv s.M) (hr:2^34≤s.M.size) (ht:Loaded .middle z.terms s.M)
    (hc : ∀ i∈z.available L,∀ k,k < Rhs.sourceWidth .middle →
       rd s.M (midMap.c+i.val*Rhs.sourceWidth .middle+k)=midCache z.init.Y i k) :
    let N:=(semXIR I (program .middle).ir s).M
    Inv N∧Received .middle (z.available L) (middleLanes z) N ∧
      ∀ k,256≤k→(k < Recode.folded .middle∨encoded .middle≤k)→ rd N k=rd s.M k:=by
  have h:=sweep (j:=.middle) I hi hr ht
  refine ⟨h.inv,?_,h.frame⟩
  intro i ha l
  have he:answer .middle z.terms (fromCache .middle i.val s.M) =
      answer .middle z.terms (midCache z.init.Y i):=answer_ext (hc i ha)
  have hx:=h.cells i i.isLt l
  rw [he,middle_answer z i] at hx
  exact hx
end
end ProjectedRow.Fold
end
