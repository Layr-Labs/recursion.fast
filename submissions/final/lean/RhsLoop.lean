import PackedProbes
import RowAddress

-- RhsCell.lean
section
namespace ProjectedRow.Rhs
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix.X Lvm6.Hybrid
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
inductive Mode | split | preserve | pad
def image:Mode→Word→Word
  | .split,w => mergeWord (Lut.component 0 w) (Lut.component 1 w)
  | .preserve,w => w
  | .pad,_ => 0
def combine:=[SuffixCheckBridge.Matrix.X.set 153 32,.op .shl 152 152 153,.op .or 151 152 151]
def act:Mode→List Prim
  | .split => Lut.limb 151 150 ++ combine
  | .preserve => [cp 151 150]
  | .pad => [SuffixCheckBridge.Matrix.X.set 151 0]
variable {M N:Mem} {s:St} {k x y:ℕ}
private theorem combine_spec (l:Mem) (hl:Inv l) (hl':2^34≤l.size) :
    Inv (runPrims combine l) ∧
    rd (runPrims combine l) 151=mergeWord (rd l 151) (rd l 152) ∧
    ∀ k,k < 5∨(6 < k∧k < 150)∨154≤k→ rd (runPrims combine l) k=rd l k:=by
  refine ⟨inv_runPrims (by decide +kernel) hl,?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [combine,SuffixCheckBridge.Matrix.X.set,runPrims_cons,runPrims_nil,Prim.run,
       rd_set_self,rd_set_ne,mergeWord]
    rfl
  intro k hk
  simp (disch:=omega) only [combine,SuffixCheckBridge.Matrix.X.set,runPrims_cons,runPrims_nil,
    Prim.run,rd_set_ne]
theorem act_ok (m:Mode) (h:Inv M) (hs:2^34≤M.size) :
    Inv (runPrims (act m) M) ∧
    rd (runPrims (act m) M) 151=image m (rd M 150) ∧
    ∀ k,k < 5∨(6 < k∧k < 150)∨154≤k→ rd (runPrims (act m) M) k=rd M k:=by
  cases m with
  | preserve =>
    refine ⟨inv_runPrims (by decide +kernel) h,?_,?_⟩
    · simp only [act,image,cp,runPrims_cons,runPrims_nil,Prim.run,
        rd_set_self (by omega:151 < M.size),XOp.eval,BitVec.or_self]
    intro k hk
    exact rd_set_ne (by omega:151≠k)
  | pad =>
    refine ⟨inv_runPrims (by decide +kernel) h,?_,?_⟩
    · exact rd_set_self (by omega:151 < M.size)
    intro k hk
    exact rd_set_ne (by omega:151≠k)
  | split =>
    let l:=runPrims (Lut.limb 151 150) M
    have hl:Inv l:=inv_runPrims (Lut.limb_wf (by decide)) h
    have hl':2^34≤l.size:=by unfold l; rw [size_runPrims];exact hs
    have he:rd l 151=Lut.component 0 (rd M 150)∧rd l 152=Lut.component 1 (rd M 150) :=
      Lut.limb_spec (d:=151) (a:=150) h (by decide) (by omega) (by decide) (by decide)
    have done:=combine_spec l hl hl'
    rw [act,runPrims_append]
    refine ⟨done.1,done.2.1.trans (congrArg₂ mergeWord he.1 he.2),?_⟩
    intro k hk
    exact (done.2.2 k hk).trans (Lut.limb_keep (by omega) (by omega))
def bump:List Prim:=[.op .add 160 160 cOne,.op .add 31 31 cOne]
def one (m:Mode):Dense.Op :=
  .load 150 160 ;; .block (act m) ;; .store 31 151 ;; .block bump
structure Ptr (x y:ℕ) (M:Mem):Prop where
  ok:Inv M
  hs:2^34≤M.size
  fromMem:rd M 160=toWord x
  toMem:rd M 31=toWord y
attribute [local irreducible] semXIR rd runPrims
theorem cell_spec (I:Array Word) (m:Mode) (h:Ptr x y s.M)
    (hx:x < 2^34) (hy:2^32≤y) (hu:y < 2^34) :
    let N:=(semXIR I (one m).ir s).M
    Ptr (x+1) (y+1) N∧rd N y=image m (rd s.M x) ∧
      ∀ k,154≤k→k≠160→k≠y→ rd N k=rd s.M k:=by
  let r:=semXIR I (.load 150 160) s
  let t:=semXIR I (.blk (act m)) r
  let u:=semXIR I (.store 31 151) t
  let v:=semXIR I (.blk bump) u
  have hr:Inv r.M:=inv_sem _ (by change 4≤150;decide) h.ok
  have hs:2^34≤r.M.size:=by unfold r;rw [size_sem];exact h.hs
  have hsz:=h.hs
  have hx':rd r.M 150=rd s.M x:=by
    simp only [r,semXIR,h.fromMem,toNat_toWord (by omega:x < 2^64),
      rd_set_self (by omega:150 < s.M.size)]
  have hrk (k) (hk:k≠150):rd r.M k=rd s.M k:=by
    unfold r
    rw [semXIR]
    exact rd_set_ne hk.symm
  obtain ⟨ht,he,hf⟩:=act_ok m hr hs
  have hs':2^34≤t.M.size:=by unfold t;rw [size_sem];exact hs
  have ht':t.M=runPrims (act m) r.M:=by unfold t;rw [semXIR]
  rw [← ht'] at ht he hf
  have ht₁:rd t.M 31=toWord y :=
    (hf _ (by decide)).trans ((hrk _ (by decide)).trans h.toMem)
  have hu':Inv u.M:=inv_sem _ (by simp only [WF,cTmp];omega) ht
  have hv':2^34≤u.M.size:=by unfold u;rw [size_sem];exact hs'
  have hv:Inv v.M:=inv_sem _ (by simp +decide [WF]) hu'
  have hw (k:ℕ) (hk:k≠cTmp) :
      rd u.M k=if k=y then image m (rd s.M x) else rd t.M k:=by
    have g:=rd_storeM (a:=31) (v:=151) ht ht₁ (by unfold regs;omega) (by omega)
      (by omega) (by unfold cTmp;omega) (by unfold cTmp;omega) hk
    rw [he,hx'] at g
    unfold u;rw [semXIR]; exact g
  have hp:rd u.M 31=toWord y :=
    (hw _ (by decide)).trans ((ite_eq_right (by omega)).trans ht₁)
  have hkeep (k) (hk:154≤k) (hne:k≠y):rd u.M k=rd s.M k :=
    (hw _ (by unfold cTmp;omega)).trans
      ((ite_eq_right hne).trans ((hf _ (by omega)).trans (hrk _ (by omega))))
  have hq:=(hkeep 160 (by decide) (by omega)).trans h.fromMem
  have ho:rd u.M cOne=toWord 1:=hu'.2 _ (by decide)
  have hlast (k) (hk:154≤k) (hne:k≠160):rd v.M k=rd u.M k:=by
    simp (disch:=omega) only [v,bump,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  simp only [one,Dense.Op.ir,semXIR_seq]
  refine ⟨⟨hv,?_,?_,?_⟩,(hlast y (by omega) (by omega)).trans
    ((hw _ (by unfold cTmp;omega)).trans (ite_eq_left rfl)),
    fun k hk hn hl => (hlast k hk hn).trans (hkeep k hk hl)⟩
  · rw [size_sem]; exact hv'
  · change rd v.M 160=_
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [v,bump,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hq,ho,add_toWord]
  · change rd v.M 31=_
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [v,bump,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hp,ho,add_toWord]
end
end ProjectedRow.Rhs
end

-- RhsRange.lean
section
namespace ProjectedRow.Rhs
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix.X
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
def range (m:Mode) (n:ℕ):Dense.Op :=
  .block [SuffixCheckBridge.Matrix.X.set 158 n] ;; .repeatK 201 158 n (one m)
def spare (k:ℕ):=(190≤k∧k < 200)∨2^21≤k
structure Copied (m:Mode) (x y:ℕ) (M:Mem) (i:ℕ) (s:St):Prop where
  ptr:Ptr (x+i) (y+i) s.M
  data : ∀ k,k < i→ rd s.M (y+k)=image m (rd M (x+k))
  frame : ∀ k,spare k→(k < y∨y+i≤k)→ rd s.M k=rd M k
variable {s:St} {x y n:ℕ} {m:Mode}
attribute [local irreducible] semXIR rd runPrims
theorem range_spec (I:Array Word) (m:Mode) (h:Ptr x y s.M)
    (hl:2^21≤x) (hx:x+n≤2^32) (hy:2^32≤y) (hu:y+n≤2^34) :
    Copied m x y s.M n (semXIR I (range m n).ir s):=by
  let q:=semXIR I (.blk [SuffixCheckBridge.Matrix.X.set 158 n]) s
  let u:St:=⟨entryK 201 158 (toWord n) q.M,q.o⟩
  have hs:=h.hs
  have hq:Inv q.M:=inv_sem _ (by simp +decide [WF,SuffixCheckBridge.Matrix.X.set,Prim.dst]) h.ok
  have hn:n < 2^64:=by omega
  have hr:rd q.M 158=toWord n:=by
    rw [show q.M=runPrims [SuffixCheckBridge.Matrix.X.set 158 n] s.M by unfold q;rw [semXIR]]
    simp only [SuffixCheckBridge.Matrix.X.set,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_self (by omega:158 < s.M.size)]
  have hk (k) (h₁:k≠201) (h₂:k≠158) (h₃:k≠cTmp) :
      rd u.M k=rd s.M k:=by
    have he:rd q.M k=rd s.M k:=by
      simp only [q,semXIR,SuffixCheckBridge.Matrix.X.set,runPrims_cons,runPrims_nil,
        Prim.run,rd_set_ne h₂.symm]
    exact (entryK_frame _ h₁.symm h₃.symm).trans he
  have h0:Copied m x y s.M 0 u:=by
    refine ⟨⟨inv_entryK hq (by decide),?_,?_,?_⟩,fun _ hh => by omega,?_⟩
    · unfold u q;rw [size_entryK,size_sem];exact hs
    · exact (hk 160 (by decide) (by decide) (by decide)).trans h.fromMem
    · exact (hk 31 (by decide) (by decide) (by decide)).trans h.toMem
    intro k hs _
    unfold spare at hs
    exact hk k (by omega) (by omega) (by unfold cTmp;omega)
  have step (i:ℕ) (t:St) (hi:i<n) (ht:Copied m x y s.M i t) :
      Copied m x y s.M (i+1) (decS 201 (semXIR I (one m).ir t)):=by
    obtain ⟨hp,he,hf⟩:=cell_spec I m ht.ptr (by omega) (by omega) (by omega)
    refine ⟨⟨inv_decS hp.ok (by decide),?_,?_,?_⟩,?_,?_⟩
    · rw [size_decS];exact hp.hs
    · rw [rd_decS (by decide:201≠160),← Nat.add_assoc];exact hp.fromMem
    · rw [rd_decS (by decide:201≠31),← Nat.add_assoc];exact hp.toMem
    · intro k hk
      rw [rd_decS (by omega:201≠y+k)]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hlt
      · rw [he,ht.frame _ (by unfold spare;omega) (.inl (by omega))]
      exact (hf _ (by omega) (by omega) (by omega)).trans (ht.data k hlt)
    intro k h₁ h₂
    have h₃:=h₁
    unfold spare at h₃
    rw [rd_decS (by omega:201≠k)]
    exact (hf _ (by omega) (by omega) (by omega)).trans (ht.frame k h₁ (by omega))
  rw [range,Dense.Op.ir,semXIR_seq,Dense.Op.ir,Dense.Op.ir]
  change Copied _ _ _ _ _ (semXIR I (.loopK 201 158 (toWord n) (one m).ir) q)
  rw [semXIR,Dense.entry_limit hq (by decide) (by unfold regs;decide) (by decide) (by decide)
     hr hn hn,min_self,toNat_toWord hn]
  simpa only [Nat.zero_add] using
    (iterL_ind (m:=n) (Copied m x y s.M) step n 0 u (by omega) h0)
def emit:Stage→Dense.Op
  | .first => range .split 24 ;; range .pad 14
  | .middle => range .preserve 32
def width:Stage→ℕ | .first => 38 | .middle => 32
def sourceWidth:Stage→ℕ | .first => 24 | .middle => 32
def expected (j:Stage) (v:ℕ→Word) (k:ℕ) :=
  match j with
  | .first => if k < 24 then image .split (v k) else 0
  | .middle => v k
structure Emitted (j:Stage) (x y:ℕ) (M N:Mem):Prop where
  ok:Inv N
  data : ∀ k,k < width j→ rd N (y+k)=expected j (fun i => rd M (x+i)) k
  frame : ∀ k,spare k→(k < y∨y+width j≤k)→ rd N k=rd M k
theorem emit_spec (I:Array Word) (j:Stage) (h:Ptr x y s.M)
    (hl:2^21≤x) (hx:x+width j≤2^32) (hy:2^32≤y) (hu:y+width j≤2^34) :
    Emitted j x y s.M (semXIR I (emit j).ir s).M:=by
  cases j with
  | middle =>
    have hc:=range_spec I .preserve h hl (n:=32) hx hy hu
    exact ⟨hc.ptr.ok,hc.data,hc.frame⟩
  | first =>
    change x+38≤2^32 at hx
    change y+38≤2^34 at hu
    have hc:=range_spec I .split h hl (n:=24) (by omega) hy (by omega)
    have hp:=range_spec I .pad hc.ptr (by omega) (n:=14) (by omega) (by omega) (by omega)
    rw [emit,Dense.Op.ir,semXIR_seq]
    refine ⟨hp.ptr.ok,?_,?_⟩
    · intro k hk
      change k < 38 at hk
      rw [expected]
      split
      · exact (hp.frame _ (by unfold spare;omega) (.inl (by omega))).trans (hc.data _ (by omega))
      rw [show y+k=y+24+(k-24) by omega]
      exact hp.data (k-24) (by omega)
    intro k h₁ h₂
    change k<y∨y+38≤k at h₂
    exact (hp.frame _ h₁ (by omega)).trans (hc.frame _ h₁ (by omega))
end
end ProjectedRow.Rhs
end

-- RhsAddress.lean
section
namespace ProjectedRow.Rhs
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (count length pos pos_eval Here beginRows)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
def area:Stage→ℕ | .first => Dense.rhsBase | .middle => Accum.Control.source+4096
def stride:Stage→ℕ | .first => 48 | .middle => 4128
def dst (j:Stage) (i:ℕ):=area j + pos i * stride j
def src (j:Stage) (b k:ℕ):=b + k * sourceWidth j
structure Window (j:Stage) (a b:ℕ):Prop where
  alo:2^27≤a
  ahi:a + count j≤b
  bhi:b + length j * sourceWidth j + 14≤2^32
theorem gap {j:Stage} {r c:ℕ} (h:r < c):dst j r + width j≤dst j c:=by
  cases j <;> unfold dst pos <;> simp only [stride,width] <;> split <;> split <;> omega
theorem bounds {j:Stage} {r:ℕ} (h:r < count j) :
    2^32≤dst j r∧dst j r + width j≤2^34:=by
  cases j
  · change r < 84186 at h
    change 2^32≤2^32+3*2^30 + pos r*48∧2^32+3*2^30 + pos r*48+38≤2^34
    unfold pos; split <;> omega
  change r < 12096 at h
  change 2^32≤2^33+2^26+4096+pos r*4128∧2^33+2^26+4096+pos r*4128 + 32≤2^34
  unfold pos; split <;> omega
theorem address {j:Stage} {a b k:ℕ} (h:Window j a b) (hk:k < length j) :
    2^27≤src j b k∧src j b k + width j≤2^32:=by
  have hm:=Nat.mul_le_mul_right (sourceWidth j) hk
  rw [Nat.succ_mul] at hm
  have hw:width j≤sourceWidth j + 14:=by cases j <;> decide
  obtain ⟨_,_,_⟩:=h
  unfold src
  omega
def calculate (j:Stage) (b:ℕ):List Prim :=
  [X.set 144 (sourceWidth j),X.set 145 b,.op .mul 160 143 144,.op .add 160 145 160,
   X.set 144 68089,.op .ltu 145 144 191,X.set 144 6,.op .mul 145 145 144,
   .op .add 145 191 145,X.set 144 (stride j),.op .mul 145 145 144,
   X.set 144 (area j),.op .add 31 144 145,
   .op .add 190 190 cOne,.op .add 191 191 cOne]
def setup (j:Stage) (b:ℕ):Dense.Op := .load 143 190 ;; .block (calculate j b)
def row (j:Stage) (b:ℕ):Dense.Op:=setup j b ;; emit j
def build (j:Stage) (a b:ℕ):Dense.Op :=
  .block (beginRows j a) ;; .repeatK 200 192 (count j) (row j b)
structure Prepared (M N:Mem) (j:Stage) (a b i k:ℕ):Prop where
  ok:Inv N
  update:Here a (i+1) N
  index:rd N 143=toWord k
  seed:rd N 160=toWord (src j b k)
  target:rd N 31=toWord (dst j i)
  keep : ∀ t,2^21≤t→ rd N t=rd M t
theorem setup_spec (I:Array Word) {s:St} {j:Stage} {a b i k:ℕ}
    (h:Window j a b) (hi:i < count j)
    (hv:Inv s.M) (hs:2^34≤s.M.size)
    (hh:Here a i s.M) (hslot:rd s.M (a+i)=toWord k) :
    Prepared s.M (semXIR I (setup j b).ir s).M j a b i k:=by
  have hb:a+i < 2^64:=by obtain ⟨_,_,_⟩:=h;omega
  have hsmall:i < 2^64:=by omega
  have hc:rd s.M cOne=toWord 1:=hv.2 _ (by decide)
  have hw:WF (setup j b).ir:=by
    simp +decide [setup,Dense.Op.ir,calculate,X.set,WF,Prim.dst]
  have hnew:=inv_sem I hw hv
  refine ⟨hnew,⟨?_,?_⟩,?_,?_,?_,?_⟩
  all_goals
    try intro t ht
    simp (disch:=first | decide | omega | ((try simp only [size_set]);omega)) only
      [setup,Dense.Op.ir,semXIR,calculate,X.set,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,
       rd_set_self,hh.cursor,hh.counter,hslot,hc,toNat_toWord hb,pos_eval _ hsmall,add_toWord,mul_toWord]
  all_goals first | (rw [Nat.add_assoc]) | rfl
theorem check_eq (j:Stage) (a b:ℕ) :
    (build j a b).check 200=(build j 0 0).check 200:=by
  simp only [build,row,setup,beginRows,calculate,Dense.Op.check,X.set,List.all_cons,Prim.dst]
theorem fuel_eq (j:Stage) (a b:ℕ) :
    (build j a b).fuel=(build j 0 0).fuel:=by
  simp only [build,row,setup,beginRows,calculate,Dense.Op.fuel,List.length_cons]
theorem size_eq (j:Stage) (a b:ℕ) :
    (build j a b).size=(build j 0 0).size:=by
  simp only [build,row,setup,beginRows,calculate,Dense.Op.size,List.length_cons]
theorem certify {j:Stage} (a b f c:ℕ) (h:(build j 0 0).check 200)
    (hf:(build j 0 0).fuel=f) (hc:(build j 0 0).size=c) :
    Fixed (build j a b).ir f 0 c:=by
  rw [← hf,← hc,← fuel_eq j a b,← size_eq j a b]
  exact Dense.Op.valid (p:=build j a b) ((check_eq _ _ _).trans h)
private theorem outer_shape (x y:List Prim) (hx:x.length=385) (hy:y.length=385)
    (cx:x.all (fun p => Dense.Op.available p.dst)=true)
    (cy:y.all (fun p => Dense.Op.available p.dst)=true) :
    let cell:Dense.Op:=.load 150 160 ;; .block ((x ++ y) ++ combine) ;; .store 31 151 ;; .block bump
    let chunk:Dense.Op:=.block [X.set 158 24] ;; .repeatK 201 158 24 cell
    let p:Dense.Op:=.block (beginRows .first 0) ;;
      .repeatK 200 192 (count .first) (setup .first 0 ;; (chunk ;; range .pad 14))
    p.check 200=true ∧ p.fuel=3172296866 ∧ p.size=1646:=by
  simp only [Dense.Op.check,Dense.Op.fuel,Dense.Op.size,List.length_append,List.all_append,hx,hy,cx,cy]
  exact ⟨rfl,rfl,rfl⟩
theorem outer_fixed (a b:ℕ):Fixed (build .first a b).ir 3172296866 0 1646 :=by
  have ht (g:Word→Word) (d:ℕ) (hd:d=151∨d=152) :
      (Lvm6.Hybrid.Lut.table g d 150).all (fun p => Dense.Op.available p.dst)=true:=by
    refine List.all_eq_true.mpr ?_
    intro p hp
    rcases Lvm6.Hybrid.Lut.written g d 150 64 p hp with h|h|h <;>
      rw [h] <;> rcases hd with rfl|rfl <;> decide
  have h:=outer_shape _ _
    (Lvm6.Hybrid.Lut.table_length (Lvm6.Hybrid.Lut.component 0) 151 150)
    (Lvm6.Hybrid.Lut.table_length (Lvm6.Hybrid.Lut.component 1) 152 150)
    (ht _ _ (.inl rfl)) (ht _ _ (.inr rfl))
  exact certify (j:=.first) a b _ _ h.1 h.2.1 h.2.2
theorem middle_fixed (a b:ℕ):Fixed (build .middle a b).ir 6350414 0 75 :=
  certify (j:=.middle) a b _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
end
end ProjectedRow.Rhs
end

-- RhsLoop.lean
section
namespace ProjectedRow.Rhs
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (count length pos pos_eval Here beginRows)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
structure Plan (j:Stage) where
  index:Fin (count j)→ℕ
  bound : ∀ i,index i < length j
  words:Fin (count j)→ℕ→Word
variable {j:Stage} {a b i n:ℕ} {M N:Mem} {s:St} {P:Plan j}
def Supplies (P:Plan j) (a b:ℕ) (M:Mem) :=
  ∀ i:Fin (count j),rd M (a+i.val)=toWord (P.index i) ∧
    ∀ k,k < sourceWidth j→ rd M (src j b (P.index i) + k)=P.words i k
def Correct (P:Plan j) (M:Mem) (r:Fin (count j)) :=
  ∀ l,l < width j→ rd M (dst j r.val+l)=expected j (P.words r) l
theorem use_cell (j:Stage) (u v:ℕ→Word) (k:ℕ) (h:k < width j)
    (he : ∀ l,l < sourceWidth j→u l=v l) :
    expected j u k=expected j v k:=by
  cases j
  · rw [expected,expected];split
    · rw [he k (by assumption)]
    rfl
  exact he k h
def separate (j:Stage) (n k:ℕ) :=
  ∀ r,r < n→k < dst j r∨dst j r + width j≤k
structure Progress (P:Plan j) (a:ℕ) (M:Mem) (n:ℕ) (s:St):Prop where
  valid:Inv s.M
  room:2^34≤s.M.size
  now:Here a n s.M
  done : ∀ r:Fin (count j),r.val < n→Correct P s.M r
  keep : ∀ k,2^21≤k→separate j n k→ rd s.M k=rd M k
theorem Correct.transfer {r:Fin (count j)} (h:Correct P M r)
    (hk : ∀ k,dst j r.val≤k→k < dst j r.val + width j→ rd N k=rd M k) :
    Correct P N r:=by
  intro l hl
  exact (hk _ (by omega) (by omega)).trans (h l hl)
theorem Progress.low (h:Progress P a M i s) (hi:i≤count j) (k:ℕ)
    (hk:2^21≤k) (hl:k < 2^32):rd s.M k=rd M k:=by
  apply h.keep k hk
  intro r hr
  exact .inl (hl.trans_le (bounds (hr.trans_le hi)).1)
attribute [local irreducible] semXIR rd runPrims
theorem advance (I:Array Word) (hw:Window j a b)
    (hd:Supplies P a b M) (hi:i < count j) (h:Progress P a M i s) :
    Progress P a M (i+1) (decS 200 (semXIR I (row j b).ir s)):=by
  let r:Fin (count j):=⟨i,hi⟩
  let t:=semXIR I (setup j b).ir s
  let u:=semXIR I (emit j).ir t
  have ha:=hw.alo
  have hb:=hw.ahi
  have hc:=hw.bhi
  have hp:Prepared s.M t.M j a b i (P.index r):=setup_spec I hw hi h.valid h.room h.now
    ((h.low hi.le _ (by omega) (by omega)).trans (hd r).1)
  have hlo (k:ℕ) (hk:2^21≤k) (hu:k < 2^32):rd t.M k=rd M k :=
    (hp.keep _ hk).trans (h.low hi.le k hk hu)
  have htroom:2^34≤t.M.size:=by unfold t;rw [size_sem];exact h.room
  obtain ⟨hs₁,hs₂⟩:=address hw (P.bound r)
  obtain ⟨hd₁,hd₂⟩:=bounds hi
  have hf:Emitted j (src j b (P.index r)) (dst j i) t.M u.M :=
    emit_spec I j ⟨hp.ok,htroom,hp.seed,hp.target⟩ (by omega) hs₂ hd₁ hd₂
  rw [row,Dense.Op.ir,semXIR_seq]
  change Progress P a M (i+1) (decS 200 u)
  have hkept (k:ℕ) (hk:2^21≤k) (hsep:k < dst j i∨dst j i + width j≤k) :
      rd (decS 200 u).M k=rd s.M k :=
    (rd_decS (by omega:200≠k) _).trans
      ((hf.frame k (by unfold spare;omega) hsep).trans (hp.keep k hk))
  refine ⟨inv_decS hf.ok (by decide),?_,⟨?_,?_⟩,?_,?_⟩
  · unfold u;rw [size_decS,size_sem];exact htroom
  · rw [rd_decS (by decide:200≠190)]
    exact (hf.frame 190 (by unfold spare;decide) (.inl (by omega))).trans hp.update.cursor
  · rw [rd_decS (by decide:200≠191)]
    exact (hf.frame 191 (by unfold spare;decide) (.inl (by omega))).trans hp.update.counter
  · intro l hl
    have hl₀:=(bounds l.isLt).1
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hl) with he|he
    · have el:l=r:=Fin.ext he
      subst l
      have hv:Correct P u.M r:=by
        intro c hcc
        refine (hf.data c hcc).trans (use_cell j _ _ c hcc ?_)
        intro k hk
        have hsize:sourceWidth j≤width j:=by cases j <;> decide
        exact (hlo _ (by omega) (by omega)).trans ((hd r).2 k hk)
      exact hv.transfer (fun k hk _ => rd_decS (by omega:200≠k) _)
    have hgap:=gap (j:=j) he
    exact (h.done l he).transfer (fun k hk hhi => hkept k (by omega) (.inl (by omega)))
  · intro k hk sep
    exact (hkept k hk (sep _ (by omega:i < i+1))).trans
      (h.keep k hk (fun l hl => sep l (by omega)))
theorem initial (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size) (P:Plan j) (a:ℕ) :
    let t:=semXIR I (.blk (beginRows j a)) s
    Progress P a s.M 0 t∧rd t.M 192=toWord (count j):=by
  refine ⟨⟨inv_sem I (by simp +decide [beginRows,X.set,WF,Prim.dst]) hi,
    by rw [size_sem];exact hs,⟨?_,?_⟩,fun _ hh => by omega,?_⟩,?_⟩
  all_goals
    try intro k hk _
    simp (disch:=first | decide | omega | ((try simp only [size_set]);omega)) only
      [beginRows,semXIR,X.set,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,Nat.add_zero]
theorem build_spec (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hw:Window j a b) (hd:Supplies P a b s.M) :
    Progress P a s.M (count j) (semXIR I (build j a b).ir s):=by
  let t:=semXIR I (.blk (beginRows j a)) s
  let u:St:=⟨entryK 200 192 (toWord (count j)) t.M,t.o⟩
  obtain ⟨ht,hr⟩:=initial (s:=s) I hi hs P a
  have hu:Progress P a s.M 0 u:=by
    refine ⟨inv_entryK ht.valid (by decide),?_,⟨?_,?_⟩,fun _ hh => by omega,?_⟩
    · unfold u; rw [size_entryK];exact ht.room
    · exact (entryK_frame _ (by decide) (by decide)).trans ht.now.cursor
    · exact (entryK_frame _ (by decide) (by decide)).trans ht.now.counter
    intro k hk sep
    exact (entryK_frame _ (by omega) (by unfold cTmp;omega)).trans (ht.keep _ hk sep)
  have hn:count j < 2^64:=by cases j <;> decide
  rw [build,Dense.Op.ir,semXIR_seq,Dense.Op.ir,Dense.Op.ir]
  change Progress P a s.M (count j) (semXIR I (.loopK 200 192 (toWord (count j)) (row j b).ir) t)
  rw [semXIR,Dense.entry_limit (M:=t.M) (c:=200) (n:=192) (k:=count j) ht.valid (by decide) (by unfold regs;decide) (by decide) (by decide) hr hn hn,
    min_self,toNat_toWord hn]
  simpa only [Nat.zero_add] using (iterL_ind (m:=count j)
    (Progress P a s.M) (fun _ _ h g => advance I hw hd h g) (count j) 0 u (by omega) hu)
end
end ProjectedRow.Rhs
end
