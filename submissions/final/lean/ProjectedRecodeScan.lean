import ProjectedRecodeFlags

-- ProjectedRecodeRules.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace Mark
variable {j:Stage} {i:ℕ} {M N:Mem} {s:St}
open SuffixCheckBridge.Matrix.X.Geo (Cell)
attribute [local irreducible] semXIR rd runPrims
structure Field where
  start:ℕ
  step:ℕ
def Field.atPos (b:Field) (i:ℕ):=b.start + b.step*i
inductive Mode | nonzero | earlier | same
structure Rule where
  mode:Mode
  x:Field
  y:Field
def Mode.holds (p:Mode) (x y:Word):Prop :=
  match p with
  | .nonzero => x≠0
  | .earlier => x≠0∧x < y
  | .same => x=y
def Rule.holds (t:Rule) (M:Mem) (i:ℕ) :=
  t.mode.holds (rd M (t.x.atPos i)) (rd M (t.y.atPos i))
def Limit (j:Stage) (t:Rule) (i:ℕ):Prop :=
  flags j + length j≤t.x.atPos i∧t.x.atPos i < 2^64 ∧
  flags j + length j≤t.y.atPos i∧t.y.atPos i < 2^64
def member (j:Stage):Rule:=⟨.nonzero,⟨leaf j,1⟩,⟨root j,0⟩⟩
def before (j:Stage) (k:ℕ):Rule :=
  ⟨.earlier,⟨setupBase j+k,setupCount j⟩,⟨root j,0⟩⟩
def equal (j:Stage) (l:ℕ):Rule :=
  ⟨.same,⟨folded j+l*length j,1⟩,⟨encoded j+l*length j,1⟩⟩
def rules (j:Stage) :=
  member j :: ((List.range (setupCount j)).map (before j) ++ (List.range (lanes j)).map (equal j))
theorem limit (hi:i < length j) (t:Rule) (ht:t∈rules j):Limit j t i:=by
  simp only [rules,List.mem_cons,List.mem_append,List.mem_map,List.mem_range] at ht
  rcases ht with h|⟨k,hk,h⟩|⟨l,hl,h⟩
  · subst t
    cases j
    · change i < 4194304 at hi
      change 138412032≤2332033024 + 1*i∧2332033024 + 1*i < 2^64 ∧
        138412032≤2147483648 + 0*i∧2147483648 + 0*i < 2^64
      omega
    change i < 2097152 at hi
    change 538968064≤2860515328 + 1*i∧2860515328 + 1*i < 2^64 ∧
        538968064≤2684354560 + 0*i∧2684354560 + 0*i < 2^64
    omega
  · subst t
    cases j <;> simp only [Limit,before,Field.atPos,setupBase,setupCount,root,flags,length] at * <;> omega
  subst t
  have hne:Stage.middle≠Stage.first:=by decide
  cases j <;> simp only [Limit,equal,Field.atPos,folded,encoded,lanes,flags,length,hne,↓reduceIte] at * <;> omega
theorem cell_unique {x y:K} {b:Bool} {k k':ℕ} (hx:Cell b M k x) (hy:Cell b M k' y) :
    rd M k=rd M k'↔y=x:=by
  rw [← hx.2,← hy.2]
  constructor
  · intro h;rw [h]
  intro h
  cases b
  · exact Machine.scalar_inj h.symm
  exact Lvm6.Hybrid.Lut.eval32_inj (hx.1 rfl) (hy.1 rfl) h.symm
theorem tests {Ω:Finset (Fin (length j))} {f g:WordArray j}
    (hp:Present j Ω M) (hr:Received j Ω f M) (he:Produced j Ω g M) (p:Fin (length j)) :
    (∀ t∈rules j,t.holds M p.val)↔p∈matchesAt j Ω f g:=by
  simp only [rules,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,List.mem_range,
    member,before,equal,Rule.holds,Mode.holds,Field.atPos,one_mul,zero_mul,Nat.add_zero,
    matchesAt,Finset.mem_filter]
  rw [← and_assoc]
  have hx:(rd M (leaf j + p.val)≠0 ∧
    ∀ k < setupCount j,rd M (setupBase j + k + setupCount j * p.val)≠0 ∧
      rd M (setupBase j + k + setupCount j * p.val) < rd M (root j))↔p∈Ω:=by
    rw [hp p,available]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro k
    unfold setupSlot
    rw [add_right_comm (setupBase j) k]
  rw [hx]
  apply and_congr_right
  intro hm
  constructor
  · intro h;funext l;exact (cell_unique (hr p hm l) (he p hm l)).mp (h _ l.isLt)
  intro h l hl
  exact (cell_unique (hr p hm ⟨l,hl⟩) (he p hm ⟨l,hl⟩)).mpr (congrFun h _)
def bit (P:Prop):Word:=if P then 1 else 0
theorem bit_and (p q:Prop):XOp.and.eval (bit p) (bit q)=bit (p∧q):=by
  by_cases hp:p <;> by_cases hq:q <;> simp [hp,hq,bit,XOp.eval]
theorem bit_lt (x y:Word):XOp.ltu.eval x y=bit (x<y):=by simp only [bit,XOp.eval];split_ifs <;> rfl
theorem bit_pos (x:Word):toWord 0 < x↔x≠0:=by
  rw [BitVec.lt_def,Ne,← BitVec.toNat_inj]
  change 0 < x.toNat↔x.toNat≠0
  omega
theorem bit_eq (x y:Word):XOp.eq.eval x y=bit (x=y):=by simp only [bit,XOp.eval];split_ifs <;> rfl
def Compare:Mode→List Prim
  | .nonzero => [X.set 124 0,.op .ltu 124 124 122,.op .and 102 102 124]
  | .earlier => [X.set 124 0,.op .ltu 124 124 122,.op .ltu 125 122 123,
                 .op .and 124 124 125,.op .and 102 102 124]
  | .same => [.op .eq 124 122 123,.op .and 102 102 124]
def locate (t:Rule):List Prim :=
  [X.set 120 t.x.step,.op .mul 120 120 101,X.set 121 t.x.start,.op .add 120 121 120,
   X.set 121 t.y.step,.op .mul 121 121 101,X.set 122 t.y.start,.op .add 121 122 121]
def inspect (t:Rule):Dense.Op :=
  .block (locate t) ;; .load 122 120 ;; .load 123 121 ;; .block (Compare t.mode)
theorem compare_spec (t:Mode) {P:Prop} (h:Inv M) (he:rd M 102=bit P) :
    let N:=runPrims (Compare t) M
    Inv N∧rd N 102=bit (P∧t.holds (rd M 122) (rd M 123)) ∧
      ∀ k,(k=101∨256≤k)→ rd N k=rd M k:=by
  have hs:256≤M.size:=h.1
  cases t <;>
    refine ⟨inv_runPrims (by decide) h,?_,?_⟩
  all_goals
    try intro k hk
    simp (disch:=first | decide | ((try simp only [size_set]); omega)) only
      [Compare,Mode.holds,X.set,runPrims_cons,runPrims_nil,Prim.run,
       rd_set_ne,rd_set_self,he,bit_pos,bit_lt,bit_eq,bit_and]
end Mark
end
end ProjectedRow.Recode
end

-- ProjectedRecodeInspect.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace Mark
variable {p:Prop} {j:Stage} {i:ℕ} {M N:Mem} {s:St}
attribute [local irreducible] rd semXIR runPrims
def checks:List Rule→Dense.Op
  | [] => .block [X.set 102 1]
  | t :: ts => checks ts ;; inspect t
structure Position (M N:Mem) (i:ℕ) (p:Prop):Prop where
  inv:Inv N
  cursor:rd N 101=toWord i
  value:rd N 102=bit p
  keep : ∀ k,256≤k→ rd N k=rd M k
theorem address_read {t:Rule} (h:Inv M) (hi:rd M 101=toWord i)
    (he:rd M 102=bit p) :
    let N:=runPrims (locate t) M
    Inv N∧rd N 101=toWord i∧rd N 102=bit p ∧
    rd N 120=toWord (t.x.atPos i)∧rd N 121=toWord (t.y.atPos i) ∧
      ∀ k,256≤k→ rd N k=rd M k:=by
  have hs:256≤M.size:=h.1
  have hk (k:ℕ) (hl:k < 120∨122 < k):rd (runPrims (locate t) M) k=rd M k:=by
    apply rd_runPrims_of_not_writes
    simp [locate,X.set,Prim.dst];omega
  refine ⟨inv_runPrims (by simp +decide [locate,X.set,Prim.dst]) h,
    (hk _ (by decide)).trans hi,(hk _ (by decide)).trans he,?_,?_,fun k hl => hk k (by omega)⟩
  all_goals
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [locate,X.set,Field.atPos,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,
       rd_set_self,hi,mul_toWord,add_toWord]
theorem flag_low (j:Stage):256≤flags j:=by cases j <;> decide
theorem inspect_spec (I:Array Word) (t:Rule) (hl:Limit j t i)
    (h:Position M s.M i p) :
    Position M (semXIR I (inspect t).ir s).M i (p∧t.holds M i):=by
  let A:=runPrims (locate t) s.M
  let B:=A.setIfInBounds 122 (rd A (rd A 120).toNat)
  let C:=B.setIfInBounds 123 (rd B (rd B 121).toNat)
  obtain ⟨h₁,h₂,h₃,h₄⟩:=hl
  have h₀:=flag_low j
  obtain ⟨ha,hi,he,hu,hv,hk⟩:=address_read (t:=t) h.inv h.cursor h.value
  have hs:256≤A.size:=ha.1
  have hb:Inv B:=inv_of_frame ha (size_set ..) (fun k hk => rd_set_ne (by omega))
  have hc:Inv C:=inv_of_frame hb (size_set ..) (fun k hk => rd_set_ne (by omega))
  have kb (k:ℕ) (hx:k≠122):rd B k=rd A k:=rd_set_ne hx.symm
  have kc (k:ℕ) (hx:k≠123):rd C k=rd B k:=rd_set_ne hx.symm
  have hc1:rd C 122=rd M (t.x.atPos i):=by
    rw [kc _ (by decide)]
    unfold B
    rw [rd_set_self (by omega:122<A.size),show rd A 120=_ from hu,toNat_toWord h₂]
    exact (hk _ (by omega)).trans (h.keep _ (by omega))
  have hc2:rd C 123=rd M (t.y.atPos i):=by
    unfold C
    rw [rd_set_self (by have h':256≤B.size:=hb.1;omega:123<B.size),
      kb 121 (by decide),show rd A 121=_ from hv,toNat_toWord h₄,kb _ (by omega)]
    exact (hk _ (by omega)).trans (h.keep _ (by omega))
  have hv':rd C 102=bit p :=
    (kc _ (by decide)).trans ((kb _ (by decide)).trans he)
  obtain ⟨hd,hdv,hkd⟩:=compare_spec t.mode hc hv'
  rw [hc1,hc2] at hdv
  simp only [inspect,Dense.Op.ir,semXIR_seq,semXIR]
  refine ⟨hd,?_,hdv,?_⟩
  · exact (hkd _ (.inl rfl)).trans ((kc _ (by decide)).trans ((kb _ (by decide)).trans hi))
  intro k h'
  exact (hkd k (.inr h')).trans ((kc k (by omega)).trans ((kb k (by omega)).trans
    ((hk k h').trans (h.keep k h'))))
theorem checks_spec (I:Array Word) (h:Inv s.M) (hc:rd s.M 101=toWord i)
    (ts:List Rule) (hl : ∀ t∈ts,Limit j t i) :
    Position s.M (semXIR I (checks ts).ir s).M i (∀ t∈ts,t.holds s.M i):=by
  induction ts with
  | nil =>
    have hm:256≤s.M.size:=h.1
    simp only [checks,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,X.set,Prim.run]
    exact ⟨inv_of_frame h (size_set ..) (fun k hk => rd_set_ne (by omega)),
      (rd_set_ne (by decide:102≠101)).trans hc,
      (rd_set_self (by omega:102 < s.M.size)).trans (by simp [bit];rfl),
      fun k hk => rd_set_ne (by omega)⟩
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at hl
    rw [checks,Dense.Op.ir,semXIR_seq,List.forall_mem_cons,and_comm]
    exact inspect_spec (s:=semXIR I (checks ts).ir s) I t hl.1 (ih hl.2)
end Mark
end
end ProjectedRow.Recode
end

-- ProjectedRecodeScan.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace Mark
variable {j:Stage} {i:ℕ} {M N:Mem} {s:St}
attribute [local irreducible] rd semXIR runPrims
def destination (j:Stage):List Prim :=
  [X.set 120 (flags j),.op .add 120 120 101,.op .add 101 101 cOne]
def one (j:Stage):Dense.Op :=
  checks (rules j) ;; .block (destination j) ;; .store 120 102
def scan (j:Stage):Dense.Op :=
  .block [X.set 101 0,X.set 103 (length j)] ;; .repeatK 200 103 (length j) (one j)
def valid (j:Stage) (M:Mem) (i:ℕ):Prop := ∀ t∈rules j,t.holds M i
structure Scanned (j:Stage) (M:Mem) (i:ℕ) (s:St):Prop where
  inv:Inv s.M
  room:2^34≤s.M.size
  now:rd s.M 101=toWord i
  done : ∀ l,l < i→ rd s.M (flags j+l)=bit (valid j M l)
  keep : ∀ l,256≤l→(l < flags j∨flags j + length j≤l)→ rd s.M l=rd M l
theorem change_regs {t:St} (h:Scanned j M i s) (hw:Inv t.M)
    (hs:t.M.size=s.M.size) (hk : ∀ k,101≤k→k≠200→ rd t.M k=rd s.M k) :
    Scanned j M i t:=by
  have hl:=flag_low j
  refine ⟨hw,hs.symm ▸ h.room,(hk _ (by decide) (by decide)).trans h.now,?_,?_⟩
  · intro l hh
    exact (hk _ (by omega) (by omega)).trans (h.done l hh)
  intro l hh he
  exact (hk _ (by omega) (by omega)).trans (h.keep l hh he)
theorem mark_address {p:Prop} (h:Position M s.M i p) (j:Stage) :
    let N:=runPrims (destination j) s.M
    Inv N∧rd N 120=toWord (flags j+i)∧rd N 101=toWord (i+1)∧rd N 102=bit p ∧
      ∀ k,256≤k→ rd N k=rd M k:=by
  have hs:256≤s.M.size:=h.inv.1
  have ho:rd s.M cOne=toWord 1:=h.inv.2 _ (by decide)
  refine ⟨inv_runPrims (by simp +decide [destination,X.set,Prim.dst]) h.inv,?_,?_,?_,?_⟩
  all_goals
    try intro k hk
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [destination,runPrims_cons,runPrims_nil,X.set,Prim.run,rd_set_self,rd_set_ne,
       h.cursor,h.value,ho,add_toWord,h.keep]
theorem advance (I:Array Word) (hi:i < length j) (h:Scanned j M i s) :
    Scanned j M (i+1) (decS 200 (semXIR I (one j).ir s)):=by
  let t:=semXIR I (checks (rules j)).ir s
  let w:=semXIR I (.blk (destination j)) t
  let y:=semXIR I (.store 120 102) w
  have hl:=flag_low j
  have hu:flags j + length j≤2^32:=by cases j <;> decide
  have ht:Position s.M t.M i (valid j s.M i) :=
    checks_spec I h.inv h.now (rules j) (limit hi)
  have hm:=mark_address (s:=t) ht j
  dsimp only at hm
  rw [← show w.M=runPrims (destination j) t.M by simp only [w,semXIR]] at hm
  obtain ⟨hw,hw₁,hw₂,hw₃,hk⟩:=hm
  have hr:2^34≤w.M.size:=by simp only [w,t,size_sem];exact h.room
  have value:valid j s.M i↔valid j M i:=by
    refine forall_congr' fun r => forall_congr' fun he => ?_
    have ⟨h₁,_,h₂,_⟩:=limit hi r he
    rw [Rule.holds,h.keep _ (by omega) (.inr h₁),h.keep _ (by omega) (.inr h₂)]
    rfl
  rw [value] at hw₃
  have he (k:ℕ) (hh:k≠cTmp) :
      rd y.M k=if k=flags j+i then bit (valid j M i) else rd w.M k:=by
    have g:=rd_storeM (a:=120) (v:=102) hw hw₁ (by unfold regs;omega) (by omega) (by omega)
      (by decide) (by decide) hh
    rw [hw₃] at g
    simp only [y,semXIR]
    exact g
  have hy:Inv y.M:=inv_sem I (by simp +decide [WF]) hw
  have hy':2^34≤y.M.size:=by unfold y; rw [size_sem];exact hr
  have hprog:Scanned j M (i+1) y:=by
    refine ⟨hy,hy',?_,?_,?_⟩
    · rw [he _ (by decide),ite_eq_right (by omega)]
      exact hw₂
    · intro l hh
      rw [he _ (by unfold cTmp;omega)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hh) with hh|hh
      · rw [ite_eq_right (by omega),hk _ (by omega),h.done _ hh]
      rw [hh,ite_eq_left rfl]
    intro l hh hg
    rw [he _ (by unfold cTmp;omega),ite_eq_right (by omega),hk _ hh,h.keep _ hh hg]
  rw [one,Dense.Op.ir,semXIR_seq,Dense.Op.ir,semXIR_seq]
  exact change_regs hprog (inv_decS hy (by decide)) (size_decS ..)
    (fun k _ hn => rd_decS hn.symm _)
theorem initialized (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size) (j:Stage) :
    let t:=semXIR I (.blk [X.set 101 0,X.set 103 (length j)]) s
    Scanned j s.M 0 t∧rd t.M 103=toWord (length j):=by
  refine ⟨⟨inv_sem I (by simp +decide [WF,Prim.dst,X.set]) hi,
    by rw [size_sem];exact hr,?_,fun _ h => by omega,?_⟩,?_⟩
  all_goals
    try intro k hk _
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [X.set,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
theorem scan_spec (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    {Ω:Finset (Fin (length j))} {f g:WordArray j}
    (hp:Present j Ω s.M) (hf:Received j Ω f s.M) (hg:Produced j Ω g s.M) :
    let N:=(semXIR I (scan j).ir s).M
    Inv N∧Filter.marks (matchesAt j Ω f g) (flags j) N ∧
      ∀ k,256≤k→(k < flags j∨flags j + length j≤k)→ rd N k=rd s.M k:=by
  let t:=semXIR I (.blk [X.set 101 0,X.set 103 (length j)]) s
  let u:St:=⟨entryK 200 103 (toWord (length j)) t.M,t.o⟩
  obtain ⟨ht,he⟩:=initialized I hi hr j
  have hu:Scanned j s.M 0 u :=
    change_regs ht (inv_entryK ht.inv (by decide)) (size_entryK ..)
      fun k hl hn => entryK_frame _ hn.symm (by unfold cTmp;omega)
  have hn:length j < 2^64:=by cases j <;> decide
  have hs:Scanned j s.M (length j) (semXIR I (scan j).ir s):=by
    rw [scan,Dense.Op.ir,semXIR_seq,Dense.Op.ir,Dense.Op.ir]
    change Scanned j s.M _ (semXIR I (.loopK 200 103 (toWord (length j)) (one j).ir) t)
    rw [semXIR,Dense.entry_limit (M:=t.M) (c:=200) (n:=103) (k:=length j) ht.inv
      (by decide) (by unfold regs;decide) (by decide) (by decide) he hn hn,
      min_self,toNat_toWord hn]
    simpa only [Nat.zero_add] using (iterL_ind (m:=length j)
      (Scanned j s.M) (fun _ _ h g => advance I h g)
      (length j) 0 u (by omega) hu)
  refine ⟨hs.inv,?_,hs.keep⟩
  intro l
  rw [hs.done l l.isLt,valid,tests hp hf hg,Filter.flag,bit]
  split_ifs <;> rfl
theorem outer_fixed:Fixed (scan .first).ir 952107020 0 240 :=
  Dense.Op.valid (p:=scan .first) (by decide +kernel)
theorem middle_fixed:Fixed (scan .middle).ir 249561100 0 132 :=
  Dense.Op.valid (p:=scan .middle) (by decide +kernel)
end Mark
end
end ProjectedRow.Recode
end
