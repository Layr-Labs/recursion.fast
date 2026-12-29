import RowDelivery
namespace ProjectedRow.Filter
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
variable {n:Nat} (S:Finset (Fin n))
def prior (t:Nat):=(S.filter fun i => i.val < t).card
theorem start:prior S 0=0:=by simp [prior]
theorem stop:prior S n=S.card:=by
  unfold prior
  rw [filter_true_of_mem (fun i _ => i.isLt)]
theorem step (i:Fin n) :
    prior S (i.val+1)=prior S i.val + if i∈S then 1 else 0:=by
  by_cases h:i∈S
  · have he:S.filter (fun x => x.val < i.val+1) =
        insert i (S.filter fun x => x.val < i.val):=by
      ext x
      simp only [mem_insert,mem_filter]
      rcases eq_or_ne x i with rfl|hne
      · simp [h]
      · have:=Fin.val_ne_of_ne hne
        rw [or_iff_right hne];exact and_congr_right (fun _ => by omega)
    unfold prior
    rw [he,card_insert_of_notMem (by simp),ite_eq_left h]
  · have he:S.filter (fun x => x.val < i.val+1) =
        S.filter (fun x => x.val < i.val):=by
      ext x
      simp only [mem_filter]
      rcases eq_or_ne x i with rfl|hne
      · simp [h]
      · have:=Fin.val_ne_of_ne hne;exact and_congr_right (fun _ => by omega)
    unfold prior
    rw [he,ite_eq_right h,add_zero]
theorem index (i:Fin S.card):prior S (S.orderEmbOfFin rfl i).val=i.val:=by
  let e:=S.orderEmbOfFin rfl
  have he:S.filter (fun x => x.val < (e i).val)=(Iio i).map e.toEmbedding:=by
    ext x
    rw [mem_filter,mem_map]
    constructor
    · rintro ⟨hx,hl⟩
      obtain ⟨a,rfl⟩:=(S.range_orderEmbOfFin rfl ▸ (show x∈(↑S:Set (Fin n)) from hx) :
        x∈Set.range e)
      exact ⟨a,mem_Iio.mpr (e.lt_iff_lt.mp hl),rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨S.orderEmbOfFin_mem rfl a,e.strictMono (mem_Iio.mp ha)⟩
  unfold prior
  rw [he,card_map,Fin.card_Iio]
theorem before {x:Fin n} (h:x∈S) {i:ℕ} (hi:x.val < i) :
    prior S x.val < prior S i:=by
  have he:prior S (x.val+1)≤prior S i:=by
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,((mem_filter.mp ha).2).trans_le hi⟩
  rwa [step,ite_eq_left h] at he
theorem bound (i:ℕ):prior S i≤ i:=by
  have h:prior S i≤(range i).card :=
    card_le_card_of_injOn (s:=S.filter (fun x:Fin n => x.val < i)) (t:=range i) (@Fin.val n)
      (fun _ hx => mem_range.mpr (mem_filter.mp hx).2) Fin.val_injective.injOn
  simpa only [card_range] using h
def flag (i:Fin n):=if i∈S then 1 else 0
def marks (b:ℕ) (M:Mem) := ∀ i:Fin n,rd M (b+i.val)=toWord (flag S i)
def packed (a:ℕ) (M:Mem) := ∀ i:Fin S.card,
    rd M (a+i.val)=toWord (S.orderEmbOfFin rfl i).val
structure Layout (n a b:ℕ):Prop where
  lo:2^27≤b
  gap:b+n≤a
  hi:a+n≤2^32
def update:List Prim:=[.op .add 190 190 cOne,.op .add 191 191 194,.op .add 192 192 cOne]
def iterate:Dense.Op := .load 194 190 ;; .store 191 192 ;; .block update
def initial (n a b:ℕ) :=
  [X.set 190 b,X.set 191 a,X.set 192 0,X.set 193 n]
def scan (n a b:ℕ):Dense.Op :=
  .block (initial n a b) ;; .repeatK 200 193 n iterate
structure Progress (a b:ℕ) (M:Mem) (i:ℕ) (s:St):Prop where
  inv:Inv s.M
  room:2^34≤s.M.size
  src:rd s.M 190=toWord (b+i)
  dst:rd s.M 191=toWord (a+prior S i)
  tag:rd s.M 192=toWord i
  done : ∀ x∈S,x.val < i→ rd s.M (a+prior S x.val)=toWord x.val
  keep : ∀ k,2^21≤k→(k < a∨a+n≤k)→ rd s.M k=rd M k
variable {a b i:ℕ} {M:Mem} {s:St}
theorem advance (I:Array Word) (hw:Layout n a b)
    (hm:marks S b M) (hi:i < n) (h:Progress S a b M i s) :
    Progress S a b M (i+1) (decS 200 (semXIR I iterate.ir s)):=by
  let p:Fin n:=⟨i,hi⟩
  let t:=semXIR I (.load 194 190) s
  let u:=semXIR I (.store 191 192) t
  let v:=semXIR I (.blk update) u
  obtain ⟨hl,hg,hb⟩:=hw
  have hb':=bound S i
  have hc:=h.room
  have ht:Inv t.M:=inv_sem _ (by change 4≤194; decide) h.inv
  have ht':2^34≤t.M.size:=by unfold t;rw [size_sem];exact hc
  have hu:Inv u.M:=inv_sem _ (by simp only [WF,cTmp];omega) ht
  have hu':2^34≤u.M.size:=by unfold u;rw [size_sem];exact ht'
  have hv:Inv v.M:=inv_sem _ (by simp +decide [WF]) hu
  have seed:rd t.M 194=toWord (flag S p):=by
    simp only [t,semXIR,h.src,toNat_toWord (by omega:b+i < 2^64),
      rd_set_self (by omega:194 < s.M.size)]
    exact (h.keep _ (by omega) (.inl (by omega))).trans (hm p)
  have hf (k:ℕ) (hk:k≠194):rd t.M k=rd s.M k:=rd_set_ne hk.symm
  have he (k:ℕ) (hk:k≠cTmp) :
      rd u.M k=if k=a+prior S i then toWord i else rd t.M k:=by
    have g:=rd_storeM (a:=191) (v:=192) ht ((hf _ (by decide)).trans h.dst)
      (by unfold regs;omega) (by omega) (by omega)
      (by unfold cTmp;omega) (by unfold cTmp;omega) hk
    rw [hf 192 (by decide),h.tag] at g
    exact g
  have hs (k:ℕ) (hk:190≤k) (hk':k < 194):rd u.M k=rd s.M k :=
    (he k (by unfold cTmp;omega)).trans ((ite_eq_right (by omega)).trans (hf _ (by omega)))
  have hz:rd u.M 194=toWord (flag S p) :=
    (he _ (by decide)).trans ((ite_eq_right (by omega)).trans seed)
  have ho:rd u.M cOne=toWord 1:=hu.2 _ (by decide)
  have hvs:=(hs _ (by decide) (by decide)).trans h.src
  have hvd:=(hs _ (by decide) (by decide)).trans h.dst
  have hvt:=(hs _ (by decide) (by decide)).trans h.tag
  have hk (k:ℕ) (hk:2^21≤k):rd (decS 200 v).M k=rd u.M k:=by
    simp (disch:=omega) only [rd_decS,v,semXIR,update,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have heq:prior S (i+1)=prior S i + flag S p:=step S p
  change Progress S a b M (i+1) (decS 200 v)
  refine ⟨inv_decS hv (by decide),?_,?_,?_,?_,?_,?_⟩
  · unfold v; rw [size_decS,size_sem]; exact hu'
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [rd_decS,v,semXIR,update,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
       hvs,ho,add_toWord,Nat.add_assoc]
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [rd_decS,v,semXIR,update,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
       hvd,hz,add_toWord,Nat.add_assoc,heq]
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [rd_decS,v,semXIR,update,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
       hvt,ho,add_toWord]
  · intro x hx hxi
    rw [hk _ (by omega),he _ (by unfold cTmp;omega)]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxi) with hxi|hxi
    · rw [hxi,ite_eq_left rfl]
    have hh:=before S hx hxi
    rw [ite_eq_right (by omega),hf _ (by omega)]
    exact h.done x hx hxi
  intro k hi' hh
  rw [hk k hi',he _ (by unfold cTmp;omega),ite_eq_right (by omega),hf _ (by omega)]
  exact h.keep k hi' hh
theorem begin_spec (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size) (a b:ℕ) :
    let t:=semXIR I (.blk (initial n a b)) s
    Progress S a b s.M 0 t∧rd t.M 193=toWord n:=by
  refine ⟨⟨inv_sem _ (by simp +decide [initial,X.set,WF,Prim.dst]) hi,
    by rw [size_sem];exact hs,?_,?_,?_,fun _ _ hh => by omega,?_⟩,?_⟩
  all_goals
    try intro k hk _
    simp (disch:=first | decide | omega | ((try simp only [size_set]);omega)) only
      [initial,semXIR,X.set,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,Nat.add_zero,start]
attribute [local irreducible] semXIR rd runPrims
theorem scan_spec (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hw:Layout n a b) (hm:marks S b s.M) :
    let N:=(semXIR I (scan n a b).ir s).M
    Inv N∧packed S a N ∧ ∀ k,2^21≤k→(k < a∨a+n≤k)→ rd N k=rd s.M k:=by
  let t:=semXIR I (.blk (initial n a b)) s
  let u:St:=⟨entryK 200 193 (toWord n) t.M,t.o⟩
  obtain ⟨ht,hr⟩:=begin_spec S (s:=s) I hi hs a b
  have hu:Progress S a b s.M 0 u:=by
    refine ⟨inv_entryK ht.inv (by decide),?_,?_,?_,?_,fun _ _ hh => by omega,?_⟩
    · unfold u; rw [size_entryK];exact ht.room
    · exact (entryK_frame _ (by decide) (by decide)).trans ht.src
    · exact (entryK_frame _ (by decide) (by decide)).trans ht.dst
    · exact (entryK_frame _ (by decide) (by decide)).trans ht.tag
    intro k hk sep
    exact (entryK_frame _ (by omega) (by unfold cTmp;omega)).trans (ht.keep _ hk sep)
  have hn:n < 2^64:=by have:=hw.hi; omega
  have hf:Progress S a b s.M n (semXIR I (scan n a b).ir s):=by
    rw [scan,Dense.Op.ir,semXIR_seq,Dense.Op.ir,Dense.Op.ir]
    change Progress S a b s.M n (semXIR I (.loopK 200 193 (toWord n) iterate.ir) t)
    rw [semXIR,Dense.entry_limit (M:=t.M) (c:=200) (n:=193) (k:=n) ht.inv
      (by decide) (by unfold regs;decide) (by decide) (by decide) hr hn hn,
      min_self,toNat_toWord hn]
    simpa only [Nat.zero_add] using (iterL_ind (m:=n)
      (Progress S a b s.M) (fun _ _ h g => advance S I hw hm h g) n 0 u (by omega) hu)
  refine ⟨hf.inv,?_,hf.keep⟩
  intro i
  have he:=hf.done _ (S.orderEmbOfFin_mem rfl i) (S.orderEmbOfFin rfl i).isLt
  rw [index] at he
  exact he
theorem scan_fixed {n:ℕ} (a b:ℕ) (h:n < 2^64) :
    Fixed (scan n a b).ir (16+n*15) 0 32:=by
  have he:(scan n a b).check 200:=by
    simp +decide [scan,initial,iterate,update,X.set,Dense.Op.check,Dense.Op.available,Prim.dst]
    exact h
  have hf:(scan n a b).fuel=16+n*15:=by
    change 7 + (8+n*15) + 1=16+n*15
    omega
  rw [← hf]
  exact Dense.Op.valid he
end
end ProjectedRow.Filter
