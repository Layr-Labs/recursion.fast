import ProjectedWitnessPair
namespace Lvm6.ProjectedWorker.Pairs
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open ProjectedOuterRecovery
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def copy:Dense.Op :=
  .load 144 145 ;; .block (Lut.table combine 146 144) ;; .store 147 146
def bump:List Prim:=[.op .add 145 145 148,.op .add 147 147 cOne]
def one:Dense.Op:=copy ;; .block bump
def start (k:ℕ):List Prim :=
  [.const 145 (toWord (src k 0)),.const 147 (toWord (dst k 0)),.const 148 (toWord 48),.const 149 (toWord 65536)]
def column (k:ℕ):Dense.Op :=
  .block (start k) ;; .repeatK 200 149 65536 one
def convert:XIR := .seq (column 30).ir (column 31).ir
private theorem fixed_cost {p:Dense.Op} {f b:ℕ} (hp:p.check 200)
    (hf:p.fuel=f) (hb:p.size=b) : Fixed p.ir f 0 b := by
  rw [←hf,←hb]
  exact Dense.Op.valid hp
private theorem column_shape (k:ℕ) (w:List Prim) (hs:w.length=385)
    (hc:w.all (fun u => Dense.Op.available u.dst)) :
    let p:Dense.Op:= .block (start k) ;; .repeatK 200 149 65536
      ((.load 144 145 ;; .block w ;; .store 147 146) ;; .block bump)
    p.check 200=true ∧ p.fuel=51314704 ∧ p.size=800 := by
  dsimp only
  simp only [Dense.Op.check,Dense.Op.fuel,Dense.Op.size,hs,hc,start,bump,List.length_cons,List.length_nil]
  exact ⟨rfl,by decide,by decide⟩
theorem column_fixed (k:ℕ):Fixed (column k).ir 51314704 0 800:=by
  have hw:(Lut.table combine 146 144).all (fun u => Dense.Op.available u.dst) = true := by
    rw [List.all_eq_true]
    intro p hp
    rcases Lut.written combine 146 144 64 p hp with h|h|h <;> rw [h] <;> decide
  have h:=column_shape k _ (Lut.table_length combine 146 144) hw
  exact fixed_cost (p:=column k) h.1 h.2.1 h.2.2
theorem fixed:Fixed convert 102629409 0 1601 :=
  (column_fixed 30).seq (column_fixed 31)
variable {k i:ℕ} {M:Mem} {s:St}
structure Cursor (k i:ℕ) (M:Mem):Prop where
  source:rd M 145=toWord (src k i)
  target:rd M 147=toWord (dst k i)
  stride:rd M 148=toWord 48
structure Current (M:Mem) (k i:ℕ) (s:St):Prop where
  valid:Inv s.M
  room:2^34≤s.M.size
  cursor:Cursor k i s.M
  done : ∀ r,r < i→ rd s.M (dst k r)=combine (rd M (src k r))
  keep : ∀ r,256≤r→(r < dst k 0∨dst k i≤r)→ rd s.M r=rd M r
structure Stored (M:Mem) (k i:ℕ) (N:Mem):Prop where
  valid:Inv N
  cursor:Cursor k i N
  value:rd N (dst k i)=combine (rd M (src k i))
  keep : ∀ r,256≤r→ r≠dst k i→ rd N r=rd M r
attribute [local irreducible] semXIR rd runPrims
theorem store (I:Array Word) (hi:i < 65536) (hk:k≤31)
    (h:Current M k i s):Stored s.M k i (semXIR I copy.ir s).M:=by
  let t:=semXIR I (.load 144 145) s
  let u:=semXIR I (.blk (Lut.table combine 146 144)) t
  have hx:src k i < 2^64:=by unfold src Dense.solutionBase; omega
  have hdst:256≤dst k i∧dst k i < 2^34:=by unfold dst colB6; omega
  obtain ⟨h₀,htf,ht⟩:=load_sem I s h.valid (d:=144) (by decide) (by decide) h.cursor.source hx
  change rd t.M 144=_ at h₀
  change Inv t.M at ht
  have htu:256≤t.M.size:=ht.1
  have hu:Inv u.M:=inv_sem I (Lut.table_wf (a:=144) combine (by decide:7≤146)) ht
  have hum:u.M=runPrims (Lut.table combine 146 144) t.M:=by unfold u;rw [semXIR]
  have hf (r:ℕ) (hr:144 < r) (hne:146≠r):rd u.M r=rd s.M r:=by
    rw [hum,Lut.table_keep combine (.inr (by omega)) hne]
    exact htf r (by omega)
  have hi':dst k i < u.M.size:=by
    unfold u t; rw [size_sem,size_sem]; exact hdst.2.trans_le h.room
  obtain ⟨h₁,h₂,h₃⟩:=store_sem I u hu (p:=147) (v:=146) (by decide) (by decide)
    ((hf _ (by decide) (by decide)).trans h.cursor.target) hdst.1 (by omega) hi'
  rw [copy,Dense.Op.ir,Dense.Op.ir,Dense.Op.ir,Dense.Op.ir,Dense.Op.ir,semXIR_seq,semXIR_seq]
  refine ⟨h₃,⟨?_,?_,?_⟩,?_,?_⟩
  · exact (h₂ _ (by omega) (by decide)).trans ((hf _ (by decide) (by decide)).trans h.cursor.source)
  · exact (h₂ _ (by omega) (by decide)).trans ((hf _ (by decide) (by decide)).trans h.cursor.target)
  · exact (h₂ _ (by omega) (by decide)).trans ((hf _ (by decide) (by decide)).trans h.cursor.stride)
  · rw [h₁,hum,Lut.table_spec combine xor ht (by decide) (by omega) (by decide) (by decide),h₀]
  · intro r hr hn
    exact (h₂ _ hn (by unfold cTmp;omega)).trans (hf _ (by omega) (by omega))
private theorem source_step (a k i:ℕ) :
    a + 48 * i + (k-9) + 48 = a + 48 * (i+1) + (k-9):=by omega
private theorem dest_step (a k i:ℕ) :
    a + (k*65536+i) + 1 = a + (k*65536+(i+1)):=by omega
private theorem after_store (I:Array Word) (t:St) (hi:i < 65536) (hk:k≤31) (h:Current M k i s)
    (ht:Stored s.M k i t.M) (hts:t.M.size=s.M.size) :
    Current M k (i+1) (decS 200 (semXIR I (.blk bump) t)):=by
  let u:=semXIR I (.blk bump) t
  have htroom:256≤t.M.size:=ht.valid.1
  have hu:Inv u.M:=inv_sem I (by simp +decide [WF]) ht.valid
  have ho:rd t.M cOne=toWord 1:=ht.valid.2 _ (by decide)
  have hn:Cursor k (i+1) u.M:=by
    refine ⟨?_,?_,?_⟩
    all_goals
      simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [u,semXIR,bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,
         ht.cursor.source,ht.cursor.target,ht.cursor.stride,ho,add_toWord]
    · exact congrArg toWord (source_step Dense.solutionBase k i)
    · exact congrArg toWord (dest_step colB6 k i)
  have hf (r:ℕ) (hr:256≤r):rd (decS 200 u).M r=rd t.M r:=by
    rw [rd_decS (by omega:200≠r)]
    simp (disch:=omega) only [u,semXIR,bump,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  refine ⟨inv_decS hu (by decide),?_,⟨?_,?_,?_⟩,?_,?_⟩
  · rw [size_decS,size_sem,hts];exact h.room
  · exact (rd_decS (by decide:200≠145) u).trans hn.source
  · exact (rd_decS (by decide:200≠147) u).trans hn.target
  · exact (rd_decS (by decide:200≠148) u).trans hn.stride
  · intro r hr
    have hr':256≤dst k r:=by unfold dst colB6;omega
    rw [hf _ hr']
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with he|he
    · subst r
      rw [ht.value,h.keep _ (by unfold src Dense.solutionBase;omega)
        (.inr (by unfold src dst Dense.solutionBase colB6;omega))]
    exact (ht.keep _ hr' (by unfold dst;omega)).trans (h.done r he)
  intro r hr hs
  exact (hf r hr).trans ((ht.keep _ hr (by unfold dst at *;omega)).trans
    (h.keep _ hr (by unfold dst at *;omega)))
theorem advance (I:Array Word) (hi:i < 65536) (hk:k≤31) (h:Current M k i s) :
    Current M k (i+1) (decS 200 (semXIR I one.ir s)):=by
  rw [one,Dense.Op.ir,semXIR_seq]
  exact after_store I _ hi hk h (store I hi hk h) (size_sem ..)
theorem initial (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size) (k:ℕ) :
    let t:=semXIR I (.blk (start k)) s
    Current s.M k 0 t∧rd t.M 149=toWord 65536:=by
  refine ⟨⟨inv_sem I (by simp +decide [start,WF,Prim.dst]) hv,
    by rw [size_sem];exact hs,⟨?_,?_,?_⟩,fun _ hh => by omega,?_⟩,?_⟩
  all_goals
    try intro r hr _
    simp (disch:=first | decide | omega | ((try simp only [size_set]);omega)) only
      [start,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self]
theorem run (I:Array Word) (hv:Inv s.M) (hs:2^34≤s.M.size) (hk:k≤31) :
    Current s.M k 65536 (semXIR I (column k).ir s):=by
  let t:=semXIR I (.blk (start k)) s
  let u:St:=⟨entryK 200 149 (toWord 65536) t.M,t.o⟩
  obtain ⟨ht,hr⟩:=initial I hv hs k
  have hu:Current s.M k 0 u:=by
    refine ⟨inv_entryK ht.valid (by decide),?_,⟨?_,?_,?_⟩,fun _ hh => by omega,?_⟩
    · unfold u; rw [size_entryK];exact ht.room
    · exact (entryK_frame _ (by decide) (by decide)).trans ht.cursor.source
    · exact (entryK_frame _ (by decide) (by decide)).trans ht.cursor.target
    · exact (entryK_frame _ (by decide) (by decide)).trans ht.cursor.stride
    intro r h sep
    exact (entryK_frame _ (by omega) (by unfold cTmp;omega)).trans (ht.keep _ h sep)
  rw [column,Dense.Op.ir,semXIR_seq,Dense.Op.ir,Dense.Op.ir]
  change Current s.M k 65536 (semXIR I (.loopK 200 149 (toWord 65536) one.ir) t)
  have hn:65536 < 2^64:=by decide
  rw [semXIR,Dense.entry_limit (M:=t.M) (c:=200) (n:=149) (k:=65536) ht.valid
    (by decide) (by unfold regs;decide) (by decide) (by decide) hr hn hn,
    min_self,toNat_toWord hn]
  simpa only [Nat.zero_add] using (iterL_ind (m:=65536)
    (Current s.M k) (fun _ _ h g => advance I h hk g) 65536 0 u (by omega) hu)
theorem convert_sem (I:Array Word) {m:ProjectedPack.Message} (hv:Inv s.M)
    (hs:2^34≤s.M.size) (h:Dense.Result s.M (pad (Lanes.message m))) :
    ∀ k:ℕ,k=30∨k=31 → ∀ i < 65536,
      rd (semXIR I convert s).M (colB6 + (k*65536+i)) =
        stW (ProjectedFront.stackOf m) (k*65536+i):=by
  intro k hk i hi
  let t:=semXIR I (column 30).ir s
  have h₀:Current s.M 30 65536 t:=run I hv hs (by decide)
  have h₁:=run I h₀.valid h₀.room (by decide:31≤31)
  rw [convert,semXIR_seq,← result h k hk i hi]
  change rd (semXIR I (column 31).ir t).M (dst k i)=_
  rcases hk with rfl|rfl
  · exact (h₁.keep _ (by unfold dst colB6;omega) (.inl (by unfold dst;omega))).trans (h₀.done i hi)
  rw [h₁.done i hi,h₀.keep _ (by unfold src Dense.solutionBase;omega)
    (.inr (by unfold dst colB6 src Dense.solutionBase;omega))]
end Lvm6.ProjectedWorker.Pairs
