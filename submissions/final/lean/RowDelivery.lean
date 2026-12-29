import RowAddress

-- RowLoop.lean
section
namespace ProjectedRow.Collect
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6.ProjectedCode.Outer Branch Branch.Scan Tapping
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
structure Plan (j:Stage) where
  index:Fin (count j)→ℕ
  bound : ∀ i,index i < length j
  answer:Fin (count j)→Answer j
variable {j:Stage} {a b i n:ℕ} {M N:Mem} {s:St} {P:Plan j}
def Supplies (P:Plan j) (a b:ℕ) (M:Mem) :=
  ∀ i:Fin (count j),rd M (a+i.val)=toWord (P.index i) ∧
    ∀ N,rd N 143=toWord (P.index i) →
      (∀ k,2^27≤k→k < 2^32→ rd N k=rd M k) →
      (P.answer i).stored N (src j b (P.index i))
def read (j:Stage) (M:Mem) (dst l:ℕ) :=
  if small j then Dense.eval32 (Dense.lane M dst l) else Machine.scalar (rd M (dst+l))
def Correct (P:Plan j) (M:Mem) (r:Fin (count j)) :=
  ∀ l,l < 2^depth j→ read j M (dst j r.val) l =
    subtotal (Branch.Transform.weights (P.answer r).tap)
      (Branch.Transform.twiddles (P.answer r).tap) (taps j) l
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
  rw [← h _ hl]
  unfold read Dense.lane
  split
  · rw [hk _ (by omega) (by
      cases j
      · change l < 65536 at hl
        change _ < _ + 32768
        omega
      · change l < 4096 at hl
        change _ < _ + 4096
        omega)]
  · rw [hk _ (by omega) (by
      rename_i hn
      cases j
      · contradiction
      · change l < 4096 at hl
        change _ < _ + 4096
        omega)]
theorem Progress.low (h:Progress P a M i s) (hi:i≤count j) (k:ℕ)
    (hk:2^21≤k) (hl:k < 2^32):rd s.M k=rd M k:=by
  apply h.keep k hk
  intro r hr
  exact .inl (hl.trans_le (bounds (hr.trans_le hi)).1)
attribute [local irreducible] semXIR Machine.scalar rd runPrims
theorem advance (I:Array Word) (hw:Window j a b) (hg:geometryTable j M)
    (hd:Supplies P a b M) (hi:i < count j) (h:Progress P a M i s) :
    Progress P a M (i+1) (decS 200 (semXIR I (one j b).ir s)):=by
  let r:Fin (count j):=⟨i,hi⟩
  let t:=semXIR I (setup j b).ir s
  let u:=semXIR I (dispatch j).ir t
  have ha:=hw.alo
  have hb:=hw.ahi
  have hc:=hw.bhi
  have hp:Prepared s.M t.M j a b i (P.index r):=setup_spec I hw hi h.valid h.room h.now
    ((h.low hi.le _ (by omega) (by omega)).trans (hd r).1)
  have hlo (k:ℕ) (hk:2^21≤k) (hu:k < 2^32):rd t.M k=rd M k :=
    (hp.keep _ hk).trans (h.low hi.le k hk hu)
  have ht:=(hd r).2 t.M hp.index (fun k hl hhi => hlo k (by omega) hhi)
  have ht':geometryTable j t.M:=table_transfer hg (fun k hl hhi => hlo k hl (by omega))
  have htroom:2^34≤t.M.size:=by unfold t;rw [size_sem];exact h.room
  obtain ⟨hs₁,hs₂⟩:=address hw (P.bound r)
  obtain ⟨hd₁,hd₂⟩:=bounds hi
  have hf:Filled (P.answer r) t.M u.M (src j b (P.index r)) (dst j i) :=
    dispatch_spec I hp.ok htroom ht' ht hp.seed (by omega) (by omega) hp.target (by omega) hd₂
  rw [one,Dense.Op.ir,semXIR_seq]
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
      have hv:Correct P u.M r:=fun c hc => hf.value c hc u rfl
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
    (hw:Window j a b) (hg:geometryTable j s.M) (hd:Supplies P a b s.M) :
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
  change Progress P a s.M (count j) (semXIR I (.loopK 200 192 (toWord (count j)) (one j b).ir) t)
  rw [semXIR,Dense.entry_limit (M:=t.M) (c:=200) (n:=192) (k:=count j) ht.valid (by decide) (by unfold regs;decide) (by decide) (by decide) hr hn hn,
    min_self,toNat_toWord hn]
  simpa only [Nat.zero_add] using (iterL_ind (m:=count j)
    (Progress P a s.M) (fun _ _ h g => advance I hw hg hd h g) (count j) 0 u (by omega) hu)
end
end ProjectedRow.Collect
end

-- RowDelivery.lean
section
namespace ProjectedRow.Collect
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6.ProjectedCode.Outer Branch Branch.Scan Tapping
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
def init:Stage→Dense.Op | .first => firstGeometry | .middle => middleGeometry
def collect (j:Stage) (a b:ℕ):XIR :=
  .seq (init j).ir (build j a b).ir
variable {j:Stage} {a b:ℕ} {M:Mem} {s:St} {P:Plan j}
attribute [local irreducible] semXIR Machine.scalar rd runPrims
theorem initialize_table (I:Array Word) (j:Stage)
    (hi:Inv s.M) (hs:2^34≤s.M.size) :
    let t:=semXIR I (init j).ir s
    Inv t.M∧geometryTable j t.M ∧ ∀ k,2^27≤k→ rd t.M k=rd s.M k:=by
  cases j
  · obtain ⟨hv,hg,hf⟩:=outer_table I s hi (by omega)
    exact ⟨hv,outer_geo hg,hf⟩
  obtain ⟨hv,hg,hf⟩:=middle_table I s hi (by omega)
  exact ⟨hv,middle_geo hg,hf⟩
structure Done (P:Plan j) (M N:Mem):Prop where
  ok:Inv N
  rows : ∀ i:Fin (count j),Correct P N i
  keep : ∀ k,2^27≤k→separate j (count j) k→ rd N k=rd M k
theorem collect_spec (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hw:Window j a b) (hd:Supplies P a b s.M) :
    Done P s.M (semXIR I (collect j a b) s).M:=by
  let t:=semXIR I (init j).ir s
  obtain ⟨hv,hg,hk⟩:=initialize_table I j hi hs
  have ht:2^34≤t.M.size:=by unfold t;rw [size_sem];exact hs
  have hd':Supplies P a b t.M:=by
    intro i
    have ha:=hw.alo
    exact ⟨(hk _ (by omega)).trans (hd i).1,fun N h hf =>
      (hd i).2 N h (fun k hl hu => (hf k hl hu).trans (hk k hl))⟩
  have h:=build_spec (s:=t) I hv ht hw hg hd'
  rw [collect,semXIR_seq]
  exact ⟨h.valid,fun i => h.done i i.isLt,fun k hl g =>
    (h.keep k (by omega) g).trans (hk k hl)⟩
def outerPlan (ω:Raw) (P:Fin 84186 ↪ Index):Plan .first :=
  ⟨fun i => (P i).val,fun i => (P i).isLt,fun i => .large ω (P i)⟩
abbrev Mid:=Fin (2^21)
abbrev MidSetup:=Mid→Digest
def middlePlan (ω:MidSetup) (P:Fin 12096 ↪ Mid):Plan .middle :=
  ⟨fun i => (P i).val,fun i => (P i).isLt,fun i => .small (ω (P i))⟩
def outerRaw (ω:Raw) (P:Fin 84186 ↪ Index) (a b:ℕ) (M:Mem) :=
  (∀ i,rd M (a+i.val)=toWord (P i).val) ∧
   ∀ i:Fin 84186,∀ u:Fin 3,∀ l,l < 4 →
     rd M (b+(P i).val*12+(u.val*4+l))=limbAt (ω (P i,u)) l
def middleRaw (ω:MidSetup) (P:Fin 12096 ↪ Mid) (a b:ℕ) (M:Mem) :=
  (∀ i,rd M (a+i.val)=toWord (P i).val) ∧
   ∀ i:Fin 12096,∀ l,l < 4→ rd M (b+(P i).val*4+l)=limbAt (ω (P i)) l
theorem outer_supply {ω:Raw} {Q:Fin 84186 ↪ Index}
    (hw:Window .first a b) (h:outerRaw ω Q a b M):Supplies (outerPlan ω Q) a b M:=by
  intro i
  refine ⟨h.1 i,?_⟩
  intro N ht hk
  refine ⟨ht,?_⟩
  intro u l hl
  obtain ⟨hs,hu⟩:=address hw (Q i).isLt
  change 2^27≤b+(Q i).val*12 at hs
  change b+(Q i).val*12+12≤2^32 at hu
  exact (hk (b+(Q i).val*12+(u.val*4+l)) (by omega) (by omega)).trans (h.2 i u l hl)
theorem middle_supply {ω:MidSetup} {Q:Fin 12096 ↪ Mid}
    (hw:Window .middle a b) (h:middleRaw ω Q a b M):Supplies (middlePlan ω Q) a b M:=by
  intro i
  refine ⟨h.1 i,?_⟩
  intro N _ hk l hl
  obtain ⟨hs,hu⟩:=address hw (Q i).isLt
  change 2^27≤b+(Q i).val*4 at hs
  change b+(Q i).val*4+4≤2^32 at hu
  exact (hk (b+(Q i).val*4+l) (by omega) (by omega)).trans (h.2 i l hl)
theorem outer_pos (i:Fin 84186) :
    dst .first i.val=Dense.matrixBase + 32768 * Dense.atRow i:=by
  rw [Nat.mul_comm]
  rfl
theorem outer_cell_eq {ω:Raw} {Q:Fin 84186 ↪ Index} {M N:Mem}
    (h:Done (outerPlan ω Q) M N) (i:Fin 84186) (l:Fin 65536) :
    Dense.eval32 (Dense.lane N (Dense.matrixBase + 32768 * Dense.atRow i) l.val) =
      embed (rows parent.read (decode ω) (Q i) (Pi.single l 1)):=by
  have he:=h.rows i l.val l.isLt
  change read .first N (dst .first i.val) l.val =
    subtotal _ (Branch.Transform.twiddles (firstTap ω (Q i))) _ l.val at he
  rw [outer_pos,outer_factors] at he
  exact he.trans (outer_cell ω (Q i) l)
theorem middle_pos (i:Fin 12096) :
    dst .middle i.val=Accum.Control.source + i.val*4128:=by
  change Accum.Control.source + pos i.val * 4128=_
  rw [pos,ite_eq_left (by omega)]
theorem middle_cell_eq {ω:MidSetup} {Q:Fin 12096 ↪ Mid} {M N:Mem}
    (h:Done (middlePlan ω Q) M N) (i:Fin 12096) (l:Fin 4096) :
    Machine.scalar (rd N (Accum.Control.source + i.val*4128 + l.val)) =
      middleRow parameters.middle val (ω (Q i)) (Pi.single l 1):=by
  have he:=h.rows i l.val l.isLt
  change read .middle N (dst .middle i.val) l.val =
    subtotal _ (Branch.Transform.twiddles (midTap (ω (Q i)))) _ l.val at he
  rw [middle_pos,middle_factors] at he
  exact he.trans (middle_cell (ω (Q i)) l)
theorem middle_keep {i l:ℕ} (hl:l < 32) :
    separate .middle (count .middle) (Accum.Control.source + i*4128 + (4096+l)):=by
  intro r hr
  rw [middle_pos ⟨r,hr⟩]
  change _ < Accum.Control.source + r * 4128∨Accum.Control.source + r * 4128 + 4096≤_
  omega
theorem outer_keep {k:ℕ} (h:Dense.rhsBase≤k):separate .first (count .first) k:=by
  intro r hr
  right
  change r < 84186 at hr
  change 2^32 + 3*2^30≤k at h
  change 2^32 + pos r * 32768 + 32768≤k
  unfold pos; split <;> omega
end
end ProjectedRow.Collect
end
