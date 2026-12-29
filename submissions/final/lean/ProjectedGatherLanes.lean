import ProjectedRecodeFlags
import RowDispatch

-- ProjectedTap.lean
section
namespace ProjectedRow.Recode.Gather
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open Branch.Scan
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400
attribute [local irreducible] semXIR rd runPrims Machine.scalar
variable {j:Stage} {R:TapRow j} {v:Input j} {s:St} {M N:Mem}
def term (R:TapRow j) (v:Input j) (l:Fin (lanes j)) (i:Fin (taps j)) :=
  R.wt i * atSite j (v l) (R.index i)
def sum (R:TapRow j) (v:Input j) (l:Fin (lanes j)) (n:ℕ) :=
  ∑ i∈Finset.range n,if h:i < taps j then term R v l ⟨i,h⟩ else 0
theorem sum_step (l:Fin (lanes j)) (i:Fin (taps j)) :
    sum R v l (i.val+1)=sum R v l i.val + term R v l i:=by
  rw [sum,Finset.sum_range_succ,dite_eq_left i.isLt]
  rfl
theorem sum_all (l:Fin (lanes j)) :
    sum R v l (taps j) = ∑ i:Fin (taps j),term R v l i:=by
  rw [sum,← Fin.sum_univ_eq_sum_range (fun i => if h:i < taps j then term R v l ⟨i,h⟩ else 0)]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt
theorem tr_hi (l:Fin (lanes j)) (h:ℕ) (hh:h < 2^bits j) :
    trans j≤transAt j l.val h∧transAt j l.val h < 2^34:=by
  have:=l.isLt
  cases j <;> norm_num [transAt,trans,flags,length,lanes,X.bits] at * <;> omega
theorem tr_lo (j:Stage):2^27≤trans j:=by cases j <;> decide
theorem loaded_transfer (h:Loaded R M)
    (he : ∀ k,350≤k→k < 450→ rd N k=rd M k):Loaded R N:=by
  have hn:taps j≤25:=by cases j <;> decide
  constructor
  · intro i
    rw [he _ (by omega) (by omega),h.idx]
  · intro i
    rw [he _ (by omega) (by omega),h.wt]
  intro i
  rw [he _ (by omega) (by omega)]
  exact h.fit i
theorem fft_transfer (h:Transformed j v M)
    (he : ∀ k,trans j≤k→k < 2^34→ rd N k=rd M k):Transformed j v N:=by
  intro l i
  obtain ⟨ha,hb⟩:=tr_hi l i.val i.isLt
  exact (h l i).move (he _ ha hb)
def tap (j:Stage) (i:ℕ):Dense.Op :=
  .block [.op .add 72 71 (400+i)] ;;
  .load 72 72 ;;
  .block (times (small j) 73 (350+i) 72) ;;
  .block [.op .xor 70 70 73]
structure Current (R:TapRow j) (v:Input j) (l:Fin (lanes j)) (n:ℕ) (M:Mem):Prop where
  good:Geo.Good M
  loaded:Loaded R M
  table:Transformed j v M
  addr:rd M 71=toWord (trans j + l.val*2^bits j)
  acc:Geo.Cell (small j) M 70 (sum R v l n)
variable {l:Fin (lanes j)}
theorem tap_spec (I:Array Word) (i:Fin (taps j)) (h:Current R v l i.val s.M) :
    let N:=(semXIR I (tap j i.val).ir s).M
    Current R v l (i.val+1) N ∧ ∀ k,80≤k→ rd N k=rd s.M k:=by
  let a:=transAt j l.val (R.index i)
  let T:=s.M.setIfInBounds 72 (rd s.M 71 + rd s.M (400+i.val))
  have gt:Geo.Good T:=Geo.const_good h.good (by decide) _
  have ha:rd T 72=toWord a:=by
    rw [show T=_ from rfl,rd_set_self (by have:=h.good.room;omega:72 < s.M.size),
      h.addr,h.loaded.idx,toWord_add]
    rfl
  have tv:Geo.Cell (small j) T a (atSite j (v l) (R.index i)) :=
    (h.table l ⟨R.index i,R.bound i⟩).stay
      (by have:=(tr_hi l _ (R.bound i)).1; have:=tr_lo j; change a≠72; omega)
  have hb:a < 2^64:=((tr_hi l _ (R.bound i)).2.trans (by decide))
  let U:=T.setIfInBounds 72 (rd T (rd T 72).toNat)
  have hu:Geo.Good U∧Geo.Cell (small j) U 72 (atSite j (v l) (R.index i)) ∧
      ∀ k,k≠72→ rd U k=rd T k:=Geo.load gt (by decide) (by decide) ha hb tv
  let V:=runPrims (times (small j) 73 (350+i.val) 72) U
  have gv:Geo.Good V:=Geo.times_good hu.1 (by decide)
  have wt:Geo.Cell (small j) s.M (350+i.val) (R.wt i):=⟨h.loaded.fit i,h.loaded.wt i⟩
  have wu:Geo.Cell (small j) U (350+i.val) (R.wt i):=by
    apply wt.move
    rw [hu.2.2 _ (by omega)]
    exact rd_set_ne (by omega)
  have mul:Geo.Cell (small j) V 73 (term R v l i) :=
    wu.mul hu.2.1 hu.1 (by decide) (by decide) (by omega) (by decide)
  have keep (k) (hk:k=70∨k=71∨80≤k):rd V k=rd s.M k:=by
    unfold V
    rw [Geo.times_keep (by omega) (by omega) (by omega),hu.2.2 _ (by omega)]
    exact rd_set_ne (by omega)
  let W:=V.setIfInBounds 70 (rd V 70 ^^^ rd V 73)
  have frame (k) (hk:k=71∨80≤k):rd W k=rd s.M k :=
    (rd_set_ne (by omega)).trans (keep k (by omega))
  have eq:(semXIR I (tap j i.val).ir s).M=W:=by
    simp only [tap,Dense.Op.ir,semXIR_seq,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval]
    rfl
  rw [eq]
  refine ⟨⟨Geo.const_good gv (by decide) _,loaded_transfer h.loaded (fun k hk _ => frame k (by omega)),
    fft_transfer h.table (fun k hk _ => frame k (by have:=tr_lo j;omega)),
    (frame _ (.inl rfl)).trans h.addr,?_⟩,fun k hk => frame k (.inr hk)⟩
  rw [sum_step]
  exact (h.acc.move (keep _ (.inl rfl))).xor mul gv (by decide)
end
end ProjectedRow.Recode.Gather
end

-- ProjectedGather.lean
section
namespace ProjectedRow.Recode.Gather
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open Branch.Scan
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400
attribute [local irreducible] semXIR rd runPrims Machine.scalar
variable {j:Stage} {R:TapRow j} {v:Input j} {s:St} {M N:Mem}
variable {l:Fin (lanes j)} {p:Fin (length j)}
theorem place (j:Stage) (l:Fin (lanes j)) (p:Fin (length j)) :
    2^27≤encodedAt j l.val p.val∧encodedAt j l.val p.val < trans j∧trans j < 2^34:=by
  have:=l.isLt
  have:=p.isLt
  cases j <;> norm_num [encodedAt,encoded,trans,flags,length,lanes] at * <;> omega
def beginLane (j:Stage) (l:ℕ):Dense.Op :=
  .block [set 70 0,set 71 (trans j + l*2^bits j),
    set 80 (encoded j + l*length j),.op .add 80 80 143]
def oneLane (j:Stage) (l:ℕ):Dense.Op :=
  beginLane j l ;; each (tap j) (taps j) ;; .store 80 70
theorem begin_spec (I:Array Word) (l:Fin (lanes j))
    (hg:Geo.Good s.M) (hr:Loaded R s.M) (hx:Transformed j v s.M)
    (hp:rd s.M 143=toWord p.val) :
    let M:=(semXIR I (beginLane j l.val).ir s).M
    Current R v l 0 M∧rd M 80=toWord (encodedAt j l.val p.val) ∧
      ∀ k,81≤k→ rd M k=rd s.M k:=by
  intro M
  have hc:=hg.room
  have frame (k:ℕ) (hk:k < 70∨81≤k):rd M k=rd s.M k:=by
    simp (disch:=omega) only [M,beginLane,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,X.set,rd_set_ne]
  have hm:Geo.Good M:=by
    apply hg.move _ (size_sem ..) (fun k hk hl => frame k (by omega))
    apply inv_sem _ _ hg.inv
    simp +decide [beginLane,Dense.Op.ir,WF,Prim.dst,X.set]
  have hf (k) (hk:81≤k):=frame k (Or.inr hk)
  refine ⟨⟨hm,loaded_transfer hr (fun k hk _ => hf k (by omega)),
    fft_transfer hx (fun k hk _ => hf k (by have:=tr_lo j;omega)),?_,?_⟩,?_,hf⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [M,beginLane,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,X.set,rd_set_ne,rd_set_self]
  · have h0:rd M 70=0:=by
      simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [M,beginLane,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,X.set,rd_set_ne,rd_set_self]
      rfl
    unfold Geo.Cell
    rw [h0,sum,Finset.range_zero,Finset.sum_empty]
    refine ⟨fun _ => by decide,?_⟩
    cases j
    · exact Dense.eval32_zero
    exact Machine.scalar_zero
  simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
    [M,beginLane,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,X.set,rd_set_ne,rd_set_self,
      XOp.eval,hp,toWord_add]
  rfl
theorem taps_spec (I:Array Word) (hh:Current R v l 0 s.M) (n:ℕ) (hn:n≤taps j) :
    let N:=(semXIR I (each (tap j) n).ir s).M
    Current R v l n N ∧ ∀ k,80≤k→ rd N k=rd s.M k:=by
  induction n with
  | zero =>
    simp only [each,Dense.Op.ir,semXIR,runPrims_nil]
    exact ⟨hh,fun _ _ => trivial⟩
  | succ i ih =>
    obtain ⟨g,he⟩:=ih (by omega)
    obtain ⟨h,f⟩:=tap_spec I ⟨i,hn⟩ g
    rw [each,Dense.Op.ir,semXIR_seq]
    exact ⟨h,fun k hk => (f k hk).trans (he k hk)⟩
def value (R:TapRow j) (v:Input j) (l:Fin (lanes j)) :=
  ∑ i:Fin (taps j),term R v l i
theorem store_spec (I:Array Word) (h:Current R v l (taps j) s.M)
    (hg:2^34≤s.M.size) (ha:rd s.M 80=toWord (encodedAt j l.val p.val)) :
    let M:=(semXIR I (.store 80 70) s).M
    Geo.Good M∧Geo.Cell (small j) M (encodedAt j l.val p.val) (value R v l) ∧
      ∀ k,81≤k→k≠encodedAt j l.val p.val→ rd M k=rd s.M k:=by
  obtain ⟨lo,hi,hu⟩:=place j l p
  let M:=storeM s.M 80 70
  have e (k) (hk:12≤k):rd M k =
      if k=encodedAt j l.val p.val then rd s.M 70 else rd s.M k :=
    rd_storeM h.good.inv ha (by unfold regs;omega) (by omega) (by omega)
      (by decide) (by decide) (by unfold cTmp;omega)
  have g:Geo.Good M :=
    h.good.move (by simpa only [semXIR] using
      (inv_sem I (P:=.store 80 70) (by simp +decide [WF]) h.good.inv)) (size_storeM ..)
      (fun k hk hl => (e k hk).trans (ite_eq_right (by omega)))
  have hz:=h.acc
  rw [sum_all] at hz
  rw [semXIR]
  exact ⟨g,hz.move ((e _ (by omega)).trans (ite_eq_left rfl)),
    fun k hk hne => (e k (by omega)).trans (ite_eq_right hne)⟩
theorem one_spec (I:Array Word) (l:Fin (lanes j)) (hm:2^34≤s.M.size)
    (hg:Geo.Good s.M) (hr:Loaded R s.M) (hx:Transformed j v s.M)
    (hp:rd s.M 143=toWord p.val) :
    let M:=(semXIR I (oneLane j l.val).ir s).M
    Geo.Good M∧Geo.Cell (small j) M (encodedAt j l.val p.val) (value R v l) ∧
      ∀ k,81≤k→k≠encodedAt j l.val p.val→ rd M k=rd s.M k:=by
  obtain ⟨g,ha,hf⟩:=begin_spec I l hg hr hx hp
  obtain ⟨h,he⟩:=taps_spec I g (taps j) le_rfl
  obtain ⟨hs,hv,hw⟩:=store_spec I h (by rw [size_sem,size_sem]; exact hm)
    ((he _ le_rfl).trans ha)
  rw [oneLane,Dense.Op.ir,semXIR_seq,Dense.Op.ir,semXIR_seq]
  exact ⟨hs,hv,fun k hk hne => (hw k hk hne).trans ((he k (by omega)).trans (hf k hk))⟩
end
end ProjectedRow.Recode.Gather
end

-- ProjectedTapData.lean
section
namespace ProjectedRow.Recode.Gather
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open Branch.Scan
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400
attribute [local irreducible] semXIR rd runPrims Machine.scalar
variable {j:Stage} {R:TapRow j} {v:Input j} {s:St} {M N:Mem}
open Tapping
def number (x:ℕ→Word) :=
  (x 0).toNat + 2^64*((x 1).toNat + 2^64*((x 2).toNat + 2^64*(x 3).toNat))
def digest (x:ℕ→Word):Digest :=
  Vector.ofFn fun i => (number x / 256^i.val).toUInt8
theorem digit (x:ℕ→Word) (i:ℕ) (h:i < 4):limbAt (digest x) i=x i:=by
  apply BitVec.eq_of_toNat_eq
  rw [limbAt_nat _ i h,digest,Vector.toList_ofFn,ofLE_ofFn]
  have h0:=(x 0).isLt
  have h1:=(x 1).isLt
  have h2:=(x 2).isLt
  have h3:=(x 3).isLt
  unfold number
  interval_cases i <;> norm_num <;> omega
def reply (M:Mem) (a:ℕ):{j:Stage}→Fin (length j)→Answer j
  | .first,p => .large (fun e => digest (fun l => rd M (a+(e.2.val*4+l)))) p
  | .middle,_ => .small (digest (fun l => rd M (a+l)))
def recorded (M:Mem) (a:ℕ):{j:Stage}→Answer j→Prop
  | _,.large ω p =>
      ∀ u:Fin 3,∀ l,l < 4→ rd M (a+(u.val*4+l))=limbAt (ω (p,u)) l
  | _,.small b => ∀ l,l < 4→ rd M (a+l)=limbAt b l
def atRow:{j:Stage}→Answer j→Fin (length j)→Prop
  | _,.large _ p,i => p=i
  | _,.small _,_ => True
theorem reply_recorded (M:Mem) (a:ℕ) (i:Fin (length j)) :
    recorded M a (reply M a i)∧atRow (reply M a i) i:=by
  cases j
  · exact ⟨fun u l hl => (digit (fun l => rd M (a+(u.val*4+l))) l hl).symm,rfl⟩
  exact ⟨fun l hl => (digit (fun l => rd M (a+l)) l hl).symm,trivial⟩
theorem stored_recorded {a:ℕ} {e:Answer j} {p:Fin (length j)}
    (h:recorded M a e) (hrow:atRow e p) (hp:rd N 143=toWord p.val)
    (hk : ∀ k < tapWords j,rd N (a+k)=rd M (a+k)):e.stored N a:=by
  cases e with
  | large ω i =>
    change i=p at hrow
    subst p
    exact ⟨hp,fun u l hl => (hk _ (by change u.val*4+l < 12;omega)).trans (h u l hl)⟩
  | small b => exact fun l hl => (hk _ hl).trans (h l hl)
end
end ProjectedRow.Recode.Gather
end

-- ProjectedGatherLanes.lean
section
namespace ProjectedRow.Recode.Gather
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open Branch.Scan
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400
attribute [local irreducible] semXIR rd runPrims Machine.scalar
variable {j:Stage} {R:TapRow j} {v:Input j} {s:St} {M N:Mem}
variable {p:Fin (length j)}
theorem unique {l l':Fin (lanes j)} {i i':Fin (length j)}
    (h:encodedAt j l.val i.val=encodedAt j l'.val i'.val):l=l'∧i=i':=by
  have:=i.isLt
  have:=i'.isLt
  cases j <;> simp only [encodedAt,length] at * <;> constructor <;> apply Fin.ext <;> omega
structure Result (R:TapRow j) (v:Input j) (p:Fin (length j)) (M N:Mem) (n:ℕ):Prop where
  good:Geo.Good N
  cells : ∀ l:Fin (lanes j),l.val < n →
    Geo.Cell (small j) N (encodedAt j l.val p.val) (value R v l)
  frame : ∀ k,81≤k→(∀ l:Fin (lanes j),l.val < n→k≠encodedAt j l.val p.val) →
    rd N k=rd M k
theorem lanes_spec (I:Array Word) (hr:Loaded R s.M) (hv:Transformed j v s.M)
    (hd:rd s.M 143=toWord p.val) (hh:Geo.Good s.M) (hs:2^34≤s.M.size)
    (n:ℕ) (hn:n≤lanes j) :
    Result R v p s.M (semXIR I (each (oneLane j) n).ir s).M n:=by
  induction n with
  | zero =>
    simp only [each,Dense.Op.ir,semXIR,runPrims_nil]
    exact ⟨hh,fun l h => False.elim (Nat.not_lt_zero l.val h),fun _ _ _ => rfl⟩
  | succ n ih =>
    let l:Fin (lanes j):=⟨n,hn⟩
    let q:=semXIR I (each (oneLane j) n).ir s
    have h:Result R v p s.M q.M n:=ih (by omega)
    have hed (k) (hk:81≤k) (hj:k < 2^27∨trans j≤k) :
        rd q.M k=rd s.M k :=
      h.frame k hk (fun a _ => by obtain ⟨h1,h2,_⟩:=place j a p; omega)
    have hu:Loaded R q.M :=
      loaded_transfer hr (fun k hk hl => hed _ (by omega) (.inl (by omega)))
    have hT:Transformed j v q.M :=
      fft_transfer hv (fun k hk _ => hed _ (by have:=tr_lo j;omega) (.inr hk))
    have hm:2^34≤q.M.size:=by unfold q;rw [size_sem]; exact hs
    obtain ⟨hg,hv',hk⟩:=one_spec I l hm h.good hu hT
      ((hed 143 (by decide) (by left;decide)).trans hd)
    rw [each,Dense.Op.ir,semXIR_seq]
    refine ⟨hg,?_,?_⟩
    · intro a ha
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ha) with he|hb
      · have he':a=l:=Fin.ext he
        subst a
        exact hv'
      apply (h.cells a hb).move
      exact hk _ (by have:=(place j a p).1;omega)
        (fun e => (Nat.ne_of_lt hb) (congrArg Fin.val (unique e).1))
    intro k hi hx
    exact (hk k hi (hx l (Nat.lt_succ_self n))).trans
      (h.frame k hi (fun a ha => hx a (by omega)))
def reduce:Dense.Op :=
  .block [set 12 31,set 13 33,set 14 0x1a7bf2cb9,set 15 0x1d5971e68]
theorem reduce_spec (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size) :
    let N:=(semXIR I reduce.ir s).M
    Geo.Good N ∧ ∀ k,16≤k→ rd N k=rd s.M k:=by
  refine ⟨⟨inv_sem _ (by simp +decide [reduce,Dense.Op.ir,WF,Prim.dst,X.set]) hi,?_,
    by rw [size_sem];omega⟩,?_⟩
  · simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [reduce,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,X.set,Prim.run,Dense.Prepared,
        size_set,rd_set_self,rd_set_ne]
    exact ⟨by omega,rfl,rfl,rfl,rfl⟩
  intro k hk
  simp (disch:=omega) only
    [reduce,Dense.Op.ir,semXIR,runPrims_cons,runPrims_nil,X.set,Prim.run,rd_set_ne]
end
end ProjectedRow.Recode.Gather
end
