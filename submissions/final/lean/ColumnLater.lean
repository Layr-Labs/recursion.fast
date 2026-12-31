import ColumnTrail

/-! ## FrontData -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm6.V Lvm6.Subfield32.Fast
open Machine.Chain (connected)
set_option maxRecDepth 20000
variable {v w π ρ front other : Proof} {p q : Nat} {t L R : Log} {s d : Digest}

theorem connected_schedule : connected schedule := by decide +kernel

theorem contiguous {i : Nat} (hi : i+1 < 325) :
    (span i).1 + (span i).2 = (span (i+1)).1 := by
  have bound : i+1 < schedule.length := by rw [lengths]; exact hi
  have left : i < schedule.length := by omega
  have right : i < schedule.tail.length := by rw [List.length_tail]; omega
  have mem : (span i,span (i+1)) ∈ schedule.zip schedule.tail := by
    refine List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip]; omega,?_⟩
    rw [List.getElem_zip,List.getElem_tail,span,span,List.getD_eq_getElem _ _ left,
      List.getD_eq_getElem _ _ bound]
  exact eq_of_beq (List.all_eq_true.mp connected_schedule _ mem)
theorem Trail.prefix (a : Trail L v t p s) (b : Trail R w t q d)
    (i : Nat) (hi : i ≤ p) (bound : i < 325) :
    v.extract 0 (span i).1 = w.extract 0 (span i).1 := by
  induction i with
  | zero => rw [show span 0 = (0,0) by unfold span; rfl]; simp
  | succ i ih =>
    cases i with
    | zero => rw [show span 1 = (0,840) by unfold span; rfl]; simp
    | succ i =>
      have prev := ih (by omega) (by omega)
      have data := a.pieces b (i := i+1) (by omega) hi
      unfold piece at data
      have eq := congrArg₂ (fun x y : ByteArray => x ++ y) prev data
      rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
        Nat.max_eq_right (Nat.le_add_right ..),contiguous bound] at eq
      exact eq
theorem Trail.answer (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (hi : i < p) :
    fmAns (target v) zeroDL L i = fmAns (target w) zeroDL R i := by
  obtain ⟨x,y,h,hx⟩ := a.data i hi
  obtain ⟨z,u,g,hz⟩ := b.data i (by rw [← b.len,a.len]; exact hi)
  rw [h,Option.some.injEq,Prod.mk.injEq] at g
  rw [hx,hz,g.2]

theorem Trail.state (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (hi : i ≤ p) {x y : Digest} (h : At L v i x) (g : At R w i y) : x = y := by
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ h.pos)
  | succ i =>
    have eq := a.answer b (i := i) hi
    exact Option.some.inj (h.answer.symm.trans (eq.trans g.answer))

theorem Trail.front_eq (a : Trail L v t p s) (b : Trail R w t q d)
    (view : View π front v) (otherView : View ρ other w) (hi : 203 ≤ p) : front = other := by
  have pre := a.prefix b 203 hi (by decide)
  rw [schedule_fit.mix] at pre
  change v.extract 0 6984 = w.extract 0 6984 at pre
  have sub (x y : Nat) (hx : x ≤ y) (hy : y ≤ 6984) : v.extract x y = w.extract x y := by
    have eq := congrArg (fun z : Proof => z.extract x y) pre
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_left hy,Nat.min_eq_right hy] using eq
  have head := sub 0 840 (by decide) (by decide)
  rw [view.header,otherView.header] at head
  have body := sub (840+136) (6848+136) (by decide) (by decide)
  rw [view.body 840 6848 le_rfl (by decide) le_rfl,
    otherView.body 840 6848 le_rfl (by decide) le_rfl] at body
  have eq := congrArg₂ (fun x y : ByteArray => x ++ y) head body
  rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,
    Nat.min_eq_left (by decide : 0 ≤ 840),Nat.max_eq_right (by decide : 840 ≤ 6848)] at eq
  rw [← view.hf,ByteArray.extract_zero_size,show front.size = other.size from view.hf.trans otherView.hf.symm,
    ByteArray.extract_zero_size] at eq
  exact eq
theorem Trail.seen (a : Trail L v t p s) {i : Nat} (hi : i < p) {x : Digest}
    (h : At L v (i+1) x) : Seen t x := by
  obtain ⟨z,u,g,hz⟩ := a.data i hi
  have eq : u = x := Option.some.inj (hz.symm.trans h.answer)
  subst u
  exact ⟨_,List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i,g⟩)⟩

structure FrontData (t : Log) (p : Nat) (cl : FClaim) : Prop where
  source : ∃ (L : Log) (v π front : Proof) (s : Digest) (u : Packed674.Wire.Cursor) (last : NS) (r : Compact.Result),
    Trail L v t p s ∧ View π front v ∧ (∃ q, History L q t) ∧ ¬ FullBad L ∧
    At L v 32 u.st ∧ u.pending = π.extract 5840 5936 ∧ At L v 203 last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
    Compact.capture Compact.eval (hdrView P17B (hdrBytesB front)) front last.acc.reverse = some (r,[]) ∧
    cl = r.claim (hdrView P17B (hdrBytesB front))

theorem FrontData.unique {x y : FClaim} (a : FrontData t p x) (b : FrontData t p y)
    (hi : 203 ≤ p) : x = y := by
  obtain ⟨L,v,π,front,s,u,last,dot,tr,view,⟨q,h⟩,clean,initialFact,buf,stop,drive,read,rfl⟩ := a.source
  obtain ⟨R,w,ρ,other,d,j,z,dt,ts,vs,⟨r,g⟩,ok,start,bj,fin,drv,res,rfl⟩ := b.source
  have same := tr.front_eq ts view vs hi
  subst other
  have seed := tr.state ts (by omega) initialFact start
  have pre := tr.prefix ts 203 hi (by decide)
  rw [schedule_fit.mix] at pre
  change v.extract 0 6984 = w.extract 0 6984 at pre
  have msg : u.pending = j.pending := by
    rw [buf,bj,← view.seed 5840 5936 (by decide) (by decide) (by decide),
      ← vs.seed 5840 5936 (by decide) (by decide) (by decide)]
    have eq := congrArg (fun z : Proof => z.extract 880 976) pre
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_right (by decide : 976 ≤ 6984),
      Nat.min_eq_left (by decide : 976 ≤ 6984)] using eq
  have beginEq : Front.startState u = Front.startState j := by rw [Front.startState,Front.startState,seed,msg]
  have left := (Front.drive_replay front h clean (tr.seen hi stop) drive).2
  have right := (Front.drive_replay front g ok (ts.seen hi fin) drv).2
  let k := fun z : NS => OProg.ret (decide (z = last))
  have eq := left k
  rw [beginEq,right] at eq
  simp [k,OProg.runLog] at eq
  subst z
  rw [read,Option.some.injEq,Prod.mk.injEq] at res
  rw [res.1]
end
end Packed674.Columns14.Transcript

end

/-! ## FirstWeight -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm6.V Lvm6.Subfield32.Fast
open Machine.Chain (digestAt)
open Packed674.Wire

def firstWeightAt (t : Log) : Weight × E2 :=
  if h : ∃ cl, FrontData t t.length cl then
    let r := Packed674.Wire.fieldOf (digestAt t 203)
    (initialWeight h.choose r, firstBatch h.choose.v.toE2 ((queryAt t 203).extract 32 80) r)
  else (0,0)

variable {L t : Log} {π front v : Proof} {n : Nat} {s d st : Digest} {q : ByteArray}
  {initial : Digest × Array Packed674.Sample} {u : Cursor} {last : NS} {r : Compact.Result}
  {e : Execution} {eq : Equation}

theorem first_seed (h : View π front v) (uniq : (L.map Prod.fst).Nodup) (first : (V.q0Q,d) ∈ L)
    (second : (digestBytes d ++ front.extract 0 840,st) ∈ L)
    (seeded : Success L (Packed674.Wire.seed .first) {pi := π,st,k := Front.packedSize,path := Front.packedSize+13768} initial u) :
    At L v 32 u.st ∧ u.pending = π.extract 5840 5936 := by
  have sf := schedule_fit
  have beginAt := at_header (v := v) uniq first (st := st) (by
    change (digestBytes d ++ v.extract 0 840,st) ∈ L
    rwa [h.header]) sf.header
  have q : Packed674.Wire.seedQuery {pi := π,st,k := Front.packedSize,path := Front.packedSize+13768} =
      digestBytes st ++ piece v (840,40) := by
    simp only [Packed674.Wire.seedQuery,Front.packedSize,ByteArray.empty_append,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 5800 ≤ 5800+32),Nat.max_eq_right (by decide : 5800+32 ≤ 5800+40)]
    exact congrArg (digestBytes st ++ ·) (h.seed 5800 5840 (by decide) (by decide) (by decide)).symm
  obtain ⟨seed,fp,kp,bp⟩ := seed_route seeded _ _ q
  exact ⟨seed _ sf.seed beginAt,bp⟩

theorem first_weight (tr : Trail L v t n s) (hi : 204 ≤ n) (hist : History L q t)
    (clean : ¬FullBad L) (view : View π front v)
    (seedAt : At L v 32 u.st) (buf : u.pending = π.extract 5840 5936)
    (stop : At L v 203 last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true)
    (cap : Compact.capture Compact.eval (hdrView P17B (hdrBytesB front)) front last.acc.reverse = some (r,[]))
    (empty : last.buf.isEmpty = true)
    {i : Cursor} (run : Reader.Run L i
      u {u with st := last.st,pending := last.buf} (r.outputs (hdrView P17B (hdrBytesB front))).1 initial eq e)
    (history : HistoryAt L v π e) :
    let x := hdrView P17B (hdrBytesB front)
    firstWeightAt t = (initialWeight (r.claim x) eq.lambda.toE2,
      (Reader.start initial (r.outputs x).1 e.answers eq.lambda).target.toE2) := by
  intro x
  have fd : FrontData t t.length (r.claim x) := by
    rw [tr.len]
    exact ⟨L,v,π,front,s,u,last,r,tr,view,⟨q,hist⟩,clean,seedAt,buf,stop,drive,cap,rfl⟩
  have ex : ∃ cl, FrontData t t.length cl := ⟨_,fd⟩
  obtain ⟨z,a,get,ans⟩ := tr.data 203 hi
  have same : a = e.v.st := Option.some.inj (ans.symm.trans history.first.state.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨203,get⟩))
  obtain ⟨_,read,_,field,_⟩ := group_ok run.mix
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have msg : target v 203 z = (groupSeg e.u e.v).query :=
    congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read same)
  obtain ⟨_,content,sz,hu⟩ := take_ok run.answers
  have clear : last.buf = .empty := by simpa [ByteArray.isEmpty] using empty
  have pending : e.u.pending = e.answers := by rw [hu]; simp [clear]
  have size : (digestBytes e.u.st).size = 32 := e.u.st.size_toArray
  have payload : (groupSeg e.u e.v).query.extract 32 80 = e.answers := by
    rw [groupSeg,ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pending]
    change (e.answers ++ _).extract 0 48 = _
    rw [ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]
  rw [firstWeightAt,dite_eq_left ex,ex.choose_spec.unique fd (by rw [tr.len]; omega),
    queryAt,Machine.Chain.digestAt,get,Option.getD_some]
  simp only [msg,same,field,payload,Compact.Result.outputs_eq]
  exact Prod.ext rfl (initialBatch _ _ _).symm
end
end Packed674.Columns14.Transcript

end

/-! ## RowRead -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery
open Machine.Chain (morePos expand_pos draw_pos rowInputs rowInputs_eq row_slices
  absorbed absorbed_group challengesAt)
variable {L t : Log} {p m : Nat} {s : Digest} {v : Proof} {l : Layer} {a d : Digest}
    {nonce : ByteArray} {ps : List Nat}

def drawPos (l : Layer) (x : Draw (extra l+1)) :=
  let b := digestBytes (x 0)
  morePos l (Fin.tail x) (l.positions (b.extract 0 16 ++ b.extract 24 32) 4)

theorem readDraw (h : (Reader.draw l a nonce).runLog L = some (some (ps,d))) :
    ∃ x : Draw (extra l+1), BEEP.Finish L (digestBytes a ++ nonce) d x ∧ drawPos l x = ps := by
  cases l
  · simp only [Reader.draw,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
    split at h
    · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
      split at hr
      · obtain ⟨r,he,hr⟩ := bind_inv hr
        change some (some r) = some (some (ps,d)) at hr
        cases hr
        obtain ⟨x,fin,eq⟩ := expand_pos he
        refine ⟨consDraw b x,finish_cons hb fin,?_⟩
        simp only [drawPos,consDraw]
        exact eq
      · cases hr
    · cases h
  · exact draw_pos (l := .middle) h
  · exact draw_pos (l := .last) h

def positionsAt (t : Log) (p : Nat) (l : Layer) := drawPos l (drawsAt t p (extra l+1))

theorem Trail.positionsAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+(extra l+1) ≤ m)
    (endAt : At L v (p+(extra l+1)) d) (run : (Reader.draw l a nonce).runLog L = some (some (ps,d))) :
    Transcript.positionsAt t p l = ps := by
  obtain ⟨x,fin,eq⟩ := readDraw run
  rw [Transcript.positionsAt,h.drawsAt clean fin endAt hi,eq]

theorem firstRows_eq {root : Digest} {cs : Array (FE2 × FE2)} {c : Cursor}
    {rows out : Array Packed674.Sample} (x : Position 0 → Word)
    (consistent : ∀ j : Position 0, ∀ z, (Layer.first.point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Reader.Evidence14 root L cs ps c rows out) :
    rowInputs x cs ps (c.pi.extract c.k (c.k+ps.length*256)) rows = out := by
  induction ev with
  | done => rfl
  | @step p ps c rows out y row u read raw op rest ih =>
    have hp : p < domainSize 0 := op.1
    have hy := consistent ⟨p,hp⟩ _ read
    have hr : row = c.pi.extract c.k (c.k+256) := by
      simp [Reader.row14,guard] at raw
      split at raw <;> simp_all
      split at raw <;> simp_all
    obtain ⟨_,file,pos,_⟩ := Reader.row_state raw
    obtain ⟨a,b⟩ := row_slices c.pi c.k ps.length
    rw [rowInputs,List.length_cons,a,b,dite_eq_left hp,← hy,← hr]
    rw [file,pos] at ih
    exact ih

def rowsAt (k : Fin 3) (x : Position k → Word) (q : ByteArray) (t : Log) :=
  rowInputs x (challengesAt t (Policy.blockAt k)) (positionsAt t (Policy.drawAt k) (tree k)) (absorbed q) #[]

theorem Trail.rowsAt {k : Fin 3} {e : Early} {w : Cursor} {root : Digest}
    (h : Trail L v t m s) (clean : ¬FullBad L)
    (x : Position k → Word) (early : (tree k == .last) = false)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (cap : Captured L v (Policy.blockAt k) e.block.challenges)
    (late : Policy.blockAt k+17 ≤ m) (afterDraw : Policy.drawAt k+(extra (tree k)+1) ≤ m)
    (endAt : At L v (Policy.drawAt k+(extra (tree k)+1)) e.groupStart.st)
    (authAt : Reader.AuthAt L (tree k) root e.block.challenges #[] e.request e.rows e.groupStart)
    (grouped : Success L (group (9+Reader.draws (tree k))) e.groupStart e.r w) :
    Transcript.rowsAt k x (groupSeg e.groupStart w).query t = e.rows := by
  obtain ⟨n,auth⟩ := authAt.run
  obtain ⟨_,pos,buf,_⟩ := counters early authAt.anchor auth
  rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at pos
  rw [pos] at buf
  rw [Transcript.rowsAt,h.challengesAt late cap,absorbed_group grouped,buf]
  fin_cases k
  · obtain ⟨_,_,_,_,d,ps,u,_,draw,len,ev,_,uk,up⟩ := Reader.first_auth_run auth authAt.anchor
    have read := firstRows_eq x consistent ev
    rw [up,uk,len] at read
    rw [h.positionsAt clean afterDraw endAt draw]
    exact read
  · obtain ⟨_,_,_,d,ps,u,_,draw,len,uk,up,ev⟩ := auth_rows (l := .middle) auth authAt.anchor
    have read := rowInputs_eq x early consistent ev
    rw [up,uk,len] at read
    rw [h.positionsAt clean afterDraw endAt draw]
    exact read
  · contradiction
end
end Packed674.Columns14.Transcript

end

/-! ## Later -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {m p : Nat} {s d : Digest} {q : ByteArray} {v : Proof}
theorem Trail.through (tr : Trail L v t m s) (h : History L q t) (hp : 0 < p) (hi : p+1 ≤ m)
    (a : At L v (p+1) d) : History L (digestBytes d) (through t (p+1)) := by
  obtain ⟨z,u,hz,hu⟩ := tr.data p hi
  have eq : u = d := Option.some.inj (hu.symm.trans a.answer)
  subst u
  exact through_history h hp hz
def fourAt (t : Log) (k : Fin 3) : Four :=
  replayFour (through t (Policy.blockAt k + 17)) (Machine.Chain.samplesAt t (Policy.seedAt k)).toList

variable {L t : Log} {k : Fin 3} {b : BEEP.Block} {st : Packed674.Wire.State} {c u : Cursor}
    {ss : Array Packed674.Sample} {y : FE2} {m o : Nat} {s : Digest} {q : ByteArray} {π front v : Proof}

theorem Trail.fourAt (tr : Trail L v t m s) (h : History L q t)
    (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (late : Policy.blockAt k+17 ≤ m)
    (fold : Folded L k st c u b ss y) (a : CursorAt L v π (Policy.blockAt k) o 0 c)
    (view : View π front v) (lo : 5936 ≤ o) (hi : o+816 ≤ 16840)
    (fit : Fits (Policy.blockAt k) (four (o+1048)))
    (samples : Machine.Chain.samplesAt t (Policy.seedAt k) = st.1.2) : Transcript.fourAt t k = summary b := by
  obtain ⟨_,endFold⟩ := folds_trace view fold.run lo hi fit a
  obtain ⟨prior,hist,_⟩ := a.state.fold_history ver (by simp [a.pending]) fold.layout
  have hh := tr.through (p := Policy.blockAt k+16) h (by omega) late endFold.state
  have eq := History.unique clean hh (blockLog_history fold.layout hist) rfl
  rw [Transcript.fourAt,eq,samples,← fold.input,replayFour_eq fold.layout]
def mixInput (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) (t : Log) (q : ByteArray) :
    MixInput :=
  let f := fourAt t k
  ⟨f.project (prior t).1,f.eval (prior t).2,
    f.d.out ++ (rowsAt k (coordinates u k) q t).toList,highFour (highAt t l)⟩

def exactInput (e : Early) (W : Weight) : MixInput :=
  ⟨BEEP.projected e.block W,e.y.toE2,e.samples,e.tail⟩

def step (a : MixInput) (k l : Fin 3) (r : E2) : Weight × E2 :=
  let n := Basis.bits l
  (transfer (lowRecode 4 n (97*2^(Input.shift k))) a.proj r a.samples,
    a.y + r * (batchPoly (Columns14.valueTerm (Input.shift k) a.high) a.samples).eval r)

def nextWeightAt (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) (t : Log) :=
  step (mixInput u k l prior t (queryAt t (Policy.mixAt l))) k l (Packed674.Wire.fieldOf (Machine.Chain.digestAt t (Policy.mixAt l)))

def middleWeightAt (u : Assignment keys) := nextWeightAt u 0 1 firstWeightAt
def lastWeightAt (u : Assignment keys) := nextWeightAt u 1 2 (middleWeightAt u)
variable {L t : Log} {k l : Fin 3} {st z : Reader.PartialOpening} {i j : Cursor} {c w : Cursor} {e : Early}
    {v π front : Proof} {n o : Nat} {s : Digest} {q : ByteArray} {u : Assignment keys}

def PointsOK (u : Assignment keys) (L : Log) (k : Fin 3) : Prop :=
  ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (coordinates u k j).toNat

attribute [local irreducible] fourAt rowsAt highAt
theorem Trail.mix_input (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (view : View π front v) (lo : 5936 ≤ o) (hi : o+816 ≤ 16840)
    (fit : Fits (Policy.blockAt k) (four (o+1048)))
    (a : CursorAt L v π (Policy.blockAt k) o 0 c)
    (cap : Captured L v (Policy.blockAt k) e.block.challenges)
    (run : Reader.EarlyAt L k l st z i j c w e)
    (early : (tree k == .last) = false) (consistent : PointsOK u L k)
    (late : Policy.blockAt k+17 ≤ n) (afterDraw : Policy.drawAt k+(extra (tree k)+1) ≤ n)
    (endAt : At L v (Policy.drawAt k+(extra (tree k)+1)) e.groupStart.st)
    (afterSeed : Policy.seedAt l+30 ≤ n) (before : At L v (Policy.seedAt l+30) e.request.cursor.st)
    (samples : Machine.Chain.samplesAt t (Policy.seedAt k) = st.next.2)
    {prior : Log → Weight × E2} {W : Weight} (value : prior t = (W,st.target.toE2)) :
    mixInput u k l prior t (groupSeg e.groupStart w).query = exactInput e W := by
  obtain ⟨_,_,fold,_⟩ := run.link
  have f := tr.fourAt hist clean ver late fold a view lo hi fit samples
  have high := tr.highAt clean afterSeed (z := Reader.state z) run.link before (List.append_nil _).symm hist
  have rows := tr.rowsAt clean _ early consistent cap late afterDraw endAt run.auth run.group
  rw [mixInput,f,high,value,rows]
  have claim : (summary e.block).eval st.target.toE2 = e.y.toE2 := fold.claim
  have output : (summary e.block).d.out = e.ss.toList := fold.output
  rw [claim,output,exactInput,Early.samples,Array.toList_append]
  rfl

theorem Trail.mix_data (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (run : Reader.EarlyAt L k l st z i j c w e)
    (hi : Policy.mixAt l < n) (atEnd : At L v (Policy.mixAt l+1) w.st) :
    queryAt t (Policy.mixAt l) = (groupSeg e.groupStart w).query ∧
    Packed674.Wire.fieldOf (Machine.Chain.digestAt t (Policy.mixAt l)) = e.r.toE2 := by
  obtain ⟨z,d,get,ans⟩ := tr.data _ hi
  have eq : d = w.st := Option.some.inj (ans.symm.trans atEnd.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨_,get⟩))
  obtain ⟨_,read,_,field,_⟩ := Packed674.Wire.group_ok run.group
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt,Machine.Chain.digestAt,get,Option.getD_some]
  exact ⟨congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read eq),
    (congrArg Packed674.Wire.fieldOf eq).trans field⟩

theorem exactInput_step (run : Reader.EarlyAt L k l st z i j c w e) (W : Weight) :
    step (exactInput e W) k l e.r.toE2 =
      (Columns14.transmit (Input.shift k) l e.block W e.r e.samples,z.target.toE2) := by
  refine Prod.ext rfl ?_
  have shift : (if tree k == .first then 8 else 4) = Input.shift k := by fin_cases k <;> decide
  have claim := congrArg Reader.PartialOpening.target run.claim
  simp only [Reader.advanceClaim,shift] at claim
  rw [claim]
  exact (Columns14.mix_read (Input.shift k) e.r e.tail e.samples (e.y,st.terms,e.r) (fun _ _ => 0)).1.symm

theorem Trail.next_weight (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (run : Reader.EarlyAt L k l st z i j c w e)
    (hi : Policy.mixAt l < n) (atEnd : At L v (Policy.mixAt l+1) w.st)
    {prior : Log → Weight × E2} {W : Weight}
    (read : mixInput u k l prior t (groupSeg e.groupStart w).query = exactInput e W) :
    nextWeightAt u k l prior t =
      (Columns14.transmit (Input.shift k) l e.block W e.r e.samples,z.target.toE2) := by
  obtain ⟨qr,field⟩ := tr.mix_data hist clean run hi atEnd
  rw [nextWeightAt,qr,field,read]
  exact exactInput_step run W
end
end Packed674.Columns14.Transcript

end
