import OpeningTrace76Transit
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Packed674 Packed674.Wire
open _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}
theorem rows_buffer {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t))
    (le : start ≤ c.k)
    (buf : c.pending = if l == .last then ByteArray.empty else c.pi.extract start c.k) :
    (c.k ≤ c.pi.size → t.k ≤ c.pi.size) ∧ t.k = c.k + ps.length * rowBytes l ∧
      t.pending = if l == .last then ByteArray.empty else c.pi.extract start t.k := by
  induction ps generalizing live rows c with
  | nil =>
    rw [trialOpenRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2]
      exact ⟨id,by simp,buf⟩
  | cons p ps ih =>
    rw [trialOpenRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          obtain ⟨hk,sz,pending⟩ := readRow_offsets (read_row hrow).1
          have step : c.k ≤ cur.k := by omega
          have pi := (readRow_state (read_row hrow).1).2
          have nextBuf : cur.pending = if l == .last then ByteArray.empty else
              cur.pi.extract start cur.k := by
            rw [pending,buf,pi]
            split
            · rfl
            · exact Lvm6.Inner4Ary.Node.extract_append_extract _ le step sz
          obtain ⟨bound,k,b⟩ := ih hs (le.trans step) nextBuf
          rw [pi] at b bound
          refine ⟨fun _ => bound sz,?_,b⟩
          rw [k,hk,List.length_cons,Nat.add_mul,one_mul]
          omega
    · cases e
variable {u : Log} {a d : Digest} {n : Nat} {ps zs : List Nat}
theorem more_track (h : (morePositions l n a ps).runLog L = some (zs,d))
    (start : Track L u a) : ∃ v, Adds u v n ∧ Track L v d := by
  induction n generalizing u a ps with
  | zero =>
    rw [morePositions,OProg.runLog] at h
    cases h
    exact ⟨_,Adds.refl _,start⟩
  | succ n ih =>
    rw [morePositions] at h
    obtain ⟨b,mem,next⟩ := Layer.query_inv h
    have cap : (digestBytes a ++ ByteArray.empty).size ≤ queryCap := by
      rw [ByteArray.append_empty,show (digestBytes a).size = 32 from a.size_toArray]
      decide
    obtain ⟨v,g,finish⟩ := ih next (start.step cap (by rw [ByteArray.append_empty]; exact mem))
    refine ⟨v,?_,finish⟩
    rw [Nat.add_comm]
    exact (Adds.step _ _).trans g
theorem draw_hist (start : Track L u c.st) : History L (request c) u := by
  apply start.atQuery
  rw [ByteArray.size_append,ByteArray.size_extract,show (digestBytes c.st).size = 32 from c.st.size_toArray]
  unfold queryCap
  omega
theorem draw_track (ne : l ≠ .last) (h : Openings L l root cs poly c (size,out) t)
    (start : Track L u c.st) : ∃ v, Adds u v 3 ∧ Track L v t.st := by
  obtain ⟨_,_,draw,_⟩ := h
  unfold trialDraw at draw
  split at draw
  · obtain ⟨b,mem,next⟩ := Layer.query_inv draw
    dsimp only at next
    split at next
    · obtain ⟨⟨zs,d⟩,more,eq⟩ := bind_inv next
      change some (some (zs,d)) = some (some (_,t.st)) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj eq))
      rw [ite_eq_right (show ¬(l == .last) = true by simp [ne])] at more
      obtain ⟨v,g,finish⟩ := more_track more ((draw_hist start).step mem)
      exact ⟨v,(Adds.step _ _).trans g,finish⟩
    · cases next
  · cases draw
theorem rows_bound (run : Success L (trialRows l root cs poly) c (size,out) t)
    (empty : c.pending = .empty) : t.pending.size ≤ 8192 := by
  obtain ⟨_,_,ps,d,read,_,len,h⟩ := rows_trace run
  obtain ⟨_,rfl,_,rfl⟩ := take_raw read
  obtain ⟨_,k,buf⟩ := rows_buffer h le_rfl (by simp [empty])
  rw [buf]
  split
  · decide
  · rw [ByteArray.size_extract,k,len]
    dsimp only
    have small : queries l * rowBytes l ≤ 8192 := by cases l <;> decide
    omega
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open Lvm6.CompactB
open RecursionFast Lvm Packed674 Packed674.Wire BEEP
open Packed674.Machine.Chain (queryAt drawsAt samplesAt seedBuffer)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
def highAt (l : Layer) (t : Log) := (queryAt t (seedIndex l)).extract 32 96
structure SeedView (l : Layer) (t : Log) (high : ByteArray)
    (initial : Digest × Array Packed674.Sample) : Prop where
  slot : SeedSlot l t initial.1
  highEq : highAt l t = high
  samples : samplesAt t (seedIndex l) = initial.2
variable {L t u : Log} {n i : Nat} {q : ByteArray} {d : Digest} {l : Layer}
theorem Slot.query (h : Slot t i q d) : queryAt t i = q := by
  rw [queryAt,h,Option.getD_some]
theorem trail_draws {x : Machine.Future.Draw n} (g : Adds (trail q t x) u i) :
    drawsAt u t.length n = x := by
  induction n generalizing q t with
  | zero => exact funext fun j => Fin.elim0 j
  | succ n ih =>
    have a := (trail_slot.next g).digest
    rw [trail] at g
    have b := ih g
    funext j
    cases j using Fin.cases with
    | zero => exact a
    | succ j =>
      have e := congrFun b j
      simp only [drawsAt,List.length_cons,Fin.tail] at e
      simp only [drawsAt,Fin.val_succ,show t.length+(j.val+1) = t.length+1+j.val by omega]
      exact e
theorem seed_view {initial : Digest × Array Packed674.Sample} {c w e : Cursor}
    (h : Success L (trialSeed l) c initial w)
    (a : Success L advance w d e) (start : Track L t c.st)
    (len : t.length = seedIndex l) (size : c.pending.size = 64) :
    ∃ v, Adds t v 31 ∧ Track L v e.st ∧ e.pending = .empty ∧ SeedView l v c.pending initial := by
  obtain ⟨fit,eq,sz⟩ := later_size h
  obtain ⟨seg,_,key,fin,samples,_⟩ := later h
  have cap : (Wire.seedQuery c).size ≤ queryCap := by
    simp only [Wire.seedQuery,ByteArray.size_append,ByteArray.size_extract,size,
      show (digestBytes c.st).size = 32 from c.st.size_toArray]
    unfold queryCap
    omega
  have hist : History L seg.query t := by rw [key]; exact start.atQuery cap
  obtain ⟨mem,rfl⟩ := advance_ok a
  have cap₂ : (digestBytes w.st ++ w.pending).size ≤ queryCap := by
    rw [ByteArray.size_append,sz,show (digestBytes w.st).size = 32 from w.st.size_toArray]
    decide
  let past := trail seg.query t seg.draw
  let g := Adds.step past (digestBytes w.st ++ w.pending,d)
  have read : Slot ((digestBytes w.st ++ w.pending,d)::past) (seedIndex l)
      seg.query (seg.draw 0) := by rw [← len]; exact trail_slot.next g
  refine ⟨_,trail_adds.trans g,(hist.finish fin).step cap₂ mem,rfl,?_,?_,?_⟩
  · refine ⟨seg.query,seg.draw 0,read,?_,?_⟩
    · rw [key,eq,seed_suffix c fit]
    · rw [key,eq]; exact seed_window c fit cap
  · have hs : (digestBytes c.st).size = 32 := c.st.size_toArray
    rw [highAt,read.query,key,Wire.seedQuery,ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs]
    change ((c.pending ++ _) ++ _).extract 0 64 = _
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]; omega),
      ByteArray.extract_append_left_exact _ _ _ _ size.ge,← size,ByteArray.extract_zero_size]
  · have hs : (digestBytes w.st).size = 32 := w.st.size_toArray
    have length : past.length = t.length+30 := trail_adds.len
    rw [samplesAt,← len,trail_draws g,samples,seedBuffer,← length]
    have z := Slot.head (digestBytes w.st ++ w.pending) d past
    rw [z,Option.getD_some]
    dsimp only
    rw [ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs]
    change seedSamples _ (w.pending.extract 0 96) = _
    rw [← sz,ByteArray.extract_zero_size]
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP
open _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
def nextLayer (l : Layer) := if l == .first then Layer.middle else .last
structure Ready (L : Log) (l : Layer) (s : PartialOpening) (c : Cursor) : Prop where
  tracked : ∃ t, t.length = blockIndex l ∧ Track L t c.st ∧ c.pending = .empty ∧ SeedSlot l t s.next.1
structure DrawAt (L : Log) (l : Layer) (root : Digest) (cs : Pairs) (c : Cursor) (t : Log) : Prop where
  len : t.length = drawIndex l
  hist : History L (request c) t
  slot : SeedSlot l t root
  pairs : challenges l t = cs
def Switch (L : Log) (l : Layer) (s z : PartialOpening) (cs : Pairs) :=
  ∃ ss y high out size e a r t, z = advanceClaim l s cs ss y high z.next out r ∧
    Openings L l s.next.1 cs #[] e (size,out) a ∧ DrawAt L l s.next.1 cs e t ∧
    SeedView (nextLayer l) t high z.next
variable {L : Log} {l : Layer} {cs : Pairs} {s z : PartialOpening} {c w : Cursor}
theorem early_stage (ne : l ≠ .last) (early : Early L l s c z w cs)
    (ready : Ready L l s c) : Switch L l s z cs ∧ Ready L (nextLayer l) z w := by
  obtain ⟨ss,y,b,high,v,initial,f,d,e,size,out,a,r,fold,read,_,seed,adv,rows,grouped,eq⟩ := early
  obtain ⟨t,len,start,empty,slot⟩ := ready.tracked
  obtain ⟨u,g,endFold,emp,pairs⟩ := block_track fold start len empty
  have index : u.length = seedIndex (nextLayer l) := by
    rw [g.len,len]
    cases l <;> first | contradiction | rfl
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨j,h,draw,zero,view⟩ := seed_view seed adv endFold index (by
    simp only [emp,ByteArray.empty_append,sz])
  have pen : b.pending ++ high = high := by rw [emp,ByteArray.empty_append]
  rw [show ({b with k := b.k+64,pending := b.pending ++ high} : Cursor).pending = high from pen] at view
  obtain ⟨k,x,afterDraw⟩ := draw_track ne (openings rows) draw
  obtain ⟨m,z1,afterGroup,em⟩ := group_track grouped afterDraw (rows_bound rows zero)
  have length : j.length = drawIndex l := by
    rw [h.len,index]
    cases l <;> first | contradiction | rfl
  have length' : m.length = blockIndex (nextLayer l) := by
    rw [z1.len,x.len,length]
    cases l <;> first | contradiction | rfl
  rw [eq]
  exact ⟨⟨ss,y,high,out,size,e,a,r,j,rfl,openings rows,
    ⟨length,draw_hist draw,slot.next (g.trans h),pairs h⟩,view⟩,
    ⟨m,length',afterGroup,em,view.slot.next (x.trans z1)⟩⟩
def terminalAt (t : Log) : Array FE2 :=
  tailPoly ((t.head?.getD default).1.extract 32 (32+1616))
theorem final_stage {v : Pending} {lambda : FE2} {tag : Digest}
    (last : Last L lambda s c v w) (ready : Ready L .last s c)
    (lenHigh : v.high.size = 1616) (logged : (digestBytes w.st ++ v.high,tag) ∈ L) :
    ∃ t, DrawAt L .last s.next.1 v.cs {w with st := tag,pending := .empty} t ∧
      terminalAt t = tailPoly v.high := by
  obtain ⟨t,len,start,empty,slot⟩ := ready.tracked
  obtain ⟨_,_,_,_,fold,_,read,_⟩ := last
  obtain ⟨u,g,endFold,_,pairs⟩ := block_track fold start len empty
  have same : w.st = _ := congrArg Cursor.st (take_raw read).2.2.2
  rw [← same] at endFold
  let pair := (digestBytes w.st ++ v.high,tag)
  have cap : (digestBytes w.st ++ v.high).size ≤ queryCap := by
    rw [ByteArray.size_append,show (digestBytes w.st).size = 32 from w.st.size_toArray,lenHigh]
    decide
  have tr := endFold.step cap logged
  have h := Adds.step u pair
  refine ⟨pair::u,⟨?_,draw_hist tr,slot.next (g.trans h),pairs h⟩,?_⟩
  · rw [List.length_cons,g.len,len]
    rfl
  · have size : (digestBytes w.st).size = 32 := w.st.size_toArray
    simp only [terminalAt,pair,List.head?_cons,Option.getD_some,
      Lvm6.CompactB.ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
    change tailPoly (v.high.extract 0 1616) = _
    rw [← lenHigh,ByteArray.extract_zero_size]
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP Route
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
theorem Run.staged {L : Log} {target : FE2} {o : Transport.Opening} {f : ByteArray} {z : Lvm6.V.NS}
    {v : Pending} {c : Cursor} {a b : Pairs} {tag : Digest} {check : Equation → Bool}
    {p : PrefixData} {s : Initial.Data} {stmt : Digest} {pi : Proof}
    (hp : Initial.recover stmt pi L = some (p,s))
    (tr : Grid.Trace L f (Transcript.start s) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (run : Run L target (s.cap,s.samples) (initialCursor o z.st) v c a b)
    (lenHigh : v.high.size = 1616) (logged : (digestBytes c.st ++ v.high,tag) ∈ L)
    (last : (Opening.rows v c tag check).runLog L = some true) :
    ∃ answers u w j x k y result stop t,
      Success L (takeBytes 48) (initialCursor o z.st) answers u ∧ Success L (group 4) u v.eq.lambda w ∧
      Early L .first (start (s.cap,s.samples) target answers v.eq.lambda) w j x a ∧
      Early L .middle j x k y b ∧ Last L v.eq.lambda k y v c ∧
      Switch L .first (start (s.cap,s.samples) target answers v.eq.lambda) j a ∧
      Switch L .middle j k b ∧
      Auth.Openings L .last k.next.1 v.cs (tailPoly v.high) {c with st := tag,pending := .empty}
        result stop ∧ DrawAt L .last k.next.1 v.cs {c with st := tag,pending := .empty} t ∧
      Route.terminalAt t = tailPoly v.high := by
  obtain ⟨answers,u,w,j,x,k,y,result,stop,ha,hg,hf,hm,hr,_,_,auth,_⟩ := run.authenticated last
  obtain ⟨first,r⟩ := early_stage (by decide) hf ⟨lambda_track hp tr ha hg⟩
  obtain ⟨middle,r'⟩ := early_stage (by decide) hm r
  obtain ⟨t,draw,poly⟩ := final_stage hr r' lenHigh logged
  exact ⟨answers,u,w,j,x,k,y,result,stop,t,ha,hg,hf,hm,hr,first,middle,auth,draw,poly⟩
end
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Packed674 Packed674.Wire LeanVM.Parameters Polynomial Finset
open _root_.Trial.Entry.Opening.Trace.Auth
open Machine (Dispatch Test schedule selectTest)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
abbrev Coordinates := (l : Layer) → Fin (sites l) → Word
abbrev DrawPoly := Layer → Log → Log → E2[X]
def drawTest (x : Coordinates) (poly : DrawPoly) (l : Layer) (pre t : Log) : Test :=
  let root := rootAt l t
  let data := Machine.frozenPrefix pre root
  test l pre ((matchedSites l data root (x l) (challenges l t) (poly l pre t)).image Fin.val)
def overlay (x : Coordinates) (poly : DrawPoly) (base : Dispatch) : Dispatch := fun pre q t =>
  if q.size ≤ 40 then
    if t.length = drawIndex .first then drawTest x poly .first pre t
    else if t.length = drawIndex .middle then drawTest x poly .middle pre t
    else if t.length = drawIndex .last then drawTest x poly .last pre t
    else base pre q t
  else base pre q t
def plan (x : Coordinates) (poly : DrawPoly) (base : Dispatch) :=
  schedule (dispatch (overlay x poly base))
variable {L t pre tail : Log} {l : Layer} {cs : Pairs} {c : Cursor} {root a : Digest}
    {x : Coordinates} {poly : DrawPoly} {base : Dispatch} {P : E2[X]} {j : Fin L.length}
theorem order : drawIndex .first < drawIndex .middle ∧ drawIndex .middle < drawIndex .last := by
  simp only [drawIndex,seedIndex,blockIndex]
  omega
theorem short (c : Cursor) : (request c).size ≤ 40 := by
  rw [request,ByteArray.size_append,
    show (digestBytes c.st).size = 32 from c.st.size_toArray,ByteArray.size_extract]
  omega
theorem overlay_hit (len : t.length = drawIndex l) :
    overlay x poly base pre (request c) t = drawTest x poly l pre t := by
  obtain ⟨f,m⟩ := order
  rw [overlay,ite_eq_left (short c),len]
  cases l
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right (ne_of_gt f),ite_eq_left rfl]
  · rw [ite_eq_right (ne_of_gt (f.trans m)),ite_eq_right (ne_of_gt m),ite_eq_left rfl]
theorem DrawAt.assigned (h : DrawAt L l root cs c t) (clean : ¬FullBad L)
    (log : L = (pre ++ [(request c,a)]) ++ tail) (atRoot : L[j.val].2 = root)
    (fixed : poly l pre t = P) :
    j.val < pre.length ∧ roots l pre (request c) = root ∧
      (plan x poly base).issue pre (request c) =
        (test l pre ((matchedSites l (L.take (j.val+1)) root (x l) cs P).image Fin.val)).run := by
  obtain ⟨before,read⟩ := h.slot.before h.hist clean log atRoot
  have frozen := (root_prefix clean atRoot log before).1
  have issue := (h.hist.issued clean (overlay x poly base) log).2
  refine ⟨before,read,?_⟩
  change (selectTest _ _ _).run = _
  rw [issue,overlay_hit h.len,drawTest,h.slot.rootAt_eq,h.pairs,frozen,fixed]
structure Safe (x : Coordinates) (poly : DrawPoly) (base : Dispatch) (L : Log) : Prop where
  clean : ¬FullBad L
  safe : ¬Late.Bad L
  cap : L.length ≤ logCap
  cost : Opening76Ledger.bindingCost (Opening76Bank.retro roots) L < 1
  consistent : ∀ l, ∀ i : Fin (sites l), ∀ z, (l.point i.val).runLog L = some z → z = (x l i).toNat
  live : (Machine.Future.book (plan x poly base) L).failed = false
theorem DrawAt.bound (h : DrawAt L l root cs c t) (ok : Safe x poly base L)
    (atRoot : L[j.val].2 = root)
    (fixed : ∀ pre a tail, L = (pre ++ [(request c,a)]) ++ tail → poly l pre t = P) :
    Bound l L root cs (x l) P (j.val+1) c := by
  refine discharge ok.clean ok.safe ok.cap ok.cost (ok.consistent l) atRoot ?_
  intro a pre tail log _
  obtain ⟨before,read,issue⟩ := h.assigned (x := x) (base := base) ok.clean log atRoot (fixed _ _ _ log)
  exact ⟨before,read,_,issue,ok.live⟩
end
end Trial.Entry.Opening.Trace.Route
end
