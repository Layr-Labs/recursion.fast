import PrivateHistory
import PrivateReplay

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty initialSpans
  draws four bridge delta restCount payload)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}
def extra (l : Layer) := if l == .last then 1 else 2
section
variable {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}
theorem rows_offsets {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (Trial.trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t))
    (le : start ≤ c.k)
    (buf : c.pending = if l == .last then ByteArray.empty else c.pi.extract start c.k) :
    (c.k ≤ c.pi.size → t.k ≤ c.pi.size) ∧ t.k = c.k + ps.length * rowBytes l ∧
      t.pending = if l == .last then ByteArray.empty else c.pi.extract start t.k := by
  induction ps generalizing live rows c with
  | nil =>
    rw [Trial.trialOpenRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2]
      exact ⟨id,by simp,buf⟩
  | cons p ps ih =>
    rw [Trial.trialOpenRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          obtain ⟨hk,sz,pending⟩ := readRow_offsets (Trial.read_trial_row hrow)
          have step : c.k ≤ cur.k := by omega
          have pi := (readRow_state (Trial.read_trial_row hrow)).2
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

end
theorem on_disk (h : View π front v) (a n : Nat) (lo : 4000 ≤ a) (hi : a+n ≤ 14392) :
    piece v (a+688,n) = π.extract a (a+n) := by
  dsimp only [piece]
  rw [show a+688+n = a+n+688 by omega,h.disk _ _ lo (by omega) hi]

theorem high_seed {l : Layer} {initial : Digest × Array Packed674.Sample} {u : Cursor}
    {high : ByteArray} (h : View π front v) (low : 4000 ≤ o) (hi : o+200 ≤ 14392)
    (a : CursorAt L v π p o 0 c) (read : Success L (takeBytes 64) c high u)
    (seeded : Success L (Trial.trialSeed l) u initial t) :
    Route L v (draws (o+688) 104 29) c.st t.st ∧ t.pi = π ∧ t.k = o+200 ∧
    t.pending = π.extract (o+104) (o+200) := by
  obtain ⟨_,rfl,_,rfl⟩ := take_ok read
  have empty : c.pending = .empty := by simp [a.pending]
  have q : Packed674.Wire.seedQuery {c with k := c.k+64,pending := c.pending ++ c.pi.extract c.k (c.k+64)} =
      digestBytes c.st ++ piece v (o+688,104) := by
    rw [on_disk h _ _ low (by omega)]
    simp only [Packed674.Wire.seedQuery,empty,ByteArray.empty_append,a.file,a.pos,Nat.add_zero,
      ByteArray.extract_append_extract,Nat.min_eq_left (show o ≤ o+64 by omega),
      Nat.max_eq_right (show o+64 ≤ o+64+32 by omega)]
    rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
  obtain ⟨route,fp,kp,bp⟩ := seed_route seeded _ _ q
  exact ⟨route,fp.trans a.file,by dsimp only at kp; rw [kp,a.pos],
    by dsimp only at bp; rw [bp,a.file,a.pos]⟩


theorem counters {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {n : Nat} {out : Array Packed674.Sample}
    (early : (l == .last) = false) (_anchor : Anchored L c.st)
    (auth : ∃ d, (digestBytes c.st ++ c.pending,d) ∈ L ∧ Success L (Trial.trialRows l root cs poly) {c with st := d,pending := .empty} (n,out) t) :
    t.pi = c.pi ∧ t.k = c.k+8+Trial.queries l*rowBytes l ∧
    t.pending = c.pi.extract (c.k+8) t.k ∧
    ∃ d ps, (digestBytes c.st ++ c.pending,d) ∈ L ∧
      (Trial.trialDraw l d (c.pi.extract c.k (c.k+8))).runLog L = some (some (ps,t.st)) := by

  obtain ⟨d,mem,run⟩ := auth
  obtain ⟨nonce,u,ps,last,read,draw,len,opened⟩ := Internal.rows_trace run
  obtain ⟨_,rfl,_,rfl⟩ := Trial.take_raw read
  obtain ⟨st,file,_⟩ := Trial.rows_state opened
  obtain ⟨_,pos,pend⟩ := rows_offsets opened (Nat.le_refl _) (by simp [early])
  rw [len] at pos
  simp only [early,Bool.false_eq_true,↓reduceIte] at pend
  exact ⟨file,pos,pend,d,ps,mem,by rw [st]; exact draw⟩

theorem auth_route {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {r : Cursor} {n : Nat} {out : Array Packed674.Sample} {mix : FE2} {price : Nat}
    (h : View π front v) (lo : 4000 ≤ o) (hi : o+208+Trial.queries l*rowBytes l+8 ≤ 14392)
    (early : (l == .last) = false) (anchor : Anchored L c.st)
    (file : c.pi = π) (pos : c.k = o+200) (pending : c.pending = π.extract (o+104) (o+200))
    (auth : ∃ d, (digestBytes c.st ++ c.pending,d) ∈ L ∧ Success L (Trial.trialRows l root cs poly) {c with st := d,pending := .empty} (n,out) r)
    (grouped : Success L (Packed674.Wire.group price) r mix t) :
    Route L v ([(o+688+104,96)] ++ draws (o+688+200) 8 (extra l) ++
      [(o+688+208,Trial.queries l*rowBytes l+8)]) c.st t.st ∧
      Route L v ([(o+688+104,96)] ++ draws (o+688+200) 8 (extra l)) c.st r.st ∧
      t.pi = π ∧ t.k = o+208+Trial.queries l*rowBytes l+8 ∧ t.pending = .empty := by
  obtain ⟨pr,kr,br,d,ps,mem,draw⟩ := counters early anchor auth
  obtain ⟨_,mg,_,_,pt,kt,bt⟩ := group_ok grouped
  have head : Route L v [(o+688+104,96)] c.st d := by
    apply Route.one
    rw [show o+688+104 = o+104+688 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [pending] at mem
    exact mem
  have mid : Route L v (draws (o+688+200) 8 (extra l)) d r.st := by
    apply draw_route (ps := ps)
    rw [show o+688+200 = o+200+688 by omega,on_disk h _ _ (by omega) (by omega)]
    rwa [file,pos] at draw
  have tail : Route L v [(o+688+208,Trial.queries l*rowBytes l+8)] r.st t.st := by
    apply Route.one
    rw [show o+688+208 = o+208+688 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [br,pr,file,kr,pos] at mg
    rw [ByteArray.extract_append_extract,Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)] at mg
    rwa [show o+208+(Trial.queries l*rowBytes l+8) = o+200+8+Trial.queries l*rowBytes l+8 by omega]
  exact ⟨(head.append mid).append tail,head.append mid,pt.trans (pr.trans file),by rw [kt,kr,pos],bt⟩


end Packed674.Columns14.SharedChain
end
/-! ## History -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty initialSpans
  draws four bridge delta restCount payload)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

open BEEP
variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}

def between (k : Fin 3) (o : Nat) :=
  bridge (o+816+688) (extra (tree k)) (Trial.queries (tree k)*rowBytes (tree k))

structure Milestones (L : Log) (v π : Proof) (p o : Nat) (k : Fin 3) (z : Packed674.Wire.State)
    (e : Early) : Prop where
  seed : ∃ w, Success L (Trial.trialSeed (if tree k == .first then .middle else .last)) w z.1 e.request.cursor ∧
    CursorAt L v π (p+17) (o+816) 64 w
  beforeDraw : At L v (p+47) e.request.cursor.st
  draw : At L v (p+48) e.request.state
  group : At L v (p+49+(extra (tree k))) e.groupStart.st

theorem early_trace {k : Fin 3} {s z : Reader.PartialOpening} {i j : Cursor} {next : Fin 3} {e : Early}
    (h : View π front v) (run : Trial.EarlyAt L k next s z i j c t e)
    (step : (if tree k == .first then Layer.middle else .last) = tree next)
    (lo : 4000 ≤ o) (hi : o+816+208+Trial.queries (tree k)*rowBytes (tree k)+8 ≤ 14392)
    (early : (tree k == .last) = false) (anchor : Anchored L c.st)
    (fit : Fits p (four (o+688))) (link : Fits (p+17) (between k o))
    (a : CursorAt L v π p o 0 c) :
    Captured L v p e.block.challenges ∧ Milestones L v π p o k (Reader.state z) e ∧ Anchored L t.st ∧
    CursorAt L v π (p+17+(between k o).length) (o+816+208+Trial.queries (tree k)*rowBytes (tree k)+8) 0 t := by
  obtain ⟨u,w,fold,read,seeded⟩ := run.link
  have seeded := seeded.source.1
  rw [← step] at seeded
  obtain ⟨pairs,au⟩ := folds_trace h fold.run lo (by omega) fit a
  obtain ⟨seed,fp,kp,bp⟩ := high_seed h (by omega) (by omega) au read seeded
  have aw : Anchored L w.st := by rw [(take_ok read).2.2.2]; exact (BEEP.TrialProof.folds_run fold.run anchor).1
  obtain ⟨n,auth⟩ := run.auth.run
  obtain ⟨route,before,ft,kt,bt⟩ := auth_route (o := o+816) h (by omega) hi early (BEEP.TrialProof.seed_run seeded aw).1
    fp kp bp ⟨_,run.auth.mem,auth⟩ run.group
  have both : Route L v (between k o) u.st t.st := by
    unfold between bridge
    rw [List.append_assoc,List.append_assoc]
    rw [List.append_assoc] at route
    exact seed.append route
  refine ⟨pairs,?_,⟨_,run.auth.finish.extend _,(group_ok run.group).2.1⟩,both _ link au.state,ft,kt,by simp [bt]⟩
  unfold between bridge at link
  rw [List.append_assoc,List.append_assoc] at link
  have beforeDraw : At L v (p+47) e.request.cursor.st := seed _ link.left au.state
  refine ⟨⟨w,seeded,?_⟩,beforeDraw,?_,?_⟩
  · have empty : u.pending = .empty := by simp [au.pending]
    rw [(take_ok read).2.2.2]
    exact ⟨au.state,au.file,by dsimp only; rw [au.pos],by
      dsimp only; rw [empty,ByteArray.empty_append,(take_ok read).2.1,au.pos,au.file]⟩
  · refine beforeDraw.step link.right.head ?_
    have mem := run.auth.mem
    rw [bp] at mem
    rw [show o+816+688+104 = o+816+104+688 by omega,on_disk h _ _ (by omega) (by omega)]
    exact mem
  · have rem := link.right
    rw [← List.append_assoc] at rem
    have result := before _ rem.left beforeDraw
    simp only [List.length_append,List.length_cons,List.length_nil,draws,List.length_replicate] at result
    rwa [show p+49+(extra (tree k)) = p+47+(0+1+((extra (tree k))+1)) by omega]

def privateInitial : List Span := [(0,0),(0,56)] ++ draws 120 40 29

structure ScheduleFit : Prop where
  header : span 1 = (0,56)
  seed : Fits 2 (draws 120 40 29)
  front : Fits 32 privateSpans
  mix : span 152 = (4688,56)
  first : Fits 153 (four 4744)
  left : Fits 170 (between 0 4056)
  middle : Fits 205 (four 9104)
  right : Fits 222 (between 1 8416)
  last : Fits 257 (four 13208)

theorem schedule_fit : ScheduleFit := by
  have f := fits_all
  unfold schedule at f
  have initialFact : Fits 0 privateInitial := f.left.left.left.left.left.left.left
  have body : Fits 32 privateSpans := f.left.left.left.left.left.left.right
  have a : Fits ((privateInitial ++ privateSpans).length+0) [(4688,56)] := by
    simpa only [Nat.zero_add,Nat.add_zero] using! f.left.left.left.left.left.right
  have i : privateInitial.length = 32 := rfl
  have x := privateLength
  have b := f.left.left.left.left.right
  have d := f.left.left.left.right
  have e := f.left.left.right
  have g := f.left.right
  have k := f.right
  simp only [List.length_append,i,x,Nat.zero_add,Nat.add_zero] at a b d e g k
  exact ⟨initialFact.tail.head,initialFact.tail.tail,body,a.head,b,d,e,g,k⟩

theorem starting {token : ByteArray} {st d : Digest} {u : Cursor} {last : V.NS}
    {initial : Digest × Array Packed674.Sample} {e : Execution} {goal : FE2} {eq : Equation}
    (h : View π front v) (uniq : (L.map Prod.fst).Nodup) (first : (V.q0Q,d) ∈ L)
    (second : (digestBytes d ++ (front.extract 0 120).extract 0 56,st) ∈ L)
    (seeded : Success L (Trial.trialSeed .first) {pi := π,st,k := Internal.packedSize,path := Internal.packedSize+13256} initial u)
    (drive : ∀ k : V.NS → OProg Bool, (k last).runLog L = some true →
      (V.driveN front [] Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true)
    (empty : last.buf.isEmpty = true) (anchor : Anchored L last.st)
    (run : Trial.Run token L {pi := π,st,k := Internal.packedSize,path := Internal.packedSize+13256} u {u with st := last.st,pending := last.buf} goal initial eq e) :
    At L v 152 last.st ∧ Anchored L e.v.st ∧ CursorAt L v π 153 4056 0 e.v := by
  have sf := schedule_fit
  have beginAt := at_header (v := v) uniq first (st := st) (by
    change (digestBytes d ++ v.extract 0 56,st) ∈ L
    rwa [h.header]) sf.header
  have q : Packed674.Wire.seedQuery {pi := π,st,k := Internal.packedSize,path := Internal.packedSize+13256} =
      digestBytes st ++ piece v (120,40) := by
    simp only [Packed674.Wire.seedQuery,Internal.packedSize,ByteArray.empty_append,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 3864 ≤ 3864+32),Nat.max_eq_right (by decide : 3864+32 ≤ 3864+40)]
    exact congrArg (digestBytes st ++ ·) (h.seed 3864 3904 (by decide) (by decide) (by decide)).symm
  obtain ⟨seed,fp,kp,bp⟩ := seed_route seeded _ _ q
  change u.k = 4000 at kp
  change u.pi = π at fp
  have frontRoute := front_route h bp drive
  have entered := frontRoute _ sf.front (seed _ sf.seed beginAt)
  rw [privateLength] at entered
  change At L v 152 last.st at entered
  obtain ⟨_,content,_,hu⟩ := take_ok run.answers
  obtain ⟨_,mem,_,_,file,pos,buf⟩ := group_ok run.mix
  have noBuf : last.buf = .empty := by simpa [ByteArray.isEmpty] using empty
  have query : (digestBytes last.st ++ piece v (4688,56),e.v.st) ∈ L := by
    rw [hu,content] at mem
    simp only [noBuf,ByteArray.empty_append,kp,fp,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 4000 ≤ 4000+48),
      Nat.max_eq_right (by decide : 4000+48 ≤ 4000+48+8)] at mem
    rw [show piece v (4688,56) = π.extract 4000 4056 from
      on_disk h 4000 56 (by decide) (by decide)]
    exact mem
  refine ⟨entered,⟨_,anchor.extend _,query⟩,entered.step sf.mix query,?_,?_,by simp [buf]⟩
  · rw [file,hu]; exact fp
  · rw [pos,hu]; change u.k+48+8 = _; rw [kp]

structure HistoryAt (L : Log) (v π : Proof) (e : Execution) : Prop where
  first : CursorAt L v π 153 4056 0 e.v
  left : Milestones L v π 153 4056 0 e.a e.first
  middle : CursorAt L v π 205 8416 0 e.i
  right : Milestones L v π 205 8416 1 e.b e.middle
  last : CursorAt L v π 257 12520 0 e.j
  cs₀ : Captured L v 153 e.first.block.challenges
  cs₁ : Captured L v 205 e.middle.block.challenges
  cs₂ : Captured L v 257 e.last.challenges

theorem history {token : ByteArray} {e : Execution} {goal : FE2} {initial : Digest × Array Packed674.Sample} {eq : Equation}
    (h : View π front v) {i j : Cursor} (run : Trial.Run token L i j c goal initial eq e)
    (anchor : Anchored L e.v.st) (a : CursorAt L v π 153 4056 0 e.v) :
    HistoryAt L v π e := by
  have sf := schedule_fit
  obtain ⟨x,y,m,n,ex,ey,first,middle,last⟩ := run.stages
  obtain ⟨l₀,b₀,h₁,a₁⟩ := early_trace h first rfl (by decide) (by decide) (by decide)
    anchor sf.first sf.left a
  change CursorAt L v π 205 8416 0 e.i at a₁
  obtain ⟨l₁,b₁,_,a₂⟩ := early_trace h middle rfl (by decide) (by decide) (by decide)
    h₁ sf.middle sf.right a₁
  change CursorAt L v π 257 12520 0 e.j at a₂
  obtain ⟨_,_,_,_,_,fold,_⟩ := last.fold
  exact ⟨a,by rw [ex]; exact b₀,a₁,by rw [ey]; exact b₁,a₂,l₀,l₁,(folds_trace h fold.run (by decide) (by decide) sf.last a₂).1⟩

theorem HistoryAt.captured {stmt : Digest} {e : Execution} {pi : Proof} (h : HistoryAt L v π e)
    (same : target (PrivateEntry.replayPrefix stmt pi) = target v) : ∀ k, Captured L (PrivateEntry.replayPrefix stmt pi) (startAt k) (Input.blocks e k) := by
  intro k
  unfold Captured Queried
  rw [same]
  fin_cases k
  · exact h.cs₀
  · exact h.cs₁
  · exact h.cs₂

end Packed674.Columns14.SharedChain
end
