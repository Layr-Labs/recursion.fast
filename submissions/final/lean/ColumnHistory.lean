import ColumnChain
import ColumnInputs
import ColumnLayers

/-! ## Trace -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty View initialSpans frontSpans
  draws four bridge delta Buffered read_one read_many restCount payload on_disk)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

variable {L : Log} {c t : Cursor} {v : Proof}

theorem sample_route {z : FE2} {bits : Nat} {s : Packed674.Sample}
    (h : Success L (sample z bits) c s t) (empty : c.pending = .empty) (o : Nat) :
    Route L v (List.replicate bits (o,0)) c.st t.st ∧ t.pi = c.pi ∧ t.k = c.k ∧ t.pending = .empty := by
  unfold sample at h
  obtain ⟨ws,u,loop,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  refine range_ok loop (fun i a => Route L v (List.replicate i (o,0)) c.st a.st ∧
    a.pi = c.pi ∧ a.k = c.k ∧ a.pending = .empty) ⟨Route.empty,rfl,rfl,empty⟩ ?_
  intro i _ _ a b y ha run
  obtain ⟨d,w,hd,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [ha.2.2.2,ByteArray.append_empty] at mem
  rw [List.replicate_add]
  exact ⟨⟨_,rfl⟩,ha.1.append (Route.blank o mem),ha.2.1,ha.2.2.1,rfl⟩

theorem seed_route {l : Layer} {initial : Digest × Array Packed674.Sample}
    (h : Success L (Packed674.Wire.seed l) c initial t) (o n : Nat)
    (q : Packed674.Wire.seedQuery c = digestBytes c.st ++ piece v (o,n)) :
    Route L v (draws o n 29) c.st t.st ∧ t.pi = c.pi ∧ t.k = c.k+136 ∧
    t.pending = c.pi.extract (c.k+40) (c.k+136) := by
  unfold Packed674.Wire.seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,a,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨_,hm,_,_,hp,hk,he⟩ := group_ok hz
  have mem : (Packed674.Wire.seedQuery c,a.st) ∈ L := by simpa only [Packed674.Wire.seedQuery,Nat.add_assoc] using hm
  rw [q] at mem
  obtain ⟨hw,pw,kw,ew⟩ := sample_route (v := v) hs he (o+n)
  have initialFact : Route L v (List.replicate 29 (o+n,0)) a.st r.st ∧
      r.pi = c.pi ∧ r.k = c.k+40 ∧ r.pending = .empty := by
    refine range_ok loop (fun i b => Route L v (List.replicate (4+5*i) (o+n,0)) a.st b.st ∧
      b.pi = c.pi ∧ b.k = c.k+40 ∧ b.pending = .empty) ⟨hw,pw.trans hp,kw.trans hk,ew⟩ ?_
    intro i _ _ b e y hb run
    obtain ⟨d,p,hd,run⟩ := success_bind run
    obtain ⟨z,q,hq,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨m,rfl⟩ := advance_ok hd
    rw [hb.2.2.2,ByteArray.append_empty] at m
    obtain ⟨hq,pq,kq,eq⟩ := sample_route (v := v) hq rfl (o+n)
    rw [show 4+5*(i+1) = (4+5*i)+5 by omega,List.replicate_add]
    exact ⟨⟨_,rfl⟩,hb.1.append ((Route.blank (o+n) m).append hq),
      pq.trans hb.2.1,kq.trans hb.2.2.1,eq⟩
  refine range_ok fields (fun i b => Route L v (draws o n 29) c.st b.st ∧ b.pi = c.pi ∧
      b.k = c.k+(40+i*16) ∧ b.pending = c.pi.extract (c.k+40) (c.k+(40+i*16)))
    ⟨Route.cons mem initialFact.1,initialFact.2.1,initialFact.2.2.1,by simp [initialFact.2.2.2]⟩ ?_
  intro i _ _ b e y hb run
  obtain ⟨f,p,hf,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  unfold field at hf
  obtain ⟨bytes,q,hq,ret⟩ := success_bind hf
  rw [(pure_ok ret).2,(take_ok hq).2.2.2]
  refine ⟨⟨_,rfl⟩,hb.1,hb.2.1,?_,?_⟩
  · dsimp; rw [hb.2.2.1]; omega
  · dsimp
    rw [(take_ok hq).2.1,hb.2.2.2,hb.2.1,hb.2.2.1,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    congr 1; omega

section
open Lvm6.V
variable {L : Log} {π front v : Proof} {s : NS} {k : NS → OProg Bool} {o b : Nat}
theorem draw_one (front : Proof) (hs : Buffered v s o b) (test upd)
    (run : ((PN front []).draw test upd s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t o 0 ∧ Route L v [(o-b,b)] s.st t.st := by
  simp only [PN] at run
  split at run
  next ok =>
    rw [OProg.runLog] at run
    cases he : L.find? (fun x => decide (x.1 = digestBytes s.st ++ s.buf)) with
    | none => simp [he] at run
    | some x =>
      have hm := List.mem_of_find?_eq_some he
      have eq := List.find?_some he
      simp at eq
      simp only [he,Option.bind_some] at run
      split at run
      next check =>
        refine ⟨_,run,⟨hs.offset,hs.start,hs.bound,Nat.zero_le _,by simp⟩,Route.one ?_⟩
        have hpiece : piece v (o-b,b) = s.buf := by
          simp only [piece,Nat.sub_add_cancel hs.len,hs.buf]
        rw [hpiece,← eq]
        exact hm
      next => cases run
  next => cases run

theorem draw_rest (front : Proof) (hs : Buffered v s o 0) (n : Nat)
    (run : ((PN front []).rep ((PN front []).draw tt keepPs) n s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t o 0 ∧
      Route L v (List.replicate n (o,0)) s.st t.st := by
  induction n generalizing s with
  | zero => exact ⟨_,run,hs,Route.empty⟩
  | succ n ih =>
    let f := (PN front []).draw tt keepPs
    obtain ⟨u,hu,bu,ru⟩ := draw_one (k := fun t => (PN front []).rep f n t k) front hs tt keepPs run
    obtain ⟨t,ht,bt,rt⟩ := ih bu hu
    rw [List.replicate_succ]
    exact ⟨t,ht,bt,ru.append rt⟩

theorem drive_route (h : View π front v) (items : List V.Item) (simple : items.all Front.simple)
    (hs : Buffered v s o b) (run : (driveN front [] items s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Route L v (msgsAux [] items o b) s.st t.st := by
  induction items generalizing s o b with
  | nil => exact ⟨s,run,Route.empty⟩
  | cons i items ih =>
    rw [List.all_cons,Bool.and_eq_true] at simple
    obtain ⟨hi,tail⟩ := simple
    let later := fun t => driveN front [] items t k
    cases i with
    | E n =>
      obtain ⟨u,hu,bu,su⟩ := read_many (k := later) h hs 16 n run
      rw [msgsAux,← su]; exact ih tail bu hu
    | K n =>
      obtain ⟨u,hu,bu,su⟩ := read_many (k := later) h hs 8 n run
      rw [msgsAux,← su]; exact ih tail bu hu
    | G g =>
      obtain ⟨u,hu,bu,su⟩ := read_one (k := fun t => (PN front []).draw (pw g) keepPs t later) h hs 8 run
      obtain ⟨a,ha,ba,ra⟩ := draw_one (k := later) front bu (pw g) keepPs hu
      obtain ⟨t,ht,rt⟩ := ih tail ba ha
      rw [Nat.add_sub_add_right,su] at ra
      rw [msgsAux]
      exact ⟨t,ht,ra.append rt⟩
    | B =>
      obtain ⟨a,ha,ba,ra⟩ := draw_one (k := later) front hs tt keepPs run
      obtain ⟨t,ht,rt⟩ := ih tail ba ha
      rw [msgsAux]
      exact ⟨t,ht,ra.append rt⟩
    | D n =>
      cases n with
      | zero => rw [msgsAux]; exact ih tail hs run
      | succ n =>
        let f := (PN front []).draw tt keepPs
        obtain ⟨a,ha,ba,ra⟩ := draw_one (k := fun t => (PN front []).rep f n t later) front hs tt keepPs run
        obtain ⟨u,hu,bu,ru⟩ := draw_rest (k := later) front ba n ha
        obtain ⟨t,ht,rt⟩ := ih tail bu hu
        rw [msgsAux]
        exact ⟨t,ht,ra.append (ru.append rt)⟩
    | _ => cases hi

theorem front_route (h : View π front v) {u : Packed674.Wire.Cursor} {last : NS}
    (pending : u.pending = π.extract 5840 5936)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) :
    Route L v frontSpans u.st last.st := by
  let k := fun t : NS => OProg.ret (decide (t.st = last.st))
  have run := drive k (by simp [k,OProg.runLog])
  have hs : Buffered v (Front.startState u) 976 96 :=
    ⟨rfl,le_rfl,by change 840 ≤ 6848; decide,by decide,pending.trans (h.seed 5840 5936 (by decide)
      (by decide) (by decide)).symm⟩
  obtain ⟨t,ht,rt⟩ := drive_route h _ Front.simple_schedule hs run
  simp [k,OProg.runLog] at ht
  rw [← ht]
  exact rt

end
structure CursorAt (L : Log) (v π : Proof) (p o b : Nat) (c : Cursor) : Prop where
  state : At L v p c.st
  file : c.pi = π
  pos : c.k = o+b
  pending : c.pending = π.extract o (o+b)

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o b : Nat}

theorem round_trace {price j : Nat} {s : RState} {out : ForInStep RState}
    (h : View π front v) (run : Success L (roundStep price s) c out t)
    (range : s.2.2.2 = [j:4]) (small : j < 4)
    (low : 5936 ≤ o) (high : o+payload j b ≤ 16840)
    (fit : Fits p (draws (o+1048) (payload j b) (1+restCount j))) (a : CursorAt L v π p o b c) :
    ∃ z ab, out = .yield z ∧ z.2.2.2 = [j+1:4] ∧ z.1 = s.1.push ab ∧
      Queried L v p ab ∧ CursorAt L v π (p+2+restCount j) (o+payload j b) (if j < 3 then 16 else 0) t := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold roundStep at run
  simp only [nxt] at run
  obtain ⟨msg,u,hu,run⟩ := success_bind run
  obtain ⟨alpha,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hu
  obtain ⟨_,hm,_,eq,hp,hk,he⟩ := group_ok hw
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [he,ByteArray.append_empty] at mem
  have body : piece v (o+1048,payload j b) =
      (c.pending ++ c.pi.extract c.k (c.k+(10+j)*16)) ++ c.pi.extract (c.k+(10+j)*16) (c.k+(10+j)*16+8) := by
    dsimp only [piece]
    rw [show o+1048+payload j b = o+payload j b+1048 by omega,
      h.disk _ _ low (by omega) high,a.pending,a.file,a.pos,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega),ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    unfold payload; congr 1; omega
  have start := a.state.step fit.head (t := w.st) (by rw [body]; exact hm)
  rw [draws,Nat.add_comm 1,List.replicate_succ] at fit
  have second := start.step fit.tail.head (t := d) (by rw [piece_empty,ByteArray.append_empty]; exact mem)
  have pair : Queried L v p (alpha,readE ⟨d.toArray⟩ 0) :=
    ⟨w.st,d,start.answer,second.answer,eq,rfl⟩
  have pos : w.k = o + payload j b := by
    dsimp only at hk
    unfold payload; rw [hk,a.pos]; omega
  have file : w.pi = π := hp.trans a.file
  split at run
  next lt =>
    obtain ⟨f,x,hx,run⟩ := success_bind run
    obtain ⟨s',e,hs,run⟩ := success_bind run
    obtain ⟨y,q,hy,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨logged,rfl⟩ := advance_ok hx
    dsimp only at logged
    rw [ByteArray.append_empty] at logged
    rw [restCount,ite_eq_left lt,Nat.add_comm 1 (3-j),List.replicate_succ] at fit
    have third := second.step fit.tail.tail.head (t := f)
      (by rw [piece_empty,ByteArray.append_empty]; exact logged)
    obtain ⟨route,pe,ke,empty⟩ := sample_route (v := v) hs rfl (o+1048+payload j b)
    have endAt := route _ fit.tail.tail.tail third
    rw [List.length_replicate] at endAt
    unfold field at hy
    obtain ⟨_,_,read,ret⟩ := success_bind hy
    rw [(pure_ok ret).2,(take_ok read).2.2.2]
    refine ⟨_,_,rfl,rfl,rfl,pair,?_⟩
    rw [restCount,ite_eq_left lt,ite_eq_left lt,show p+2+(1+(3-j)) = p+2+1+(3-j) by omega]
    have ep : e.pi = π := pe.trans file
    have ek : e.k = o+payload j b := ke.trans pos
    refine ⟨endAt,ep,by dsimp; rw [ek],?_⟩
    dsimp only
    rw [empty,ByteArray.empty_append,(take_ok read).2.1,ep,ek]
  next ge =>
    obtain ⟨rfl,rfl⟩ := pure_ok run
    refine ⟨_,_,rfl,rfl,rfl,pair,?_⟩
    rw [restCount,ite_eq_right ge,ite_eq_right ge]
    exact ⟨second,file,pos,by simp⟩
theorem folds_trace {l : Layer} {cs : Array (FE2 × FE2)}
    {ss samples : Array Packed674.Sample} {y goal : FE2}
    (h : View π front v) (run : Success L (folds l samples goal) c (cs,ss,y) t)
    (low : 5936 ≤ o) (high : o+816 ≤ 16840)
    (fit : Fits p (four (o+1048))) (a : CursorAt L v π p o 0 c) :
    Captured L v p cs ∧ CursorAt L v π (p+17) (o+816) 0 t := by
  unfold four at fit
  have fit₀ : Fits p (draws (o+1048) 168 5) := fit.left.left.left
  have fit₁ : Fits (p+6) (draws (o+168+1048) 200 4) := by
    rw [show o+168+1048 = o+1048+168 by omega]; exact fit.left.left.right
  have fit₂ : Fits (p+11) (draws (o+368+1048) 216 3) := by
    rw [show o+368+1048 = o+1048+368 by omega]; exact fit.left.right
  have fit₃ : Fits (p+15) (draws (o+584+1048) 232 1) := by
    rw [show o+584+1048 = o+1048+584 by omega]; exact fit.right
  unfold folds at run
  obtain ⟨out,last,loop,ret⟩ := success_bind run
  change Success L (forIn (prices l) (#[],samples,goal,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨x₀,u,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,p₀,rfl,r₀,e₀,l₀,a₀⟩ := round_trace (j := 0) h h₀ rfl (by decide)
    low (by change o+168 ≤ _; omega) fit₀ a
  change CursorAt L v π (p+6) (o+168) 16 u at a₀
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₁,v₁,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,p₁,rfl,r₁,e₁,l₁,a₁⟩ := round_trace (j := 1) (b := 16) (o := o+168) h h₁ r₀
    (by decide) (by omega) (by change o+168+200 ≤ _; omega) fit₁ a₀
  change CursorAt L v π (p+11) (o+368) 16 v₁ at a₁
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₂,w,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,p₂,rfl,r₂,e₂,l₂,a₂⟩ := round_trace (j := 2) (b := 16) (o := o+368) h h₂ r₁
    (by decide) (by omega) (by change o+368+216 ≤ _; omega) fit₂ a₁
  change CursorAt L v π (p+15) (o+584) 16 w at a₂
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₃,f,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,p₃,rfl,_,e₃,l₃,a₃⟩ := round_trace (j := 3) (b := 16) (o := o+584) h h₃ r₂
    (by decide) (by omega) (by change o+584+232 ≤ _; omega) fit₃ a₂
  dsimp only at loop
  rw [List.forIn_nil] at loop
  have eq : cs = out.1 := congrArg Prod.fst (pure_ok ret).1
  rw [eq,(pure_ok ret).2,(pure_ok loop).1,(pure_ok loop).2,e₃,e₂,e₁,e₀]
  refine ⟨⟨rfl,?_⟩,a₃⟩
  intro j
  fin_cases j
  · exact l₀
  · exact l₁
  · exact l₂
  · exact l₃

end Packed674.Columns14.Transcript

end

/-! ## Bridge -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty View initialSpans frontSpans
  draws four bridge delta Buffered read_one read_many restCount payload on_disk)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}

theorem expand_route (l : Layer) (n : Nat) (a : Digest) (ps : List Nat)
    {out : List Nat} {d : Digest} (h : (l.expand n a ps).runLog L = some (out,d)) (o : Nat) :
    Route L v (List.replicate n (o,0)) a d := by
  induction n generalizing a ps with
  | zero =>
    simp [Layer.expand,OProg.runLog] at h
    rw [h.2]; exact Route.empty
  | succ n ih =>
    rw [Layer.expand] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    rw [List.replicate_succ]
    exact (Route.blank o hb).append (ih b _ hr)

theorem draw_route {l : Layer} {a d : Digest} {ps : List Nat}
    (h : (l.draw a (piece v (o,8))).runLog L = some (some (ps,d))) :
    Route L v (draws o 8 l.extra) a d := by
  unfold Layer.draw at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      exact Route.cons hb (expand_route l _ _ _ he _)
    · cases hr
  · cases h


theorem high_seed {l : Layer} {initial : Digest × Array Packed674.Sample} {u : Cursor}
    {high : ByteArray} (h : View π front v) (low : 5936 ≤ o) (hi : o+200 ≤ 16840)
    (a : CursorAt L v π p o 0 c) (read : Success L (takeBytes 64) c high u)
    (seeded : Success L (Packed674.Wire.seed l) u initial t) :
    Route L v (draws (o+1048) 104 29) c.st t.st ∧ t.pi = π ∧ t.k = o+200 ∧
    t.pending = π.extract (o+104) (o+200) := by
  obtain ⟨_,rfl,_,rfl⟩ := take_ok read
  have empty : c.pending = .empty := by simp [a.pending]
  have q : Packed674.Wire.seedQuery {c with k := c.k+64,pending := c.pending ++ c.pi.extract c.k (c.k+64)} =
      digestBytes c.st ++ piece v (o+1048,104) := by
    rw [on_disk h _ _ low (by omega)]
    simp only [Packed674.Wire.seedQuery,empty,ByteArray.empty_append,a.file,a.pos,Nat.add_zero,
      ByteArray.extract_append_extract,Nat.min_eq_left (show o ≤ o+64 by omega),
      Nat.max_eq_right (show o+64 ≤ o+64+32 by omega)]
    rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
  obtain ⟨route,fp,kp,bp⟩ := seed_route seeded _ _ q
  exact ⟨route,fp.trans a.file,by dsimp only at kp; rw [kp,a.pos],
    by dsimp only at bp; rw [bp,a.file,a.pos]⟩


def extra (l : Layer) := if l = .first then 2 else l.extra

theorem draw_route14 {l : Layer} {a d : Digest} {ps : List Nat}
    (h : (Reader.draw l a (piece v (o,8))).runLog L = some (some (ps,d))) :
    Route L v (draws o 8 (extra l)) a d := by
  cases l
  · simp only [Reader.draw,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at h
    split at h
    · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
      split at hr
      · obtain ⟨r,he,hr⟩ := bind_inv hr
        change some (some r) = some (some (ps,d)) at hr
        cases hr
        exact Route.cons hb (expand_route .first _ _ _ he _)
      · cases hr
    · cases h
  · exact draw_route (l := .middle) h
  · exact draw_route (l := .last) h

theorem counters {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {n : Nat} {out : Array Packed674.Sample}
    (early : (l == .last) = false) (anchor : Anchored L c.st)
    (auth : Success L (Reader.authenticate14 l root cs poly) c (n,out) t) :
    t.pi = c.pi ∧ t.k = c.k+8+Reader.draws l*rowBytes l ∧
    t.pending = c.pi.extract (c.k+8) t.k ∧
    ∃ d ps, (digestBytes c.st ++ c.pending,d) ∈ L ∧
      (Reader.draw l d (c.pi.extract c.k (c.k+8))).runLog L = some (some (ps,t.st)) := by
  cases l
  · obtain ⟨_,file,_,pos,d,ps,_,mem,draw,_,_,pend,_⟩ := Reader.first_auth_run auth anchor
    exact ⟨file,by change t.k = c.k+8+16*256; omega,pend,d,ps,mem,draw⟩
  · obtain ⟨_,file,_,d,ps,_,mem,draw,_⟩ := auth_run (l := .middle) auth anchor
    obtain ⟨pos,pend⟩ := auth_offsets (l := .middle) auth
    exact ⟨file,pos,pend,d,ps,mem,draw⟩
  · contradiction

theorem auth_route {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {r : Cursor} {n : Nat} {out : Array Packed674.Sample} {mix : FE2} {price : Nat}
    (h : View π front v) (lo : 5936 ≤ o) (hi : o+208+Reader.draws l*rowBytes l+8 ≤ 16840)
    (early : (l == .last) = false) (anchor : Anchored L c.st)
    (file : c.pi = π) (pos : c.k = o+200) (pending : c.pending = π.extract (o+104) (o+200))
    (auth : Success L (Reader.authenticate14 l root cs poly) c (n,out) r)
    (grouped : Success L (Packed674.Wire.group price) r mix t) :
    Route L v ([(o+1048+104,96)] ++ draws (o+1048+200) 8 (extra l) ++
      [(o+1048+208,Reader.draws l*rowBytes l+8)]) c.st t.st ∧
      Route L v ([(o+1048+104,96)] ++ draws (o+1048+200) 8 (extra l)) c.st r.st ∧
      t.pi = π ∧ t.k = o+208+Reader.draws l*rowBytes l+8 ∧ t.pending = .empty := by
  obtain ⟨pr,kr,br,d,ps,mem,draw⟩ := counters early anchor auth
  obtain ⟨_,mg,_,_,pt,kt,bt⟩ := group_ok grouped
  have head : Route L v [(o+1048+104,96)] c.st d := by
    apply Route.one
    rw [show o+1048+104 = o+104+1048 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [pending] at mem
    exact mem
  have mid : Route L v (draws (o+1048+200) 8 (extra l)) d r.st := by
    apply draw_route14 (ps := ps)
    rw [show o+1048+200 = o+200+1048 by omega,on_disk h _ _ (by omega) (by omega)]
    rwa [file,pos] at draw
  have tail : Route L v [(o+1048+208,Reader.draws l*rowBytes l+8)] r.st t.st := by
    apply Route.one
    rw [show o+1048+208 = o+208+1048 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [br,pr,file,kr,pos] at mg
    rw [ByteArray.extract_append_extract,Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)] at mg
    rwa [show o+208+(Reader.draws l*rowBytes l+8) = o+200+8+Reader.draws l*rowBytes l+8 by omega]
  exact ⟨(head.append mid).append tail,head.append mid,pt.trans (pr.trans file),by rw [kt,kr,pos],bt⟩


end Packed674.Columns14.Transcript

end

/-! ## History -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty View initialSpans frontSpans
  draws four bridge delta Buffered read_one read_many restCount payload on_disk)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

open BEEP
variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}

def between (k : Fin 3) (o : Nat) :=
  bridge (o+816+1048) (extra (tree k)) (Reader.draws (tree k)*rowBytes (tree k))

structure Milestones (L : Log) (v π : Proof) (p o : Nat) (k : Fin 3) (z : Packed674.Wire.State)
    (e : Early) : Prop where
  seed : ∃ w, Success L (Packed674.Wire.seed (if tree k == .first then .middle else .last)) w z.1 e.request.cursor ∧
    CursorAt L v π (p+17) (o+816) 64 w
  beforeDraw : At L v (p+47) e.request.cursor.st
  draw : At L v (p+48) e.request.state
  group : At L v (p+49+(extra (tree k))) e.groupStart.st

theorem early_trace {k : Fin 3} {s z : Reader.PartialOpening} {i j : Cursor} {next : Fin 3} {e : Early}
    (h : View π front v) (run : Reader.EarlyAt L k next s z i j c t e)
    (step : (if tree k == .first then Layer.middle else .last) = tree next)
    (lo : 5936 ≤ o) (hi : o+816+208+Reader.draws (tree k)*rowBytes (tree k)+8 ≤ 16840)
    (early : (tree k == .last) = false) (anchor : Anchored L c.st)
    (fit : Fits p (four (o+1048))) (link : Fits (p+17) (between k o))
    (a : CursorAt L v π p o 0 c) :
    Captured L v p e.block.challenges ∧ Milestones L v π p o k (Reader.state z) e ∧ Anchored L t.st ∧
    CursorAt L v π (p+17+(between k o).length) (o+816+208+Reader.draws (tree k)*rowBytes (tree k)+8) 0 t := by
  obtain ⟨u,w,fold,read,seeded⟩ := run.link
  have seeded := seeded.source.1
  rw [← step] at seeded
  obtain ⟨pairs,au⟩ := folds_trace h fold.run lo (by omega) fit a
  obtain ⟨seed,fp,kp,bp⟩ := high_seed h (by omega) (by omega) au read seeded
  have aw : Anchored L w.st := by rw [(take_ok read).2.2.2]; exact (folds_run fold.run anchor).1
  obtain ⟨n,auth⟩ := run.auth.run
  obtain ⟨route,before,ft,kt,bt⟩ := auth_route (o := o+816) h (by omega) hi early (seed_run seeded aw).1
    fp kp bp auth run.group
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
    rw [show o+816+1048+104 = o+816+104+1048 by omega,on_disk h _ _ (by omega) (by omega)]
    exact mem
  · have rem := link.right
    rw [← List.append_assoc] at rem
    have result := before _ rem.left beforeDraw
    simp only [List.length_append,List.length_cons,List.length_nil,draws,List.length_replicate] at result
    rwa [show p+49+(extra (tree k)) = p+47+(0+1+((extra (tree k))+1)) by omega]

structure ScheduleFit : Prop where
  header : span 1 = (0,840)
  seed : Fits 2 (draws 840 40 29)
  front : Fits 32 frontSpans
  mix : span 203 = (6984,56)
  first : Fits 204 (four 7040)
  left : Fits 221 (between 0 5992)
  middle : Fits 256 (four 12168)
  right : Fits 273 (between 1 11120)
  last : Fits 308 (four 16016)

theorem schedule_fit : ScheduleFit := by
  have f := fits_all
  unfold schedule at f
  have initialFact : Fits 0 initialSpans := f.left.left.left.left.left.left.left
  have body : Fits 32 frontSpans := f.left.left.left.left.left.left.right
  have a : Fits ((initialSpans ++ frontSpans).length+0) [(6984,56)] := by
    simpa only [Nat.zero_add,Nat.add_zero] using f.left.left.left.left.left.right
  have i : initialSpans.length = 32 := rfl
  have x := Machine.Chain.lengths.1
  have b := f.left.left.left.left.right
  have d := f.left.left.left.right
  have e := f.left.left.right
  have g := f.left.right
  have k := f.right
  simp only [List.length_append,i,x,Nat.zero_add,Nat.add_zero] at a b d e g k
  exact ⟨initialFact.tail.head,initialFact.tail.tail,body,a.head,b,d,e,g,k⟩

theorem starting {st d : Digest} {u : Cursor} {last : V.NS}
    {initial : Digest × Array Packed674.Sample} {e : Execution} {goal : FE2} {eq : Equation}
    (h : View π front v) (uniq : (L.map Prod.fst).Nodup) (first : (V.q0Q,d) ∈ L)
    (second : (digestBytes d ++ front.extract 0 840,st) ∈ L)
    (seeded : Success L (Packed674.Wire.seed .first) {pi := π,st,k := Front.packedSize,path := Front.packedSize+13768} initial u)
    (drive : ∀ k : V.NS → OProg Bool, (k last).runLog L = some true →
      (V.driveN front [] Front.schedule (Front.startState u) k).runLog L = some true)
    (empty : last.buf.isEmpty = true) (anchor : Anchored L last.st)
    (run : Reader.Run L {pi := π,st,k := Front.packedSize,path := Front.packedSize+13768} u {u with st := last.st,pending := last.buf} goal initial eq e) :
    At L v 203 last.st ∧ Anchored L e.v.st ∧ CursorAt L v π 204 5992 0 e.v := by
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
  change u.k = 5936 at kp
  change u.pi = π at fp
  have frontRoute := front_route h bp drive
  have entered := frontRoute _ sf.front (seed _ sf.seed beginAt)
  rw [Machine.Chain.lengths.1] at entered
  change At L v 203 last.st at entered
  obtain ⟨_,content,_,hu⟩ := take_ok run.answers
  obtain ⟨_,mem,_,_,file,pos,buf⟩ := group_ok run.mix
  have noBuf : last.buf = .empty := by simpa [ByteArray.isEmpty] using empty
  have query : (digestBytes last.st ++ piece v (6984,56),e.v.st) ∈ L := by
    rw [hu,content] at mem
    simp only [noBuf,ByteArray.empty_append,kp,fp,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 5936 ≤ 5936+48),
      Nat.max_eq_right (by decide : 5936+48 ≤ 5936+48+8)] at mem
    rw [show piece v (6984,56) = π.extract 5936 5992 from
      on_disk h 5936 56 (by decide) (by decide)]
    exact mem
  refine ⟨entered,⟨_,anchor.extend _,query⟩,entered.step sf.mix query,?_,?_,by simp [buf]⟩
  · rw [file,hu]; exact fp
  · rw [pos,hu]; change u.k+48+8 = _; rw [kp]

structure HistoryAt (L : Log) (v π : Proof) (e : Execution) : Prop where
  first : CursorAt L v π 204 5992 0 e.v
  left : Milestones L v π 204 5992 0 e.a e.first
  middle : CursorAt L v π 256 11120 0 e.i
  right : Milestones L v π 256 11120 1 e.b e.middle
  last : CursorAt L v π 308 14968 0 e.j
  cs₀ : Captured L v 204 e.first.block.challenges
  cs₁ : Captured L v 256 e.middle.block.challenges
  cs₂ : Captured L v 308 e.last.challenges

theorem history {e : Execution} {goal : FE2} {initial : Digest × Array Packed674.Sample} {eq : Equation}
    (h : View π front v) {i j : Cursor} (run : Reader.Run L i j c goal initial eq e)
    (anchor : Anchored L e.v.st) (a : CursorAt L v π 204 5992 0 e.v) :
    HistoryAt L v π e := by
  have sf := schedule_fit
  obtain ⟨x,y,m,n,ex,ey,first,middle,last⟩ := run.stages
  obtain ⟨l₀,b₀,h₁,a₁⟩ := early_trace h first rfl (by decide) (by decide) (by decide)
    anchor sf.first sf.left a
  change CursorAt L v π 256 11120 0 e.i at a₁
  obtain ⟨l₁,b₁,_,a₂⟩ := early_trace h middle rfl (by decide) (by decide) (by decide)
    h₁ sf.middle sf.right a₁
  change CursorAt L v π 308 14968 0 e.j at a₂
  obtain ⟨_,_,_,fold,_⟩ := last.fold
  exact ⟨a,by rw [ex]; exact b₀,a₁,by rw [ey]; exact b₁,a₂,l₀,l₁,(folds_trace h fold.run (by decide) (by decide) sf.last a₂).1⟩

theorem HistoryAt.captured {e : Execution} {pi : Proof} (h : HistoryAt L v π e)
    (same : target (Extractor.virtual14 pi) = target v) : Input.Captured pi L e := by
  intro k
  unfold Captured Queried
  rw [same]
  fin_cases k
  · exact h.cs₀
  · exact h.cs₁
  · exact h.cs₂

end Packed674.Columns14.Transcript

end

/-! ## Executed -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

open Lvm6.V in
/-- A single execution accounts for the public check and all six input slices. -/
def Executed (L : Log) (vk c : Digest) (pi : Proof) : Prop :=
  shortFrontBytes + 16 ≤ pi.size ∧ Input.HighGuards pi ∧
  ∃ logical front a st u initial, ∃ last : NS, ∃ r : Compact.Result, ∃ eq e,
    Input.restore pi = some logical ∧ Front.expand pi = some front ∧
    front.size = Front.logicalSize ∧
    hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (front.extract 0 840) = true ∧
    (q0Q,a) ∈ L ∧ (digestBytes a ++ front.extract 0 840,st) ∈ L ∧
    Packed674.Wire.Anchored L st ∧
    Packed674.Wire.Success L (Packed674.Wire.seed .first)
      {pi := logical,st,k := Front.packedSize,path := Front.packedSize+13768} initial u ∧
    Machine.Chain.View logical front (Machine.Chain.virtual logical front) ∧
    Transcript.target (Extractor.virtual14 pi) = Transcript.target (Machine.Chain.virtual logical front) ∧
    let x := hdrView P17B (hdrBytesB front)
    Packed674.Wire.Anchored L last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
    last.off = front.size ∧ last.buf.isEmpty = true ∧ liveOk = true ∧
    Compact.capture Compact.eval x front last.acc.reverse = some (r,[]) ∧
    Reader.Run L {pi := logical,st,k := Front.packedSize,path := Front.packedSize+13768}
      u {u with st := last.st,pending := last.buf} (r.outputs x).1 initial eq e ∧
    Reader.Bytes pi initial e ∧
    Transcript.At L (Machine.Chain.virtual logical front) 203 last.st ∧
    Transcript.HistoryAt L (Machine.Chain.virtual logical front) logical e ∧
    Input.Captured pi L e ∧
    eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
    project14 (r.claim x) eq = eq.required

attribute [local irreducible] Compact.eval liveOk Front.expand Input.restore Reader.opening14 Compact.capture Front.schedule P17B Lvm6.V.driveN Packed674.Wire.seed Reader.OpeningTrace project14 fastCheck
theorem Receipt.executed {L : Log} {vk c : Digest} {pi : Proof}
    (h : Receipt L vk c pi) (clean : ¬FullBad L) : Executed L vk c pi := by
  obtain ⟨len,guards,logical,front,a,st,u,initial,last,r,eq,t,restore,expand,size,hdr,q₀,q₁,
    anchor,seeded,same,al,walk,off,empty,live,capture,trace,check⟩ := h
  let i : Packed674.Wire.Cursor := {pi := logical,st,k := Front.packedSize,path := Front.packedSize+13768}
  let l := {u with st := last.st,pending := last.buf}
  have first : BEEP.Seeded L 0 initial i u := ⟨seeded,anchor⟩
  obtain ⟨_,pu,ku,_⟩ := Packed674.Wire.seed_run seeded anchor
  obtain ⟨e,run,_⟩ := Reader.execution (c := l) first al trace
  have layout := run.layout restore first rfl rfl al pu ku
  have room := (Input.restore_spec restore).2.1.2
  have view := Machine.Chain.virtual_view (π := logical) (front := front) (by omega) size
  have unique : (L.map Prod.fst).Nodup := Classical.byContradiction fun hn => clean (.inl hn)
  obtain ⟨mix,hv,atStart⟩ := Transcript.starting view unique q₀ q₁ seeded walk empty al run
  have replay := Transcript.history view run hv atStart
  have sameTarget := Transcript.target_eq same
  exact ⟨len,guards,logical,front,a,st,u,initial,last,r,eq,e,restore,expand,size,hdr,q₀,q₁,
    anchor,seeded,view,sameTarget,
    al,walk,off,empty,live,capture,run,layout,mix,replay,replay.captured sameTarget,check⟩

end Packed674.Columns14

end
