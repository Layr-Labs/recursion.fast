import PrivateStage
section ScopePrivateView

-- Live spans of the single-digest replay, adapted from SharedHistory.
section ScopePackedExtChainView

namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

structure View (π front v : Proof) : Prop where
  hp : 15592 ≤ π.size
  hf : front.size = 4552
  header : v.extract 0 56 = (front.extract 0 120).extract 0 56
  seed : ∀ a b, 3864 ≤ a → a ≤ b → b ≤ 4000 →
    v.extract (a-3744) (b-3744) = π.extract a b
  body : ∀ a b, 120 ≤ a → a ≤ b → b ≤ 4552 →
    v.extract (a+136) (b+136) = front.extract a b
  disk : ∀ a b, 4000 ≤ a → a ≤ b → b ≤ 14904 →
    v.extract (a+688) (b+688) = π.extract a b

theorem extract_inside (π : Proof) (a b x y : Nat) (h1 : a ≤ x) (h2 : x ≤ y) (h3 : y ≤ b)
    (_h4 : b ≤ π.size) : (π.extract a b).extract (x-a) (y-a) = π.extract x y := by
  rw [ByteArray.extract_extract,Nat.add_sub_of_le h1,Nat.add_sub_of_le (h1.trans h2),Nat.min_eq_left h3]

theorem virtualPrefix_size {π front : Proof} (hp : 14904 ≤ π.size) (hf : front.size = 4552) :
    (PrivateEntry.logicalPrefix π front).size = 15592 := by
  simp only [PrivateEntry.logicalPrefix,ByteArray.size_append,ByteArray.size_extract]
  change _ + 64 + _ + _ + _ = _
  omega

theorem virtual_view {π front : Proof} (hp : 15592 ≤ π.size) (hf : front.size = 4552) :
    View π front (PrivateEntry.logicalPrefix π front) := by
  let a := front.extract 0 56 ++ ByteArray.mk (Array.replicate 64 0)
  let b := π.extract 3864 4000
  let c := front.extract 120 4552
  let d := π.extract 4000 14904
  have ha : a.size = 120 := by
    unfold a; rw [ByteArray.size_append,ByteArray.size_extract]; change _ + 64 = _; omega
  have hb : (a ++ b).size = 256 := by unfold b; rw [ByteArray.size_append,ha,ByteArray.size_extract]; omega
  have hc : (a ++ b ++ c).size = 4688 := by unfold c; rw [ByteArray.size_append,hb,ByteArray.size_extract]; omega
  change View π front (a ++ b ++ c ++ d)
  refine ⟨hp,hf,?_,?_,?_,?_⟩
  · rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega)]
    have n : (front.extract 0 56).size = 56 := by rw [ByteArray.size_extract]; omega
    unfold a
    rw [ByteArray.extract_append_left_exact _ _ _ _ n.ge,ByteArray.extract_extract,ByteArray.extract_extract]
    rfl
  · intro x y lo xy hi
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),ha,
      show x-3744-120 = x-3864 by omega,show y-3744-120 = y-3864 by omega]
    exact extract_inside π _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),hb,
      show x+136-256 = x-120 by omega,show y+136-256 = y-120 by omega]
    exact extract_inside front _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [ByteArray.extract_append_right_exact _ _ _ _ (by omega),hc,
      show x+688-4688 = x-4000 by omega,show y+688-4688 = y-4000 by omega]
    exact extract_inside π _ _ _ _ lo xy hi (by omega)

end Packed674.Columns14.SharedChain

end ScopePackedExtChainView
end ScopePrivateView

section ScopePrivateHistory

section ScopePackedExtChainFront

namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {L : Log} {π front v : Proof} {s : NS} {k : NS → OProg Bool} {o b : Nat}

structure Buffered (v : Proof) (s : NS) (o b : Nat) : Prop where
  offset : o = s.off+136
  start : 120 ≤ s.off
  bound : s.off ≤ 4552
  len : b ≤ o
  buf : s.buf = v.extract (o-b) o

theorem read_one (h : View π front v) (hs : Buffered v s o b) (n : Nat)
    (run : ((PN front []).rd n s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t (o+n) (b+n) ∧ t.st = s.st := by
  simp only [PN] at run
  split at run
  · cases run
  next room =>
    obtain ⟨eq,start,bound,len,buf⟩ := hs
    have fit : s.off+n ≤ 4552 := by have := h.hf; omega
    refine ⟨_,run,⟨by dsimp; omega,by dsimp; omega,fit,by omega,?_⟩,rfl⟩
    dsimp only
    rw [buf,← h.body s.off (s.off+n) start (by omega) fit,← eq,
      show s.off+n+136 = o+n by omega,Nat.add_sub_add_right,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]

theorem read_many (h : View π front v) (hs : Buffered v s o b) (n count : Nat)
    (run : ((PN front []).rep ((PN front []).rd n) count s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t (o+n*count) (b+n*count) ∧ t.st = s.st := by
  induction count generalizing o b s with
  | zero => exact ⟨s,run,by simpa using hs,rfl⟩
  | succ count ih =>
    let f := (PN front []).rd n
    obtain ⟨u,hu,bu,su⟩ := read_one (k := fun t => (PN front []).rep f count t k) h hs n run
    obtain ⟨t,ht,bt,st⟩ := ih bu hu
    refine ⟨t,ht,?_,st.trans su⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc, Nat.add_right_comm o,Nat.add_right_comm b]
    exact bt

end Packed674.Columns14.SharedChain
end ScopePackedExtChainFront

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty initialSpans
  draws four bridge delta restCount payload)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

-- Specialize the packed chain replay lemmas to the 274-query schedule.
variable {L : Log} {v : Proof} {p : Nat} {s t u : Digest} {xs ys : List Span}


def Fits (p : Nat) (xs : List Span) := ∀ i m, xs[i]? = some m → span (p+i) = m

theorem Fits.left (h : Fits p (xs ++ ys)) : Fits p xs := by
  intro i m hi
  apply h
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]

theorem Fits.right (h : Fits p (xs ++ ys)) : Fits (p + xs.length) ys := by
  intro i m hi
  rw [Nat.add_assoc]
  apply h
  rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem Fits.head {m : Span} (h : Fits p (m :: xs)) : span p = m := h 0 m rfl
theorem Fits.tail {m : Span} (h : Fits p (m :: xs)) : Fits (p+1) xs :=
  Fits.right (xs := [m]) h

theorem fits_all : Fits 0 schedule := by
  intro i m hi
  rw [span,Nat.zero_add,List.getD_eq_getElem?_getD,hi]; rfl

structure At (L : Log) (v : Proof) (p : Nat) (d : Digest) : Prop where
  unique : (L.map Prod.fst).Nodup
  pos : 0 < p
  answer : fmPrev (target v) zeroDL L p = some d

theorem At.step {m : Span} (a : At L v p s) (h : span p = m)
    (mem : (digestBytes s ++ piece v m,t) ∈ L) : At L v (p+1) t := by
  refine ⟨a.unique,by omega,?_⟩
  rw [fmPrev,fmAns_eq,a.answer,Option.bind_some,target,ite_eq_right a.pos.ne',h,first_match a.unique mem]
  rfl

def Route (L : Log) (v : Proof) (xs : List Span) (s t : Digest) : Prop :=
  ∀ p, Fits p xs → At L v p s → At L v (p+xs.length) t

theorem Route.empty : Route L v [] s s := fun _ _ h => h
theorem Route.one {m : Span} (mem : (digestBytes s ++ piece v m,t) ∈ L) :
    Route L v [m] s t := fun _ h a => a.step h.head mem

theorem Route.append (a : Route L v xs s t) (b : Route L v ys t u) : Route L v (xs ++ ys) s u := by
  intro p h e
  rw [List.length_append,← Nat.add_assoc]
  exact b _ h.right (a _ h.left e)

theorem Route.cons {m : Span} (mem : (digestBytes s ++ piece v m,t) ∈ L) (r : Route L v xs t u) :
    Route L v (m::xs) s u := (Route.one mem).append r
theorem Route.blank (o : Nat) (mem : (digestBytes s,t) ∈ L) : Route L v [(o,0)] s t :=
  Route.one (by simp only [piece_empty,ByteArray.append_empty]; exact mem)

theorem at_header {a st : Digest} (h : (L.map Prod.fst).Nodup) (first : (V.q0Q,a) ∈ L)
    (second : (digestBytes a ++ piece v (0,56),st) ∈ L)
    (atOne : span 1 = (0,56)) : At L v 2 st := by
  have one : At L v 1 a := by
    refine ⟨h,by decide,?_⟩
    rw [fmPrev,fmAns,target,ite_eq_left rfl,first_match h first]
    rfl
  exact one.step atOne second

end Packed674.Columns14.SharedChain
end
/-! ## Trace -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty initialSpans
  draws four bridge delta restCount payload)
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
    (h : Success L (Trial.trialSeed l) c initial t) (o n : Nat)
    (q : Packed674.Wire.seedQuery c = digestBytes c.st ++ piece v (o,n)) :
    Route L v (draws o n 29) c.st t.st ∧ t.pi = c.pi ∧ t.k = c.k+136 ∧
    t.pending = c.pi.extract (c.k+40) (c.k+136) := by
  unfold Trial.trialSeed at h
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

def privateSpans := msgsAux [] Internal.schedule 256 96

theorem privateLength : privateSpans.length = 120 := by decide +kernel

theorem front_route (h : View π front v) {u : Packed674.Wire.Cursor} {last : NS}
    (pending : u.pending = π.extract 3904 4000)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true) :
    Route L v privateSpans u.st last.st := by
  let k := fun t : NS => OProg.ret (decide (t.st = last.st))
  have run := drive k (by simp [k,OProg.runLog])
  have hs : Buffered v (BEEP.Grid.privateStart u) 256 96 :=
    ⟨rfl,le_rfl,by change 120 ≤ 4552; decide,by decide,pending.trans (h.seed 3904 4000 (by decide)
      (by decide) (by decide)).symm⟩
  obtain ⟨t,ht,rt⟩ := drive_route h _ Internal.simple_schedule hs run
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
    (low : 4000 ≤ o) (high : o+payload j b ≤ 14904)
    (fit : Fits p (draws (o+688) (payload j b) (1+restCount j))) (a : CursorAt L v π p o b c) :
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
  have body : piece v (o+688,payload j b) =
      (c.pending ++ c.pi.extract c.k (c.k+(10+j)*16)) ++ c.pi.extract (c.k+(10+j)*16) (c.k+(10+j)*16+8) := by
    dsimp only [piece]
    rw [show o+688+payload j b = o+payload j b+688 by omega,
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
    obtain ⟨route,pe,ke,empty⟩ := sample_route (v := v) hs rfl (o+688+payload j b)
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
def priceAt (l : Layer) (j : Nat) := (Trial.trialPrices l)[j]?.getD 0

theorem price_list (l : Layer) :
    (Trial.trialPrices l).toList = [priceAt l 0,priceAt l 1,priceAt l 2,priceAt l 3] := by
  cases l <;> decide

theorem folds_trace {l : Layer} {cs : Array (FE2 × FE2)}
    {ss samples : Array Packed674.Sample} {y goal : FE2}
    (h : View π front v) (run : Success L (Trial.trialFolds l samples goal) c (cs,ss,y) t)
    (low : 4000 ≤ o) (high : o+816 ≤ 14904)
    (fit : Fits p (four (o+688))) (a : CursorAt L v π p o 0 c) :
    Captured L v p cs ∧ CursorAt L v π (p+17) (o+816) 0 t := by
  unfold four at fit
  have fit₀ : Fits p (draws (o+688) 168 5) := fit.left.left.left
  have fit₁ : Fits (p+6) (draws (o+168+688) 200 4) := by
    rw [show o+168+688 = o+688+168 by omega]; exact fit.left.left.right
  have fit₂ : Fits (p+11) (draws (o+368+688) 216 3) := by
    rw [show o+368+688 = o+688+368 by omega]; exact fit.left.right
  have fit₃ : Fits (p+15) (draws (o+584+688) 232 1) := by
    rw [show o+584+688 = o+688+584 by omega]; exact fit.right
  unfold Trial.trialFolds at run
  obtain ⟨out,last,loop,ret⟩ := success_bind run
  change Success L (forIn (Trial.trialPrices l) (#[],samples,goal,[:4]) roundStep) c out last at loop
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

end Packed674.Columns14.SharedChain

end

/-! ## Bridge -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty initialSpans
  draws four bridge delta restCount payload)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}

theorem expand_route (l : Layer) (n : Nat) (a : Digest) (ps : List Nat)
    {out : List Nat} {d : Digest} (h : (Trial.morePositions l n a ps).runLog L = some (out,d)) (o : Nat) :
    Route L v (List.replicate n (o,0)) a d := by
  induction n generalizing a ps with
  | zero =>
    simp [Trial.morePositions,OProg.runLog] at h
    rw [h.2]; exact Route.empty
  | succ n ih =>
    rw [Trial.morePositions] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    rw [List.replicate_succ]
    exact (Route.blank o hb).append (ih b _ hr)

theorem draw_route {l : Layer} {a d : Digest} {ps : List Nat}
    (h : (Trial.trialDraw l a (piece v (o,8))).runLog L = some (some (ps,d))) :
    Route L v (draws o 8 (if l == .last then 1 else 2)) a d := by
  unfold Trial.trialDraw at h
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


end Packed674.Columns14.SharedChain
end
end ScopePrivateHistory
