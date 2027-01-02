import PublicLoad76
import Record76
import ExtractOpening76Layout
section
namespace Packed674.Columns14.PublicChain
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
    (second : (digestBytes a ++ piece v (16192,192),st) ∈ L)
    (atOne : span 1 = (16192,192)) : At L v 2 st := by
  have one : At L v 1 a := by
    refine ⟨h,by decide,?_⟩
    rw [fmPrev,fmAns,target,ite_eq_left rfl,first_match h first]
    rfl
  exact one.step atOne second
end Packed674.Columns14.PublicChain
end
section
namespace Packed674.Columns14.PublicChain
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
    (h : Success L (_root_.Trial.Entry.Opening.trialSeed l) c initial t) (o n : Nat)
    (q : Packed674.Wire.seedQuery c = digestBytes c.st ++ piece v (o,n)) :
    Route L v (draws o n 29) c.st t.st ∧ t.pi = c.pi ∧ t.k = c.k+136 ∧
    t.pending = c.pi.extract (c.k+40) (c.k+136) := by
  unfold _root_.Trial.Entry.Opening.trialSeed at h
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
end Packed674.Columns14.PublicChain
end
