import FrontBatch76Unique
namespace Trial.Entry.Opening.Trace.Route.FirstBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Packed674 Packed674.Wire BEEP
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (frozenPrefix)
open Machine.Chain (drawsAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
open Lvm6.Inner4Ary
open Machine.Chain (queryAt)
variable {L t : Log} {stmt vk : Digest} {pi f : Proof} {p : PrefixData} {s : Initial.Data}
    {z : NS} {r : Capture.Result} {template : DynamicMatrix.Template}
def wireOf (pi : Proof) := pi.extract (pi.size-59) pi.size
theorem recover_anchor (hp : Initial.recover stmt pi L = some (p,s)) :
    ∃ (u : Log) (d : Digest), u.length = 2 ∧ Track L u p.state ∧
      Slot u 1 (digestBytes d ++ Entry.boundSeed true stmt (wireOf pi) p.left p.right) p.state := by
  have hr : recoverPrefix true stmt pi L = some p := by
    unfold Initial.recover at hp
    simp only [bind,Option.bind_eq_some_iff] at hp
    obtain ⟨p',hr,s',_,rest⟩ := hp
    cases s' with
    | none => cases rest
    | some s' =>
      change some (p',s') = some (p,s) at rest
      cases rest
      exact hr
  exact anchor_slot hr
private theorem recent {q : ByteArray} {d : Digest}
    (h : History L q t) (len : t.length = 37)
    (key : q = digestBytes d ++ ByteArray.empty) :
    Slot t 36 (queryAt t 36) d := by
  cases h with
  | start => cases len
  | @next q d' tail buf _ _ _ =>
    have eq := (Machine.previous_eq key).1
    have n : tail.length = 36 := by simpa using Nat.succ.inj len
    have a := Slot.head q d' tail
    rw [n] at a
    rw [a.query,← eq]
    exact a
theorem prior (hp : Initial.recover stmt pi L = some (p,s))
    (hf : Transcript.front vk stmt (pi.extract 0 (pi.size-59)) = some f)
    (tr : Grid.Trace L f (Transcript.start s) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (cap : Capture.shared (DynamicMatrix.evaluate template p.left p.right) f z.acc.reverse = some (r,[])) :
    ∃ hist, hist.length = 37+gridSpan ∧ Track L hist z.st ∧ SeedSlot .first hist s.cap ∧
      (∃ d, Slot hist 1 (digestBytes d ++ Entry.boundSeed true stmt (wireOf pi) p.left p.right) p.state) ∧
      ∀ pre, WireReady pre (wireOf pi) p.left p.right →
        Fits vk template pre hist ⟨r,Capture.target stmt f r,s.cap,s.samples⟩ := by
  obtain ⟨_,_,_,size⟩ := recovered_anchor hp
  obtain ⟨u,d,len,first,sl⟩ := recover_anchor hp
  obtain ⟨seg,eq,_,fin,out,_⟩ := recovered_seed hp
  obtain ⟨i,key,_,window⟩ := Auth.initial_entry hp
  rw [key,← eq] at window
  have h : History L seg.query u := by
    have bound := window.1
    rw [eq,Initial.question,ByteArray.append_assoc] at bound ⊢
    exact first.atQuery bound
  let seed := trail seg.query u seg.draw
  have hseed : Track L seed s.state := h.finish fin
  have n : seed.length = 37 := by unfold seed; rw [trail_length,len]
  have recentSeed := recent (hseed.atQuery (buf := .empty)
    (by rw [ByteArray.append_empty,show (digestBytes s.state).size = 32 from s.state.size_toArray]; decide)) n rfl
  have read : win seg.query (seg.query.size-40) = s.cap := by
    rw [eq,congrArg Initial.Data.cap out]
    exact first_suffix _ _ _ size
  have seen : SeedSlot .first seed s.cap := by
    refine ⟨seg.query,seg.draw 0,?_,read,window⟩
    rw [show seedIndex .first = u.length from len.symm]
    exact trail_slot
  obtain ⟨xs,rec₁,grid⟩ := record tr (seed := seed) hseed
  have add : Adds seed (xs.reverse ++ seed) gridSpan := by
    constructor
    · rw [List.length_append,List.length_reverse,rec₁.length,Nat.add_comm]
      rfl
    · rw [List.reverse_append]; exact List.prefix_append _ _
  have full := seen.next add
  refine ⟨_,by rw [add.len,n],grid,full,⟨d,sl.next (trail_adds.trans add)⟩,fun pre ready => ?_⟩
  have pending := (prior_grid hp).1
  have buf := congrArg Initial.Data.pending out
  change s.pending = Initial.targets _ at buf
  have data := trail_draws (x := seg.draw) (q := seg.query) (t := u) add
  rw [len] at data
  have last := recentSeed.next add
  refine ⟨wireOf pi,stmt,d,p.state,p.left,p.right,pi.extract 0 (pi.size-59),f,z,seed,s.state,xs,
    sl.next (trail_adds.trans add),ready,hf,front_size hf,buf ▸ pending,n,rfl,?_,?_,cap,rfl,
    full.rootAt_eq.symm,?_⟩
  · rw [last.query]; exact last
  · rw [← buf]; exact rec₁
  · rw [data]; exact congrArg Initial.Data.samples out
end
end Trial.Entry.Opening.Trace.Route.FirstBatch
