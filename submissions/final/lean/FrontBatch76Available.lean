import FrontBatch76Prior
import FrontBatch76Ends
section
namespace Trial.Entry.Opening.Trace.Route.FirstBatch
open RecursionFast Lvm Lvm.FS Packed674
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
variable {L pre tail hist : Log} {pi : Proof} {p : PrefixData} {stmt d : Digest}
    {s : Initial.Data}
theorem recovered_prefix (hp : Initial.recover stmt pi L = some (p,s)) :
    recoverPrefix true stmt pi L = some p := by
  unfold Initial.recover at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨p',hr,s',_,rest⟩ := hp
  cases s' with
  | none => cases rest
  | some s' =>
    change some (p',s') = some (p,s) at rest
    cases rest
    exact hr
theorem ready (clean : ¬FullBad L) (part : L = pre ++ tail)
    (hp : recoverPrefix true stmt pi L = some p)
    (mem : (digestBytes d ++ Entry.boundSeed true stmt (wireOf pi) p.left p.right,p.state) ∈ pre) :
    WireReady pre (wireOf pi) p.left p.right := by
  subst L
  unfold recoverPrefix at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨_,guarded,x,hx,y,hy,_,_,_,_,eq⟩ := hp
  cases eq
  have n : (wireOf pi).size = 59 := by
    unfold guard at guarded
    split at guarded
    next valid => exact valid.1
    next => cases guarded
  rw [boundSeed_query] at mem
  obtain ⟨a,b⟩ := ChainEnds.whole (seed_size _ _ _ _ n) mem clean hx hy
  exact ⟨x,y,a,b,rfl,rfl⟩
theorem ready_at {q : ByteArray} {a : Digest}
    (clean : ¬FullBad L) (part : L = (pre ++ [(q,a)]) ++ tail)
    (hp : Initial.recover stmt pi L = some (p,s))
    (h : History L q hist)
    (slot : Slot hist 1 (digestBytes d ++ Entry.boundSeed true stmt (wireOf pi) p.left p.right) p.state) :
    WireReady pre (wireOf pi) p.left p.right := by
  have mem := (h.prefix clean part).sub _ slot.mem
  rw [List.append_assoc] at part
  exact ready clean part (recovered_prefix hp) mem
end Trial.Entry.Opening.Trace.Route.FirstBatch
end
section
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
open Machine (Dispatch)
open Machine.Future (book)
open _root_.Trial.Entry.Opening.Trace.Auth (root_prefix)
variable {L hist : Log} {stmt vk : Digest} {pi f ans : Proof} {p : PrefixData}
    {s : Initial.Data} {z : NS} {r : Capture.Result} {template : DynamicMatrix.Template}
    {o : Transport.Opening} {u w : Cursor} {lambda : FE2}
attribute [local irreducible] gridSpan test Columns14.Internal.schedule
def Fixed (vk : Digest) (t : DynamicMatrix.Template) (X : Coordinates)
    (base : Dispatch) : Prop :=
  ∀ (pre : Log) (q : ByteArray) (hist : Log), hist.length = 37+gridSpan → q.size = 88 →
    base pre q hist = (test vk t X pre q hist).val
theorem query_read (read : Success L (takeBytes 48) (initialCursor o z.st) ans u)
    (run : Success L (group 4) u lambda w) :
    (groupSeg u w).query.size = 88 ∧ u.st = z.st ∧ (groupSeg u w).query.extract 32 80 = ans := by
  obtain ⟨_,_,sz,hu⟩ := take_ok read
  have pending : u.pending = ans := by rw [hu]; simp [initialCursor]
  have size : (digestBytes u.st).size = 32 := u.st.size_toArray
  have bound := (group_ok run).1
  refine ⟨?_,by rw [hu]; rfl,?_⟩
  · simp only [groupSeg,ByteArray.size_append,pending,sz,size,ByteArray.size_extract]
    omega
  · change (digestBytes u.st ++ (u.pending ++ _)).extract 32 80 = _
    rw [pending,← ByteArray.append_assoc,← show (digestBytes u.st ++ ans).size = 80 by
      rw [ByteArray.size_append,size,sz],ByteArray.extract_append_size_left,
      ByteArray.size_append,ByteArray.extract_append_eq_right size.symm rfl]
theorem freeze {pre tail : Log} {j : Fin L.length} {a root : Digest} {q : ByteArray}
    (clean : ¬FullBad L) (atRoot : L[j.val].2 = root)
    (log : L = (pre ++ [(q,a)]) ++ tail) (before : j.val < pre.length) :
    frozenPrefix pre root = L.take (j.val+1) := by
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have sub : pre = L.take pre.length := by rw [log,List.append_assoc,List.take_left]
  have same (i : Nat) (hi : i < pre.length) : pre[i] = L[i]'(by rw [log]; simp; omega) := by
    have e : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← e,List.getElem_take]
  have unique (i : Nat) (hi : i < L.length) (h : L[i].2 = root) : i = j.val := by
    have e : (L.map Prod.snd)[i]'(by simp [hi]) = (L.map Prod.snd)[j.val]'(by simp) := by
      simpa only [List.getElem_map,atRoot] using h
    exact nd.getElem_inj_iff.mp e
  have mem : root ∈ pre.map Prod.snd :=
      List.mem_map.mpr ⟨pre[j.val],List.getElem_mem before,by rw [same,atRoot]⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have hv : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  rw [same] at hv
  have he := unique i (by rw [log]; simp; omega) hv
  change pre.take (i+1) = _
  rw [he,sub,List.take_take,min_eq_left before]
attribute [local irreducible] message BEEP.mixLoss Machine.frozenPrefix Public.allTerms
theorem test_eq {pre : Log} {q : ByteArray} {cl : Claim}
    (fits : Fits vk template pre hist cl) (X : Coordinates) :
    let T := message X .first (frozenPrefix pre cl.root) cl.root cl.samples
    (test vk template X pre q hist).val =
      Machine.Test.fields (n := 0) 4 _ (price T cl (q.extract 32 80)) := by
  have ex : ∃ c, Fits vk template pre hist c := ⟨cl,fits⟩
  have same := Fits.unique ex.choose_spec fits
  subst cl
  rw [test,dite_eq_left ex]
  rfl
theorem clear {X : Coordinates} {base : Dispatch} {poly : DrawPoly} {j : Fin L.length}
    (clean : ¬FullBad L) (live : (book (plan X poly base) L).failed = false)
    (fixed : Fixed vk template X base)
    (hp : Initial.recover stmt pi L = some (p,s))
    (hf : Transcript.front vk stmt (pi.extract 0 (pi.size-59)) = some f)
    (tr : Grid.Trace L f (Transcript.start s) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (cap : Capture.shared (DynamicMatrix.evaluate template p.left p.right) f z.acc.reverse = some (r,[]))
    (read : Success L (takeBytes 48) (initialCursor o z.st) ans u)
    (run : Success L (group 4) u lambda w) (atRoot : L[j.val].2 = s.cap) :
    let T := message X .first (L.take (j.val+1)) s.cap s.samples
    (fun _ => lambda.toE2) ∉ mixLoss T (Bridge.placed (Public.allTerms r))
      (Capture.target stmt f r).toE2 ans := by
  intro T
  let cl : Claim := ⟨r,Capture.target stmt f r,s.cap,s.samples⟩
  obtain ⟨size,st,payload⟩ := query_read read run
  obtain ⟨t,len,track,slot,⟨d,anchor⟩,ready⟩ := prior hp hf tr cap
  rw [← st] at track
  have hist : History L (groupSeg u w).query t := track.atQuery (by
    change (groupSeg u w).query.size ≤ queryCap
    rw [size]; decide)
  obtain ⟨observed,field⟩ := group_observed run
  rw [← field]
  refine Segment.clear observed clean live ?_
  refine History.fields (n := 0) (s := groupSeg u w) hist clean
    (overlay X poly base) 4 _ (price T cl ans) ?_
  intro pre tail eq
  have before := (slot.before hist clean eq atRoot).1
  have frozen := freeze clean atRoot eq before
  have fits : Fits vk template pre t cl := ready pre (ready_at clean eq hp hist anchor)
  have he := test_eq (q := (groupSeg u w).query) fits X
  dsimp only [cl] at he
  rw [payload,frozen] at he
  rw [overlay,ite_eq_right (by omega : ¬ (groupSeg u w).query.size ≤ 40),fixed _ _ _ len size,he]
end
end Trial.Entry.Opening.Trace.Route.FirstBatch
end
