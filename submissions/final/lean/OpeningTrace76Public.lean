import OpeningTrace76Seed
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.BEEP Machine Machine.Future
open LeanVM.Parameters Lvm6 Lvm6.Balanced Adaptive
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
variable {L : Log}
theorem recovered_seed {p : PrefixData} {s : Initial.Data} {stmt : Digest} {pi : Proof}
    (hp : Initial.recover stmt pi L = some (p,s)) :
    ∃ seg : Segment 35, seg.query = Initial.question (pi.extract 0 (pi.size-59)) p.state ∧
      seg.Observed L (Opening.seedPrice .first) ∧ Finish L seg.query s.state seg.draw ∧
      s = Initial.build (pi.extract 0 (pi.size-59)) (List.ofFn seg.draw).toArray s.state ∧
      ∀ i, fullRead s.samples.toList (seven seg.fields i) := by
  unfold Initial.recover at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨p',_,s',hb,rest⟩ := hp
  cases s' with
  | none => cases rest
  | some s' =>
    change some (p',s') = some (p,s) at rest
    cases rest
    exact seed hb
open Wire Columns14.Reader
def Seed (L : Log) (l : Layer) (v w : Cursor) (initial : Digest × Array Packed674.Sample) :=
  ∃ seg : Segment 30, seg.Observed L (Opening.seedPrice l) ∧ seg.query = Wire.seedQuery v ∧
    Finish L seg.query w.st seg.draw ∧ initial.2 = seedSamples seg.draw w.pending ∧
    ∀ i, fullRead initial.2.toList (fullProbes seg.fields i)
theorem later {l : Layer} {initial : Digest × Array Packed674.Sample} {c t : Cursor}
    (h : Success L (trialSeed l) c initial t) : Seed L l c t initial := by
  unfold trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨_,hm,paid,eq,_,_,empty⟩ := group_ok hz
  have mem : (Wire.seedQuery c,v.st) ∈ L := by simpa only [Wire.seedQuery,Nat.add_assoc] using hm
  obtain ⟨d₀,start,ew,head,first,raw⟩ := sample5 (c := v) (z := z) mem empty eq hs
  obtain ⟨ds,fin,empty,initialFact,raws,read⟩ := seed_loop start ew head raw loop
  change Success L (forIn [:6] ss putTarget) r out t at fields
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at fields
  obtain ⟨st,targets⟩ := put_targets _ _ _ fields
  obtain ⟨buf,pending,exactTargets⟩ := targets_exact _ _ _ fields
  rw [empty,ByteArray.empty_append] at pending
  unfold Seed
  rw [st]
  refine ⟨⟨Wire.seedQuery c,ds⟩,⟨fin.record,?_⟩,rfl,fin,?_,?_⟩
  · change Wire.ticket (ds 0) < fee (Opening.seedPrice l)
    rw [initialFact,first]
    exact paid
  · rw [pending,exactTargets,raws]
    rfl
  · intro i
    obtain ⟨s,hs,eq⟩ := read i
    have mem : axes4 s ∈ out.toList.map axes4 := targets.symm ▸ List.mem_map_of_mem hs
    obtain ⟨a,ma,e⟩ := List.mem_map.mp mem
    exact ⟨a,ma,eq.trans e.symm⟩
theorem Early.seed {l : Layer} {s z : PartialOpening} {cs : Pairs} {c t : Cursor}
    (h : Early L l s c z t cs) :
    ∃ v w, Seed L (if l == .first then .middle else .last) v w z.next ∧
      Success L (trialSeed (if l == .first then .middle else .last)) v z.next w := by
  obtain ⟨_,_,_,_,v,_,w,_,_,_,_,_,_,_,_,_,run,_,_,_,he⟩ := h
  rw [he]
  exact ⟨v,w,later run,run⟩
end
end Trial.Entry.Opening.Trace
