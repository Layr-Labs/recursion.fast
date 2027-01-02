import OpeningTrace76Slots
namespace Trial.Entry.Opening.Trace.Route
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
open Wire Columns14.Reader
theorem target_sizes {c t : Cursor} (js : List Nat) (ss out : Array Packed674.Sample)
    (h : Success L (forIn js ss putTarget) c out t) :
    t.pending.size = c.pending.size + js.length * 16 := by
  induction js generalizing c ss with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl,rfl⟩ := pure_ok h
    simp
  | cons j js ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v,u,hv,h⟩ := success_bind h
    unfold putTarget at hv
    obtain ⟨y,e,hy,ret⟩ := success_bind hv
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    unfold Wire.field at hy
    obtain ⟨bs,a,ha,ret⟩ := success_bind hy
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨_,_,len,rfl⟩ := take_ok ha
    rw [ih _ h,List.length_cons]
    simp only [ByteArray.size_append,len]
    omega
theorem later_size {l : Layer} {initial : Digest × Array Packed674.Sample} {c t : Cursor}
    (h : Success L (trialSeed l) c initial t) : c.k + 40 ≤ c.pi.size ∧ initial.1 = seedRoot c ∧ t.pending.size = 96 := by
  unfold trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨hn,hm,paid,eq,_,_,empty⟩ := group_ok hz
  have mem : (Wire.seedQuery c,v.st) ∈ L := by simpa only [Wire.seedQuery,Nat.add_assoc] using hm
  obtain ⟨d₀,start,ew,head,first,raw⟩ := sample5 (c := v) (z := z) mem empty eq hs
  obtain ⟨ds,fin,empty,initialFact,raws,read⟩ := seed_loop start ew head raw loop
  change Success L (forIn [:6] ss putTarget) r out t at fields
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at fields
  have size := target_sizes _ _ _ fields
  rw [empty] at size
  exact ⟨by simpa only [Nat.add_assoc] using hn,rfl,size⟩
theorem seed_track {l : Layer} {initial : Digest × Array Packed674.Sample} {c t e : Cursor}
    {d : Digest} {u : Log} (h : Success L (trialSeed l) c initial t)
    (a : Success L advance t d e) (start : Track L u c.st)
    (len : u.length = seedIndex l) (size : c.pending.size = 64) :
    ∃ v, Adds u v 31 ∧ Track L v e.st ∧ e.pending = .empty ∧ SeedSlot l v initial.1 := by
  obtain ⟨fit,eq,sz⟩ := later_size h
  obtain ⟨seg,_,key,fin,_⟩ := later h
  have cap : (Wire.seedQuery c).size ≤ queryCap := by
    simp only [Wire.seedQuery,ByteArray.size_append,ByteArray.size_extract,size,
      show (digestBytes c.st).size = 32 from c.st.size_toArray]
    unfold queryCap
    omega
  have hist : History L seg.query u := by rw [key]; exact start.atQuery cap
  have slot : SeedSlot l (trail seg.query u seg.draw) initial.1 := by
    refine ⟨seg.query,seg.draw 0,?_,?_,?_⟩
    · rw [← len]; exact trail_slot
    · rw [key,eq,seed_suffix c fit]
    · rw [key,eq]; exact seed_window c fit cap
  obtain ⟨mem,rfl⟩ := advance_ok a
  have cap₂ : (digestBytes t.st ++ t.pending).size ≤ queryCap := by
    rw [ByteArray.size_append,sz,show (digestBytes t.st).size = 32 from t.st.size_toArray]
    decide
  exact ⟨_,trail_adds.trans (Adds.step _ _),(hist.finish fin).step cap₂ mem,rfl,
    slot.next (Adds.step _ _)⟩
end
end Trial.Entry.Opening.Trace.Route
