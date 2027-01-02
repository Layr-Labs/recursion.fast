import Record76
import PrivateRoute
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
variable {L : Log} {c t : Cursor}
theorem sample_disk {z : FE2} {bits : Nat} {s : Sample} (h : Success L (sample z bits) c s t) :
    t.pi = c.pi ∧ t.k = c.k := by
  unfold sample at h
  obtain ⟨ws,u,loop,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  refine range_ok loop (fun _ v => v.pi = c.pi ∧ v.k = c.k) ⟨rfl,rfl⟩ ?_
  intro _ _ _ u v y hu run
  obtain ⟨d,w,hd,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  rw [(advance_ok hd).2]
  exact ⟨⟨_,rfl⟩,hu⟩
theorem seed_disk {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (trialSeed l) c initial t) :
    t.pi = c.pi ∧ t.k = c.k+136 := by
  unfold trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  obtain ⟨_,_,_,rfl⟩ := take_ok hcap
  obtain ⟨_,_,_,_,hp,hk,_⟩ := group_ok hz
  obtain ⟨pw,kw⟩ := sample_disk hs
  have start : r.pi = c.pi ∧ r.k = c.k+40 := by
    refine range_ok loop (fun _ b => b.pi = c.pi ∧ b.k = c.k+40) ⟨pw.trans hp,kw.trans hk⟩ ?_
    intro _ _ _ b e y hb run
    obtain ⟨d,p,hd,run⟩ := success_bind run
    obtain ⟨z,q,hq,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨pq,kq⟩ := sample_disk hq
    rw [(advance_ok hd).2] at pq kq
    exact ⟨⟨_,rfl⟩,pq.trans hb.1,kq.trans hb.2⟩
  refine range_ok fields (fun i b => b.pi = c.pi ∧ b.k = c.k+(40+i*16)) start ?_
  intro i _ _ b e y hb run
  obtain ⟨y,e,hy,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  unfold Wire.field at hy
  obtain ⟨bs,a,ha,ret⟩ := success_bind hy
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨_,_,_,rfl⟩ := take_ok ha
  exact ⟨⟨_,rfl⟩,hb.1,by dsimp; rw [hb.2]; omega⟩
def span (n : Nat) := (4+n)*16 + 8 + if n < 9 then 16 else 0
theorem step_disk {l : Layer} {j : Nat} {s z : RState}
    (h : Success L (step l (priceAt l j) s) c (.yield z) t)
    (range : s.2.2.2 = [j:4]) (small : j < 4) :
    z.2.2.2 = [j+1:4] ∧ t.pi = c.pi ∧ t.k = c.k + span (count l j) := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold step at h
  simp only [nxt] at h
  obtain ⟨_,u,guarded,h⟩ := success_bind h
  obtain ⟨size,hg⟩ := guard_ok guarded
  subst u
  obtain ⟨v,u,hu,h⟩ := success_bind h
  obtain ⟨a,w,hw,h⟩ := success_bind h
  obtain ⟨d,r,hd,h⟩ := success_bind h
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hu
  obtain ⟨_,_,_,_,pw,kw,_⟩ := group_ok hw
  obtain ⟨_,rfl⟩ := advance_ok hd
  dsimp only at pw kw
  simp only [Array.size_mapIdx,size] at h
  unfold span
  split at h
  next low =>
    obtain ⟨_,i,adv,h⟩ := success_bind h
    obtain ⟨_,b,sm,h⟩ := success_bind h
    obtain ⟨_,e,field,ret⟩ := success_bind h
    obtain ⟨eq,rfl⟩ := pure_ok ret
    cases eq
    obtain ⟨_,rfl⟩ := advance_ok adv
    obtain ⟨pb,kb⟩ := sample_disk sm
    unfold Wire.field at field
    obtain ⟨_,_,ha,ret⟩ := success_bind field
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨_,_,_,rfl⟩ := take_ok ha
    refine ⟨rfl,pb.trans pw,?_⟩
    dsimp only at kb ⊢
    rw [if_pos low]; omega
  next high =>
    obtain ⟨eq,rfl⟩ := pure_ok h
    cases eq
    refine ⟨rfl,pw,?_⟩
    dsimp only
    rw [if_neg high]; omega
theorem Four.disk {l : Layer} {cs : Pairs} {ss samples : Array Sample} {y target : FE2}
    (h : Four L l c t samples target cs ss y) :
    t.pi = c.pi ∧ t.k = c.k + (if l = .first then 848 else 816) := by
  obtain ⟨_,_,_,_,u,v,w,a,b,d,e,_⟩ := h
  obtain ⟨r₁,p₁,k₁⟩ := step_disk a rfl (by decide)
  obtain ⟨r₂,p₂,k₂⟩ := step_disk b r₁ (by decide)
  obtain ⟨r₃,p₃,k₃⟩ := step_disk d r₂ (by decide)
  obtain ⟨_,p₄,k₄⟩ := step_disk e r₃ (by decide)
  refine ⟨p₄.trans (p₃.trans (p₂.trans p₁)),?_⟩
  rw [k₄,k₃,k₂,k₁]
  cases l <;> rfl
end Trial.Entry.Opening.Trace
