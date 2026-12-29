import ProjectedFastAccept
import ProjectedSwitchCheck
import ProjectedSetupSecurity
namespace Lvm6.ProjectedSetup
open RecursionFast Quad.Pending ProjectedParser
open ProjectedCode.Transport ProjectedWorker
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
variable {L:Log} {ω:Both}
theorem Ready.read (h:Ready ω L) (i:Index) (d:Digest) (hm:(address i,d)∈L) :
    d=ω i:=by
  apply Eq.symm
  apply h.fixed
  unfold lookup
  cases he:L.find? (fun z => decide (z.1=address i)) with
  | none =>
    exact absurd (by simp:decide ((address i,d).1=address i)=true)
      (List.find?_eq_none.mp he _ hm)
  | some x =>
    have hx:x.1=address i:=by simpa using List.find?_some he
    exact congrArg some
      (List.inj_on_of_nodup_map h.ordered.1 (List.mem_of_find?_eq_some he) hm hx)
theorem Ready.setup (h:Ready ω L) :
    ProjectedRun.Setup L (fun j u => outer ω (j,u)) (middle ω) where
  outer j u d:=h.read (.inl (j,u)) d
  middle j d:=h.read (.inr j) d
theorem Ready.fast {root₀ root₁:Digest}
    {v:ProjectedSwitch.Tape} {t:ProjectedSwitch.Last.Tape}
    (h:Ready ω L) (x:ProjectedFront.Input) (Y:ProjectedPack.WireWord)
    (V:ProjectedSwitch.Partial)
    (h₀:Authenticated L .outer root₀ (List.ofFn v) x.opening.core.first.rows)
    (h₁:Authenticated L .middle root₁ (List.ofFn t) x.opening.core.second.rows) :
    fast_accept x=ProjectedRun.terminalCheck x.opening (middleRows64 (middle ω))
      (ProjectedRun.handoff x.opening.core x.front.claim (outerRows32 (outer ω)) Y V h₀) h₁ :=
  (fast_accept_eq x).trans
    (ProjectedRun.accept_eq (aligned (outer ω) (middle ω)) h.setup x Y V h₀ h₁)
end Lvm6.ProjectedSetup
