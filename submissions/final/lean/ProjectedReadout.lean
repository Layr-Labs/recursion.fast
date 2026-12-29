import ProjectedActual
import ProjectedSwitchCut
import ProjectedFrontWitness
import ProjectedSwitchRestricted
import ProjectedCumulativeKS
import ProjectedSwitchClaim
import ProjectedWitnessLoop

-- ProjectedRealPlan.lean
section
namespace Lvm6.ProjectedActual
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser ProjectedPending
open ProjectedMatrix ProjectedMatrix.Puncture LeanVM.Parameters
open ProjectedRun (Terms decode)
open Lvm (FE2)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8100
attribute [local irreducible] Fintype.card Finset.univ
open ProjectedScheduleProof ProjectedFront
open ProjectedSetup (Both good)
open ProjectedFront (Input Verified expanded inputOf)
open ProjectedSwitch (First Second firstLog nextLog secondLog)
open ProjectedPack (WireWord)
open ProjectedCode.Transport (middleRows64)
open ProjectedRow.Delivery (recover_outer)
variable {t:Both} (ht:good t)
open ProjectedSwitch (wires firstDone middleInput middleInput_eq firstDone_eq outer_wires)
def available (L:Log) (root:Digest):RowsSeen :=
  ProjectedSwitch.loggedSites .outer (ProjectedSwitch.upTo L root)
def fromOuter:Game.Start .outer:=fun P v d =>
  let e:=recoverEvent P v d .packing
  let root:=outerRoot P e.prev
  let b:=claimAt P e.prev
  let Y:=wires P root
  outerGame ht Y (available P root) (ProjectedPack.initial Y (ProjectedPack.weights b) b.2
    (FE2.toE2 (ProjectedRun.read e.payload 0)) (FE2.toE2 (ProjectedRun.direct e.draw)))
def fromMiddle:Game.Start .middle:=fun P v d =>
  middleGame ht (firstDone P v d).V (middleInput P v (Probe.code t) d)
def fallback:Decide:=fun P v k prev msg =>
  match k with
  | .packing => packMove t P prev msg
  | .outerP0 => Game.chooseAt (fromOuter ht) 0 P v prev msg
  | .outerX0 => Game.chooseAt (fromOuter ht) 1 P v prev msg
  | .outerB0 => Game.chooseAt (fromOuter ht) 2 P v prev msg
  | .outerX1 => Game.chooseAt (fromOuter ht) 3 P v prev msg
  | .outerB1 => Game.chooseAt (fromOuter ht) 4 P v prev msg
  | .outerP2 => Game.chooseAt (fromOuter ht) 5 P v prev msg
  | .outerX2 => Game.chooseAt (fromOuter ht) 6 P v prev msg
  | .outerB2 => Game.chooseAt (fromOuter ht) 7 P v prev msg
  | .outerX3 => Game.chooseAt (fromOuter ht) 8 P v prev msg
  | .outerB3 => Game.chooseAt (fromOuter ht) 9 P v prev msg
  | .middleP0 => Game.chooseAt (fromMiddle ht) 0 P v prev msg
  | .middleX0 => Game.chooseAt (fromMiddle ht) 1 P v prev msg
  | .middleB0 => Game.chooseAt (fromMiddle ht) 2 P v prev msg
  | .middleX1 => Game.chooseAt (fromMiddle ht) 3 P v prev msg
  | .middleB1 => Game.chooseAt (fromMiddle ht) 4 P v prev msg
  | .middleP2 => Game.chooseAt (fromMiddle ht) 5 P v prev msg
  | .middleX2 => Game.chooseAt (fromMiddle ht) 6 P v prev msg
  | .middleB2 => Game.chooseAt (fromMiddle ht) 7 P v prev msg
  | .middleX3 => Game.chooseAt (fromMiddle ht) 8 P v prev msg
  | .middleB3 => Game.chooseAt (fromMiddle ht) 9 P v prev msg
  | _ => .skip
def routes (plan:Decide) :=
  ∀ {k:Ticket},k∈outerTickets ++ middleTickets →
    ∀ P v,plan P v k=fallback ht P v k
variable {plan:Decide} {L:Log} {packet:ByteArray} {vk c d:Digest} {x:Input}
theorem packing (hp:routes ht plan):IsPack t plan:=by
  intro P v prev msg
  rw [hp (k:=.packing) (by simp [outerTickets]) P v]
  rfl
theorem routeOuter (hp:routes ht plan):Game.agreesWith plan (fromOuter ht):=by
  intro i k hk P v prev msg
  have hm:=List.mem_of_getElem? hk
  have hv:k∈outerTickets ++ middleTickets:=List.mem_append_left _ (List.mem_cons_of_mem _ hm)
  rw [hp hv P v]
  have hi:i < 10:=List.getElem?_eq_some_iff.mp hk |>.choose
  interval_cases i <;> simp only [Game.tickets,List.getElem?_cons_succ,List.getElem?_cons_zero,
    Option.some.injEq] at hk <;> subst k <;> rfl
theorem routeMiddle (hp:routes ht plan):Game.agreesWith plan (fromMiddle ht):=by
  intro i k hk P v prev msg
  have hm:=List.mem_of_getElem? hk
  have hv:k∈outerTickets ++ middleTickets:=List.mem_append_right _ hm
  rw [hp hv P v]
  have hi:i < 10:=List.getElem?_eq_some_iff.mp hk |>.choose
  interval_cases i <;> simp only [Game.tickets,List.getElem?_cons_succ,List.getElem?_cons_zero,
    Option.some.injEq] at hk <;> subst k <;> rfl
theorem middle_stable
    (hc : ¬ProjectedTranscript.Bad L) (hv:Verified L vk c packet x) :
    Game.stable (fromMiddle ht) L x.opening.core.first.carry.draw
      (middleGame ht (firstLog L packet x).V (nextLog (Probe.code t) hv)):=by
  intro P T q r n v cut ha hn hx
  have hd:=firstDone_eq cut hc ha hv hn hx
  have he:=middleInput_eq (Probe.code t) cut hc ha hv hn hx
  simp only [fromMiddle,hd,he]
theorem outer_stable {e:ProjectedParser.Event}
    (hc : ¬ProjectedTranscript.Bad L) (hv:Verified L vk c packet x)
    (hf:(frontKey x.front.prev (logicalFront packet),d)∈L)
    (he:Valid L (inputOf (expanded packet) x.front.claim) d .packing e)
    (hp:e.payload.length < 2^64)
    (hfirst:ProjectedRun.firstEvent x.opening.core=e) :
    Game.stable (fromOuter ht) L e.draw
      (outerGame ht (firstLog L packet x).Y (available L (firstLog L packet x).root) (firstLog L packet x).init):=by
  intro P T q r n v cut ha hn hx
  have hh:=he.path.trans hx
  have hn':0 < 2+n:=by omega
  have hw:=outer_wires cut hc hv hf hn' hh
  have hmask:available P (inputOf (expanded packet) x.front.claim).root =
      available L (inputOf (expanded packet) x.front.claim).root:=by
    have hroot:=ProjectedSwitch.outer_early cut hc hv hf hn' hh
    subst L
    have hpr:=ProjectedSwitch.present_of_auth hc hroot (ProjectedRun.auth₀ hv.opening)
    exact congrArg (ProjectedSwitch.loggedSites .outer) (ProjectedSwitch.upTo_eq hc hpr).symm
  have hprior:=prior_of_cut cut hc hn' hh
  have hclean : ¬ProjectedTranscript.Bad P:=clean_prefix (tail:=(q,r)::T) (by rwa [←cut])
  obtain ⟨hr,hb⟩:=priorFront_eq hclean hv hf hprior
  change outerRoot P d=(inputOf (expanded packet) x.front.claim).root at hr
  have hrev:recoverEvent P v e.draw .packing=e:=by
    subst L
    exact recoverEvent_eq hc ha he hp hn hx
  unfold ProjectedRun.firstEvent at hfirst
  simp only [fromOuter,hrev,he.parent,hr,hb,hw,hmask,First.init,firstLog,hfirst]
end
end Lvm6.ProjectedActual
end

-- ProjectedBothStages.lean
section
namespace Lvm6.ProjectedActual
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser ProjectedPending
open ProjectedMatrix ProjectedMatrix.Puncture LeanVM.Parameters
open ProjectedRun (Terms decode)
open Lvm (FE2)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8100
attribute [local irreducible] Fintype.card Finset.univ
open ProjectedScheduleProof ProjectedFront
open ProjectedSetup (Both good)
open ProjectedFront (Input Verified expanded inputOf)
open ProjectedSwitch (First Second firstLog nextLog secondLog)
open ProjectedPack (WireWord)
open ProjectedCode.Transport (middleRows64)
open ProjectedRow.Delivery (recover_outer)
variable {t:Both} (ht:good t)
    {plan:Decide} {L:Log} {packet:ByteArray} {vk c d:Digest} {x:Input}
theorem outer_run (hp:routes ht plan) (hc:acceptable plan L)
    (hv:Verified L vk c packet x) :
    let z:=firstLog L packet x
    (outerGame ht z.Y (available L z.root) z.init).won z.terms:=by
  let z:=firstLog L packet x
  obtain ⟨pre,hpre,hall⟩:=hv.opening.core.start
  change (outerGame ht z.Y (available L z.root) z.init).won (Game.data .outer x.opening.core.outer.tail)
  cases he:x.opening.core.outer with
  | nil => rw [he] at hall; exact False.elim hall
  | cons e es =>
    rw [he] at hall
    obtain ⟨hv₁,hlen,hf⟩:=hall
    have hfirst:ProjectedRun.firstEvent x.opening.core=e:=by
      simp only [ProjectedRun.firstEvent,he]
      rfl
    have hs:Game.stable (fromOuter ht) L e.draw (outerGame ht z.Y (available L z.root) z.init) :=
      outer_stable ht hc.1 hv hpre hv₁ (short_event _ hlen) hfirst
    exact Game.settled hc (routeOuter ht hp) hs hf (outer_start ht z.Y (available L z.root) z.init)
theorem middle_run (hp:routes ht plan) (hc:acceptable plan L)
    (hv:Verified L vk c packet x) :
    (middleGame ht (firstLog L packet x).V (nextLog (Probe.code t) hv)).won
      (Terms.middle x.opening.core):=by
  obtain ⟨_,_,hf,_⟩:=hv.opening.core.stage
  exact Game.settled hc (routeMiddle ht hp) (middle_stable ht hc.1 hv) hf (middle_start ht _ _)
def fold {s:Stage} (f:Game.Data s) : Group E2 16 s.n → Group E2 2 s.n :=
  projectRows (diag 2 (FE2.toE2 f.x₂)) ∘
    projectRows (diag 4 (FE2.toE2 f.x₁)) ∘ projectRows (diag 8 (FE2.toE2 f.x₀))
def OuterEnd (z:First):Prop :=
  z.exit (Probe.code t) (outerD ht) (fold (s:=.outer) z.terms)
def MiddleEnd (z:Second):Prop :=
  z.exit (small t) (middleD ht) (fold (s:=.middle) z.terms)
theorem outer_exit (hp:routes ht plan) (hc:acceptable plan L) (hv:Verified L vk c packet x) :
    OuterEnd ht (firstLog L packet x) :=
  (outer_run ht hp hc hv).2
theorem middle_exit (hp:routes ht plan) (hc:acceptable plan L) (hv:Verified L vk c packet x)
    (h:List LeanVM.Protocol.Compile.Ev) :
    MiddleEnd ht (secondLog (Probe.code t) hv h) :=
  (middle_run ht hp hc hv).2
def first60 (q:Parsed):ProjectedOuterRecovery.Packet :=
  let e:=q.outer.tail.getD 0 ⟨.packing,[],0,default,default,default,[]⟩
  fun i => e.extensions.getD i.val default
theorem parity_eq (q:Parsed) :
    decode (Terms.outer q).parity =
      fun i => ProjectedCoins.expansion (first60 q i):=by
  simp only [Terms.outer,Terms.fields,ProjectedRun.store_id]
  exact funext (fun i => ProjectedRun.expand_eq _)
theorem parity_ok (hp:routes ht plan) (hc:acceptable plan L) (hv:Verified L vk c packet x) :
    (fun i => ProjectedCoins.expansion (first60 x.opening.core i)) ∉
      paritySet ht (masked (firstLog L packet x).Y (available L (firstLog L packet x).root)):=by
  rw [←parity_eq]
  exact (outer_run ht hp hc hv).1
end
end Lvm6.ProjectedActual
end

-- ProjectedRelation.lean
section
namespace Lvm6.ProjectedActual
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser ProjectedPending
open ProjectedMatrix ProjectedMatrix.Puncture LeanVM.Parameters
open ProjectedRun (Terms decode)
open Lvm (FE2)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8100
attribute [local irreducible] Fintype.card Finset.univ
open ProjectedScheduleProof ProjectedFront
open ProjectedSetup (Both good)
open ProjectedFront (Input Verified expanded inputOf)
open ProjectedSwitch (First Second firstLog nextLog secondLog)
open ProjectedPack (WireWord)
open ProjectedCode.Transport (middleRows64)
open ProjectedRow.Delivery (recover_outer)
open Lvm.FS (Scheme)
open ProjectedSwitch (Headers)
open ProjectedContract (Decisions)
open ProjectedCumulative (Coverage)
open ProjectedPack (encoded code)
open ProjectedWorker (projection)
open Lvm.T (accV)
variable (S:Scheme) (base:Headers) {t:Both} (ht:good t)
def chooseMoves:Decisions:=fun t =>
  if ht:good t then
    ProjectedSwitch.Restricted.moves S base (Probe.code t) (r:=small t) ht.2.2.1 (fallback ht)
  else fun _ _ _ _ _ => .skip
theorem chosen_routes:routes ht (chooseMoves S base t):=by
  rw [chooseMoves,dite_eq_left ht]
  intro k hk
  exact ProjectedSwitch.Restricted.moves_fallback _ _ _ _ _ hk
variable {L:Log} {packet:ByteArray} {vk c:Digest} {x:Input}
    {hg:V.guard6=true} {g:Both→ProjectedTerminalBank.Plan S}
theorem chosen_covered (hc:Coverage hg vk g (chooseMoves S base) L t) :
    ProjectedSwitch.Restricted.Covered S base (Probe.code t) (r:=small t) ht.2.2.1 (fallback ht) L:=by
  have H:=hc.nonce
  rw [ProjectedContract.payments,chooseMoves,dite_eq_left ht] at H
  exact H
theorem witness_of_word {plan:Decide} (hp:routes ht plan) (hc:acceptable plan L)
    (hv:Verified L vk c packet x) (hf:Arith.guarded t L < 1)
    {W:ProjectedMatrix.Puncture.Group E2 16 (2^22)}
    (hw:valid (code (Probe.code t)) (ProjectedPack.sites (firstLog L packet x).Y)
      211977 (outerD ht) (firstLog L packet x).init W) :
    ∃ m:ProjectedPack.Message,m=unpackRows (outerD ht) W ∧
      encoded (Probe.code t) m=W∧Rel (accV projection vk) c (witness packet m):=by
  obtain ⟨a,cap,i,rest,h⟩:=hv.front.trace
  have hη:=pack_guard h hv ht hc (packing ht hp)
  obtain ⟨m,hm,he,_,hy⟩ :=
    h.guarded_recovery hv hc.1 ht hf (outerD_ok ht) _ _ hη W hw
  exact ⟨m,hm,he,hv.relation hy⟩
end
end Lvm6.ProjectedActual
end

-- ProjectedReadout.lean
section
namespace Lvm6.ProjectedActual
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser ProjectedPending
open ProjectedMatrix ProjectedMatrix.Puncture LeanVM.Parameters
open ProjectedRun (Terms decode)
open Lvm (FE2)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8100
attribute [local irreducible] Fintype.card Finset.univ
open ProjectedScheduleProof ProjectedFront
open ProjectedSetup (Both good)
open ProjectedFront (Input Verified expanded inputOf)
open ProjectedSwitch (First Second firstLog nextLog secondLog)
open ProjectedPack (WireWord)
open ProjectedCode.Transport (middleRows64)
open ProjectedRow.Delivery (recover_outer)
open ProjectedRow.Delivery ProjectedRow.Channels
open ProjectedOuterRecovery
open Lvm.X Lvm6.X Lvm6.Hybrid.Decoder.Walk
open Lvm.T (accV)
open ProjectedWorker (projection)
attribute [local irreducible] semXIR rd
variable {t:Both} (ht:good t)
variable {L:Log} {packet:ByteArray} {vk c:Digest} {x:Input}
abbrev outerSet (t:Both) (L:Log) (z:First) (m:ProjectedSwitch.Row) :=
  ProjectedSwitch.support (Probe.code t) (z.available L)
    (ProjectedSwitch.folded z.two (FE2.toE2 z.terms.x)) m
abbrev middleSet (t:Both) (L:Log) (z:Second) (U:ProjectedTerminal.Reading) :=
  ProjectedSwitch.Last.support (small t) (z.available L)
    (ProjectedSwitch.Last.folded z.two (FE2.toE2 z.terms.x)) U
theorem ready_mask {layout:Map .first} {J:RowsSeen} {M:Mem}
    {z:First} {m:ProjectedSwitch.Row} {L:Log}
    (h:ready layout (outerSet t L z m) (bigCache z.Y) M)
    (he:J=available L z.root) :
    ready layout (outerSet t L z m) (bigCache (masked z.Y J)) M:=by
  refine ⟨h.1,?_⟩
  intro i hi k hk
  have hx:i∈J:=he.symm ▸ (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).2
  rw [h.2 i hi k hk]
  have heq:masked z.Y J i=z.Y i:=ite_eq_left hx
  simp only [bigCache,heq]
theorem outer_readout {plan:Decide} (hp:routes ht plan) (hc:acceptable plan L)
    (hv:Verified L vk c packet x) (hf:Arith.guarded t L < 1)
    (u:ProjectedSwitch.Row) (W:ProjectedSwitch.Rows16)
    (hr : let z := firstLog L packet x
          z.recovered L (Probe.code t) (outerD ht) (fold (s:=.outer) z.terms) u W)
    (I:Array Word) (s:St) (layout:Map .first)
    (hi:Inv s.M) (hm:2^34≤s.M.size)
    (hd:ready layout (outerSet t L (firstLog L packet x) u)
      (bigCache (firstLog L packet x).Y) s.M)
    (hs:outerSeeds layout (ProjectedSetup.outer t)
      (outerSet t L (firstLog L packet x) u) s.M)
    (hw:prefixWords (first60 x.opening.core) s.M) :
    ∃ m:ProjectedPack.Message,Rel (accV projection vk) c (witness packet m) ∧
      Dense.Result (semXIR I (outer layout) s).M (pad (Lanes.message m)):=by
  let z:=firstLog L packet x
  let J:=available L z.root
  obtain ⟨_,hv₁,_,_,_,hv₂,hsub,herr,_⟩:=hr
  obtain ⟨m,_,he,hrel⟩:=witness_of_word ht hp hc hv hf hv₁
  refine ⟨m,hrel,?_⟩
  have h:=(recover_outer (ω:=ProjectedSetup.outer t) ht.1.1 ht.1.2.1
    (masked z.Y J)).choose_spec.2 (first60 x.opening.core) (parity_ok ht hp hc hv) m
  dsimp only at h
  rw [masked_hits,he] at h
  exact (h hv₂.2.1 (outerSet t L z u) hsub herr).2 I s layout hi hm
    (ready_mask hd rfl) hs hw
end
end Lvm6.ProjectedActual
end
