import ProjectedReadout
import ProjectedSwitchPaid
import ProjectedTerminalFinal
import ProjectedWorkerSecurity
import ProjectedCore
import LogMap
import LogCost

-- ProjectedJoined.lean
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
open Lvm.FS (Scheme)
open ProjectedSwitch (Headers DateAt fullHeader)
open ProjectedCumulative (Coverage)
open ProjectedRun (lastTape lastRead auth₁)
open ProjectedMiddleRecovery.Machine (unpack)
open ProjectedSwitch.Last (result machine uniq answers)
variable {S:Scheme} {base:Headers} {hg:V.guard6=true}
  {g:Both→ProjectedTerminalBank.Plan S} {j Nl:ℕ} {h:Headers}
def recoversMiddle (t:Both) (L:Log) (z:Second) (U:ProjectedTerminal.Reading)
    (u:ProjectedSwitch.Row):Prop :=
  ∀ (I:Array Word) (s:St) (layout:Map .middle),Inv s.M→2^34≤s.M.size →
    ready layout (middleSet t L z U) (midCache z.init.Y) s.M →
    middleSeeds layout (ProjectedSetup.middle t) (middleSet t L z U) s.M →
    let M:=(semXIR I (middle layout) s).M
    Inv M∧(∀ k,2^27≤k→k < 2^33+2^19 →
     (k < layout.a∨layout.a+2^21≤k)→ rd M k=rd s.M k) ∧
     unpack M=ProjectedSwitch.reshape u
def recoversOuter (t:Both) (L:Log) (z:First) (x:Input) (u:ProjectedSwitch.Row)
    (m:ProjectedPack.Message):Prop :=
  ∀ (I:Array Word) (s:St) (layout:Map .first),Inv s.M→2^34≤s.M.size →
    ready layout (outerSet t L z u) (bigCache z.Y) s.M →
    outerSeeds layout (ProjectedSetup.outer t) (outerSet t L z u) s.M →
    prefixWords (first60 x.opening.core) s.M →
    Dense.Result (semXIR I (outer layout) s).M (pad (Lanes.message m))
theorem joined (hn:L.length≤logCap) (hc:Coverage hg vk g (chooseMoves S base) L t)
    (hv:Verified L vk c packet x) (hj:DateAt L packet x j)
    (hread : let z := secondLog (Probe.code t) hv (fullHeader S base L x j)
             result z.s z.header (small t) z.weight z.score (uniq (lastTape x.opening.core))
               (answers (lastRead (Terms.middle x.opening.core)) (auth₁ hv.opening)) Nl h) :
    let z:=secondLog (Probe.code t) hv (fullHeader S base L x j)
    ∃ U u m,machine z.s h Nl U∧recoversMiddle t L z U u ∧
      recoversOuter t L (firstLog L packet x) x u m ∧
      Rel (accV projection vk) c (witness packet m):=by
  intro z
  have ht:=hc.ready.codes
  have hp:routes ht (chooseMoves S base t):=chosen_routes S base ht
  have ha:acceptable (chooseMoves S base t) L:=⟨hc.ok,hc.nonce⟩
  have hb:=chosen_covered S base ht hc
  obtain ⟨U,_,hm,W,hW⟩:=ProjectedSwitch.Restricted.late_logged S base (Probe.code t)
    ht.2.2.1 (fallback ht) hc.live hn hc.ready hb hv hj (middle_exit ht hp ha hv _) hread
  let u:=ProjectedSwitch.flatten (middleD ht) W
  obtain ⟨he,_,B,hB⟩:=ProjectedSwitch.Restricted.early_logged S base (Probe.code t)
    ht.2.2.1 (fallback ht) (middleD_ok ht) hc.live hn hc.ready hb hv (outer_exit ht hp ha hv) hW.2.1
  obtain ⟨m,_,he',hrel⟩:=witness_of_word ht hp ha hv hc.front hB.2.1
  refine ⟨U,u,m,hm,?_,?_,hrel⟩
  · intro I s layout hi hsize hr hs
    apply recover_middle ht.2 (ProjectedSwitch.reshape u) z.init.Y (z.available L)
      (middleSet t L z U) hW.2.2.2.2.1 _ I s layout hi hsize hr hs
    rw [show ProjectedSwitch.encoded (small t) (ProjectedSwitch.reshape u)=W from he]
    exact hW.2.2.2.2.2.2.2.1
  · intro I s layout hi hsize hr hs hw
    let a:=firstLog L packet x
    have H:=(recover_outer (ω:=ProjectedSetup.outer t) ht.1.1 ht.1.2.1
      (masked a.Y (available L a.root))).choose_spec.2 (first60 x.opening.core)
        (parity_ok ht hp ha hv) m
    dsimp only at H
    rw [masked_hits,he'] at H
    obtain ⟨_,_,_,_,_,hv₂,hsub,herr,_⟩:=hB
    exact (H hv₂.2.1 (outerSet t L a u) hsub herr).2 I s layout hi hsize (ready_mask hr rfl) hs hw
end
end Lvm6.ProjectedActual
end

-- ProjectedTerminalJoin.lean
section
namespace Lvm6.ProjectedActual
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser ProjectedPending
open ProjectedMatrix ProjectedMatrix.Puncture LeanVM.Parameters
open ProjectedRun (Terms auth₀ auth₁ terminalCheck lastRead lastTape)
open ProjectedScheduleProof ProjectedFront
open ProjectedSetup (Both good)
open ProjectedFront (Input Verified)
open ProjectedSwitch (firstLog nextLog secondLog Headers fullHeader DateAt)
open ProjectedSwitch.Last (result machine uniq answers)
open ProjectedWorker (projection fast_accept)
open ProjectedCumulative (Coverage)
open ProjectedTerminalSnap (LastLayout)
open ProjectedTerminalWire (suffixEvents)
open Lvm.FS (Scheme)
open Lvm.Bip (BadOff)
open Lvm.T (accV)
open scoped Classical NNReal
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
attribute [local irreducible] Finset.univ Fintype.card
variable {t:Both} {S:Scheme} {base:Headers} {hg:V.guard6=true}
  {L:Log} {packet:ByteArray} {vk c:Digest} {x:Input} {j:ℕ}
def chooseTerminal (S:Scheme) (base:Headers) (t:Both):ProjectedTerminalBank.Plan S :=
  ProjectedTerminalPlan.plan S base (Probe.code t) (small t)
theorem terminal_ready (hs:LastLayout S) (hp:(LeanVM.Protocol.Compile.commits base).length=2)
    (ho : ¬BadOff L)
    (hc:Coverage hg vk (chooseTerminal S base) (chooseMoves S base) L t)
    (hv:Verified L vk c packet x) (ha:fast_accept x=true)
    (hj:DateAt L packet x j) :
    let z:=secondLog (Probe.code t) hv (fullHeader S base L x j)
    result z.s z.header (small t) z.weight z.score (uniq (lastTape x.opening.core))
      (answers (lastRead (Terms.middle x.opening.core)) (auth₁ hv.opening))
      z.header.length (z.header ++ suffixEvents x.opening):=by
  have hn:ProjectedTerminalIssue.valid L:=⟨clean_full hc.ok,hc.top,ho⟩
  have hlow:ProjectedTerminalBank.bank (chooseTerminal S base t) L < 1 :=
    lt_of_le_of_lt le_self_add hc.suffix
  have hcheck:terminalCheck x.opening (small t) (nextLog (Probe.code t) hv) (auth₁ hv.opening) =
      true:=by
    let z:=firstLog L packet x
    exact (hc.ready.fast x z.Y z.V (auth₀ hv.opening) (auth₁ hv.opening)).symm.trans ha
  have hcarry:=ProjectedSwitch.Restricted.paid_middle_carry S base (Probe.code t)
    hc.ready.codes.2.2.1 (fallback hc.ready.codes) hc.ok (chosen_covered S base hc.ready.codes hc) hv hj
  let z:=secondLog (Probe.code t) hv (fullHeader S base L x j)
  let u:=lastTape x.opening.core
  let y:=answers (lastRead (Terms.middle x.opening.core)) (auth₁ hv.opening)
  let a:=ProjectedSwitch.Last.rows (small t) z.weight (uniq u)
  let ys:=ProjectedSwitch.Last.ys z.score y
  exact ProjectedTerminalFinal.readout (R:=Probe.code t) (r:=small t)
    (a:=a) (ys:=ys) (b:=(ProjectedSwitch.Last.querySet u).card)
    hs hp hv hj hc.ok hn hc.retro hlow rfl hcarry hcheck
theorem joined_final (hs:LastLayout S)
    (hp:(LeanVM.Protocol.Compile.commits base).length=2)
    (hn:L.length≤logCap) (ho : ¬BadOff L)
    (hc:Coverage hg vk (chooseTerminal S base) (chooseMoves S base) L t)
    (hv:Verified L vk c packet x) (ha:fast_accept x=true) :
    ∃ j,DateAt L packet x j ∧
      let z:=secondLog (Probe.code t) hv (fullHeader S base L x j)
      ∃ U u m,machine z.s (z.header ++ suffixEvents x.opening) z.header.length U ∧
        recoversMiddle t L z U u∧recoversOuter t L (firstLog L packet x) x u m ∧
        Rel (accV projection vk) c (witness packet m):=by
  obtain ⟨j,_,_,hj,_⟩:=ProjectedSwitch.date_exists hv hc.ok hc.retro
  have hread:=terminal_ready hs hp ho hc hv ha hj
  exact ⟨j,hj,joined hn hc hv hj hread⟩
end
end Lvm6.ProjectedActual
end

-- ProjectedTerminalLayout.lean
section
namespace Lvm6.ProjectedActual
open RecursionFast
open Lvm.FS (Scheme)
open ProjectedTerminalSnap (LastLayout)
open ProjectedSwitch (Headers)
open LeanVM.Protocol.Compile (commits)
noncomputable section
def terminalScheme:Scheme:=V.scheme6V ⟨0,0,[],[]⟩ default (fun _ _ => false)
theorem terminal_layout:LastLayout terminalScheme:=⟨rfl,rfl,rfl⟩
def terminalBase:Headers:=[.commit 23 43 (fun _ => []),.commit 22 32 (fun _ => [])]
theorem terminal_length:(commits terminalBase).length=2:=rfl
end
end Lvm6.ProjectedActual
end

-- ProjectedExecution.lean
section
namespace Lvm6.ProjectedWorker.Core
open RecursionFast Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open CompactB ProjectedRow.LogTree Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open ProjectedOuterRecovery ProjectedFront ProjectedCumulative ProjectedContract
open ProjectedTranscript ProjectedSetup ProjectedActual
open ProjectedTerminalSnap (LastLayout)
open ProjectedTerminalWire (suffixEvents)
open Lvm.Bip (BadOff)
open ProjectedSwitch (Headers firstLog secondLog fullHeader DateAt)
open ProjectedSwitch.Last (machine)
open ProjectedRow.Delivery (bigMap midMap)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
attribute [local irreducible] semXIR Entry.ready
theorem tree:Budget Depth.tree 392 4444 22610 :=
  ⟨Depth.tree_program.1,fun _ _ _ _ hd hp => Depth.tree_bound 23 hd hp,
    fun t => (Depth.tree_program.2.2 t).1,fun t => (Depth.tree_program.2.2 t).2,
    Depth.tree_program.2.1⟩
theorem before {p q:XIR} {a b c₁ d e:ℕ}
    (hp:Fixed p a 0 b) (hk : ¬Writes p 255) (hq:Budget q c₁ d e) :
    Budget (.seq p q) (a+c₁+1) d (b+e+1):=by
  have he:Budget p a 0 b :=
    ⟨hp.wf,fun _ _ _ _ _ _ => hp.loops _ _ _,fun t => by rw [hp.cost_eq];omega,
      hp.outs_eq,hp.size_eq.le⟩
  simpa only [Nat.zero_add] using he.chain hq hk
def Execution (S:Scheme) (base:Headers) (p:XIR):Prop :=
  ∀ (hg:V.guard6=true) (vk:Digest) (L:Log) (c:Digest) (π:Proof)
    (x:Input) (t:Both) (j:ℕ),L.length≤logCap → ¬BadOff L →
    Coverage hg vk (chooseTerminal S base) (chooseMoves S base) L t →
    ∀ hv:Verified L vk c (restoreMagic π) x,fast_accept x=true→location π x=true →
    DateAt L (restoreMagic π) x j →
    let z:=secondLog (Probe.code t) hv (fullHeader S base L x j)
    ∀ U u m,machine z.s (z.header ++ suffixEvents x.opening) z.header.length U →
      recoversMiddle t L z U u →
      recoversOuter t L (firstLog L (restoreMagic π) x) x u m →
      W.InDomW c π L→ recovered p c π L m
theorem Execution.recover {S:Scheme} {base:Headers} {p:XIR} (h:Execution S base p)
    (hs:LastLayout S) (hb:(LeanVM.Protocol.Compile.commits base).length=2)
    (hg:V.guard6=true) (vk:Digest) :
    Recover hg vk (chooseTerminal S base) (chooseMoves S base) p:=by
  intro L c π x hn ho t hc hv ha hloc
  obtain ⟨j,hj,U,u,m,h₀,h₁,h₂,hr⟩:=joined_final hs hb hn ho hc hv ha
  have eq:ProjectedFront.witness (restoreMagic π) m=ProjectedFront.witness π m:=by
    rw [ProjectedFront.witness,expanded_eq];rfl
  rw [eq] at hr
  exact ⟨m,hr,h hg vk L c π x t j hn ho hc hv ha hloc hj U u m h₀ h₁ h₂⟩
theorem finish {S:Scheme} {base:Headers} {p:XIR} {a b c₁:ℕ} (h:Execution S base p)
    (hs:LastLayout S) (hb:(LeanVM.Protocol.Compile.commits base).length=2)
    (hp:Budget p a b c₁) (h₁:a≤281406127603491) (h₂:b≤64000)
    (h₃:c₁≤586443) :
    CertificateR Fuel.claim (Fuel.prover (wrap p)):=by
  apply hp.certify h₁ h₂ h₃
  exact fun hg vk => ⟨S,chooseTerminal S base,chooseMoves S base,hs,h.recover hs hb hg vk⟩
theorem finalize {p:XIR} {a b c₁:ℕ} (h:Execution terminalScheme terminalBase p)
    (hp:Budget p a b c₁) (h₁:a≤281406127603491) (h₂:b≤64000)
    (h₃:c₁≤586443):CertificateR Fuel.claim (Fuel.prover (wrap p)) :=
  finish h terminal_layout terminal_length hp h₁ h₂ h₃
end Lvm6.ProjectedWorker.Core
end
