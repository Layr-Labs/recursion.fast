import ProjectedSwitchRewindLast
import ProjectedGuard
import ProjectedTerminalStamp
import ProjectedFrontPrefix

-- ProjectedSwitchMoves.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Lvm.FS (Bytes Scheme dg)
open ProjectedFront (Input Verified inputOf expanded)
abbrev Headers:=List LeanVM.Protocol.Compile.Ev
def moves (S:Scheme) (base:Headers) (R:Outer) {r:Middle} (hr:Valid r)
    (fallback:Decide):Decide:=fun P v t prev p =>
  match t with
  | .binding => bindMove hr (Last.word P (dg p))
  | .outerQueries => .sample ((firstPast P v prev p).ask R r)
  | .outerCarry =>
      let ask:=recoverEvent P v prev .outerQueries
      (firstPast P v ask.prev ask.payload).carry R hr (ProjectedRun.block 5 ask) p
  | .middleQueries => .sample ((secondPast S base P v R prev p).ask r)
  | .middleCarry =>
      let ask:=recoverEvent P v prev .middleQueries
      (secondPast S base P v R ask.prev ask.payload).carry r (ProjectedRun.block 3 ask) p
  | t => fallback P v t prev p
variable (S:Scheme) (base:Headers) (R:Outer) {r:Middle} (hr:Valid r)
  (fallback:Decide)
theorem moves_fallback {t:Ticket} (ht:t∈outerTickets ++ middleTickets)
    (P:Log) (v:Past P) :
    moves S base R hr fallback P v t=fallback P v t:=by
  cases t <;> first | rfl | simp [outerTickets,middleTickets] at ht
variable {L P T:Log} {vk c d:Digest} {packet:ByteArray} {x:Input}
  {k:ByteArray}
theorem binding_selected (cut:L=P ++ (k,x.opening.core.switch.draw)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x) :
    Selected (moves S base R hr fallback) P L .binding x.opening.core.switch.prev
      x.opening.core.switch.payload (bindMove hr (firstLog L packet x).V):=by
  intro v _
  have hw:=middle_word cut hc hv (Extends.start L x.opening.core.switch.draw)
  exact congrArg (bindMove hr) hw
theorem outer_selected (cut:L=P ++ (k,x.opening.core.first.challenge.draw)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x) :
    Selected (moves S base R hr fallback) P L .outerQueries x.opening.core.switch.draw
      x.opening.core.first.challenge.payload (.sample ((firstLog L packet x).ask R r)):=by
  intro v ha
  obtain ⟨_,ho⟩:=hv.opening.core.first
  have he:=firstPast_eq cut hc ha hv (by decide:0 < 2) ho.first.path
  simp only [moves,he]
private theorem carry_prior {pub:Public} {root prev:Digest} {s:Stage}
    {rd:CompactB.Reader} {o:Opened} {v:Past P}
    (cut:L=P ++ (k,o.carry.draw)::T)
    (hc : ¬Bad L) (ha:ProjectedSetup.agrees (earlierKeys P) L v)
    (ho:OpenLog L pub s root prev rd o) :
    recoverEvent P v o.challenge.draw (queryTicket s)=o.challenge:=by
  subst L
  have hs:o.challenge.payload.length < 2^64:=by
    rw [ho.data,block_len]; cases s <;> decide
  exact recoverEvent_eq hc ha ho.first hs (by decide:0 < 2) ho.last.path
theorem outer_carry_selected (cut:L=P ++ (k,x.opening.core.first.carry.draw)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x) :
    Selected (moves S base R hr fallback) P L .outerCarry x.opening.core.first.challenge.draw
      x.opening.core.first.carry.payload ((firstLog L packet x).carry R hr
        (ProjectedRun.firstTape x.opening.core) x.opening.core.first.carry.payload):=by
  intro v ha
  obtain ⟨_,ho⟩:=hv.opening.core.first
  have he:=firstPast_eq cut hc ha hv (by decide:0 < 4) ho.path
  have ha':=carry_prior cut hc ha ho
  simp only [queryTicket] at ha'
  simp only [moves,ha',ho.first.parent,he,ProjectedRun.firstTape]
structure DateAt (L:Log) (packet:ByteArray) (x:Input) (j:ℕ):Prop where
  ready : ∃ d rd,
    Fixed L (inputOf (expanded packet) x.front.claim) x.opening.core.first.carry.draw
      middleTickets x.opening.core.middle d ∧
    SampleLog L d rd x.opening.core.samples ∧
    OpenLog L (inputOf (expanded packet) x.front.claim) .middle
      (dg x.opening.core.switch.payload) x.opening.core.samples.binding rd x.opening.core.second ∧
    ∃ hj:j < L.length,L[j].1=rustKey d (pqDomain ++ x.opening.core.samples.root.toList)
def fullHeader (L:Log) (x:Input) (j:ℕ) :=
  ProjectedTerminalDates.start S L j x.opening.core.samples base
variable {j:ℕ}
theorem middle_selected (cut:L=P ++ (k,x.opening.core.second.challenge.draw)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x) (hj:DateAt L packet x j) :
    Selected (moves S base R hr fallback) P L .middleQueries x.opening.core.samples.binding
      x.opening.core.second.challenge.payload
      (.sample ((secondLog R hv (fullHeader S base L x j)).ask r)):=by
  intro v ha
  obtain ⟨d,rd,hf,hs,ho,hj',hk⟩:=hj.ready
  have he:=secondPast_eq S base R cut hc ha hv hf hs ho (by decide:0 < 2)
    ho.first.path (j:=⟨j,hj'⟩) hk
  simp only [moves,he,fullHeader]
theorem middle_carry_selected (cut:L=P ++ (k,x.opening.core.second.carry.draw)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x) (hj:DateAt L packet x j) :
    Selected (moves S base R hr fallback) P L .middleCarry x.opening.core.second.challenge.draw
      x.opening.core.second.carry.payload
      ((secondLog R hv (fullHeader S base L x j)).carry r
        (ProjectedRun.lastTape x.opening.core) x.opening.core.second.carry.payload):=by
  intro v ha
  obtain ⟨d,rd,hf,hs,ho,hj',hk⟩:=hj.ready
  have he:=secondPast_eq S base R cut hc ha hv hf hs ho (by decide:0 < 4)
    ho.path (j:=⟨j,hj'⟩) hk
  have ha':=carry_prior cut hc ha ho
  simp only [queryTicket] at ha'
  simp only [moves,ha',ho.first.parent,he,fullHeader,ProjectedRun.lastTape]
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchReceipts.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
open Lvm.FS (Scheme)
open Quad.Tasks.Pay
open ProjectedFront (Input Verified inputOf expanded)
open ProjectedCoins (scalarValue)
open ProjectedRun (auth₀ auth₁ firstRead lastRead firstTape lastTape probePoints Terms)
def PaidQuery (L:Log) (b:Bid) (draw:Digest) :=
  ∃ P T,L=P ++ T∧BoundRoot P b.root ∧ ¬ Attested P T b.stage b.root draw b.support
variable {L:Log} {vk c:Digest} {packet:ByteArray} {x:Input} {j:ℕ}
theorem date_exists (hv:Verified L vk c packet x)
    (hc : ¬Bad L) (hp : ¬ProjectedRetro.Retro L) :
    ∃ j g₀ g₁:ℕ,DateAt L packet x j∧ProjectedTerminalDates.Dates L x.opening j g₀ g₁:=by
  obtain ⟨d,rd,hf,hs,ho⟩:=hv.opening.core.stage
  obtain ⟨j,k,l,hj,hd⟩:=ProjectedTerminalStamp.dates_for hv.opening hc hp hs
  exact ⟨j.val,k.val,l.val,⟨d,rd,hf,hs,ho,j.isLt,hj⟩,hd⟩
variable (S:Scheme) (base:Headers) (R:Outer) {r:Middle} (hr:Valid r)
  (fallback:Decide)
def Covered (L:Log) :=
  Extra.bank (post (strategy (moves S base R hr fallback))) L < 1
theorem paid_binding (hc : ¬Bad L) (hb:Covered S base R hr fallback L)
    (hv:Verified L vk c packet x) :
    probePoints x.opening.core∉collide (candidates r (firstLog L packet x).V):=by
  obtain ⟨P,T,cut⟩:=List.mem_iff_append.mp hv.opening.core.bind.nonce
  exact binding_paid hr cut hc hb hv.opening.core (binding_selected S base R hr fallback cut hc hv)
theorem paid_outer_query (hl:live L) (hn:L.length≤logCap)
    (hb:Covered S base R hr fallback L) (hv:Verified L vk c packet x) :
    PaidQuery L ((firstLog L packet x).ask R r) x.opening.core.first.challenge.draw:=by
  obtain ⟨a,cap,i,rest,tr⟩:=hv.front.trace
  obtain ⟨rd,ho⟩:=hv.opening.core.first
  obtain ⟨P,T,cut⟩:=List.mem_iff_append.mp ho.first.nonce
  have hc:=(hl L ⟨[],List.append_nil _⟩).1
  have hp:=(hl P ⟨_,cut.symm⟩).2.2
  have hh:=tr.before_outer cut hc hv.opening.core rfl
  have hs:=outer_selected S base R hr fallback cut hc hv
  exact ⟨P,_,cut,hh,not_attested (b:=(firstLog L packet x).ask R r) cut hc hn hp hb ho hs⟩
theorem paid_middle_query (hl:live L) (hn:L.length≤logCap)
    (hb:Covered S base R hr fallback L) (hv:Verified L vk c packet x)
    (hj:DateAt L packet x j) :
    PaidQuery L ((secondLog R hv (fullHeader S base L x j)).ask r) x.opening.core.second.challenge.draw:=by
  obtain ⟨_,_,_,_,ho⟩:=hv.opening.core.stage
  obtain ⟨P,T,cut⟩:=List.mem_iff_append.mp ho.first.nonce
  have hc:=(hl L ⟨[],List.append_nil _⟩).1
  have hp:=(hl P ⟨_,cut.symm⟩).2.2
  have hh:=before_middle (P:=P) (T:=T) (q:=coinKey x.opening.core.second.challenge.seed
    x.opening.core.second.challenge.nonce) (p:=x.opening.core) (pub:=inputOf (expanded packet) x.front.claim)
    (front:=logicalFront packet) (prev:=x.front.prev) (cut ▸ hv.opening.core) (cut ▸ hc)
  have hs:=middle_selected S base R hr fallback cut hc hv hj
  exact ⟨P,_,cut,hh,not_attested (b:=(secondLog R hv (fullHeader S base L x j)).ask r)
    cut hc hn hp hb ho hs⟩
theorem paid_outer_carry (hc : ¬Bad L) (hb:Covered S base R hr fallback L)
    (hv:Verified L vk c packet x) :
    let z:=firstLog L packet x
    scalarValue x.opening.core.first.carry.draw∉carryBad r z.V R z.weight z.score
      (uniq (firstTape x.opening.core)) (firstRead (Terms.outer x.opening.core) ∘ openedRows (auth₀ hv.opening))
      z.points z.ys:=by
  obtain ⟨_,ho⟩:=hv.opening.core.first
  obtain ⟨P,T,cut⟩:=List.mem_iff_append.mp ho.last.nonce
  have hs:=outer_carry_selected S base R hr fallback cut hc hv
  simp only [First.carry,first_values hv] at hs
  exact carry_paid hr cut hc hb ho.last (payload_span ho).1 hs
theorem paid_middle_carry (hc : ¬Bad L) (hb:Covered S base R hr fallback L)
    (hv:Verified L vk c packet x) (hj:DateAt L packet x j) :
    let z:=secondLog R hv (fullHeader S base L x j)
    x.opening.core.second.carry.draw∉ProjectedTerminalWire.wireBad x.opening.core.samples z.header
      (Last.rows r z.weight (Last.uniq (lastTape x.opening.core)))
      (Last.ys z.score (Last.answers (lastRead (Terms.middle x.opening.core)) (auth₁ hv.opening)))
      (Last.querySet (lastTape x.opening.core)).card:=by
  obtain ⟨_,_,_,_,ho⟩:=hv.opening.core.stage
  obtain ⟨P,T,cut⟩:=List.mem_iff_append.mp ho.last.nonce
  have hs:=middle_carry_selected S base R hr fallback cut hc hv hj
  simp only [Second.carry,last_values R hv] at hs
  exact Last.carry_paid cut hc hb ho.last (payload_span ho).1 hs
end
end Lvm6.ProjectedSwitch
end
