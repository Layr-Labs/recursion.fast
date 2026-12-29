import ProjectedSwitchCut
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
namespace Restricted
open Lvm.FS (Scheme)
open Quad.Tasks.Pay
open Lvm (FE2)
open ProjectedFront (Input Verified inputOf expanded)
open ProjectedCoins (scalarValue)
open ProjectedRun (auth₀ auth₁ firstRead lastRead firstTape lastTape probePoints Terms)
def outer (z:First) (R:Outer) (r:Middle) (P:Log):Bid :=
  bid (pinned (candidates r z.V) z.points z.ys) R
    (ProjectedPack.sites z.Y∩loggedSites .outer (upTo P z.root))
    (folded z.two (FE2.toE2 z.terms.x)) z.root
def middle (z:Second) (r:Middle) (P:Log):Bid :=
  Last.bid z.s z.header r (sites z.V∩loggedSites .middle (upTo P z.root))
    (Last.folded z.two (FE2.toE2 z.terms.x)) z.root
def moves (S:Scheme) (base:Headers) (R:Outer) {r:Middle} (hr:Valid r)
    (fallback:Decide):Decide:=fun P v t prev p =>
  match t with
  | .outerQueries => .sample (outer (firstPast P v prev p) R r P)
  | .middleQueries => .sample (middle (secondPast S base P v R prev p) r P)
  | t => ProjectedSwitch.moves S base R hr fallback P v t prev p
def funded (L:Log) (b:Log→Bid) (draw:Digest) :=
  ∃ P T,L=P ++ T∧BoundRoot P (b P).root ∧
    ¬ Attested P T (b P).stage (b P).root draw (b P).support
variable (S:Scheme) (base:Headers) (R:Outer) {r:Middle} (hr:Valid r)
  (fallback:Decide)
theorem moves_fallback {t:Ticket} (ht:t∈outerTickets ++ middleTickets)
    (P:Log) (v:Past P) :
    moves S base R hr fallback P v t=fallback P v t:=by
  cases t <;> first | rfl | simp [outerTickets,middleTickets] at ht
variable {L P T:Log} {vk c d:Digest} {packet:ByteArray} {x:Input}
  {k:ByteArray}
theorem outer_selected (cut:L=P ++ (k,x.opening.core.first.challenge.draw)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x) :
    Selected (moves S base R hr fallback) P L .outerQueries x.opening.core.switch.draw
      x.opening.core.first.challenge.payload (.sample (outer (firstLog L packet x) R r P)):=by
  intro v ha
  obtain ⟨_,ho⟩:=hv.opening.core.first
  have he:=firstPast_eq cut hc ha hv (by decide:0 < 2) ho.first.path
  simp only [moves,he]
variable {j:ℕ}
theorem middle_selected (cut:L=P ++ (k,x.opening.core.second.challenge.draw)::T)
    (hc : ¬Bad L) (hv:Verified L vk c packet x) (hj:DateAt L packet x j) :
    Selected (moves S base R hr fallback) P L .middleQueries x.opening.core.samples.binding
      x.opening.core.second.challenge.payload
      (.sample (middle (secondLog R hv (fullHeader S base L x j)) r P)):=by
  intro v ha
  obtain ⟨d,rd,hf,hs,ho,hj',hk⟩:=hj.ready
  have he:=secondPast_eq S base R cut hc ha hv hf hs ho (by decide:0 < 2)
    ho.first.path (j:=⟨j,hj'⟩) hk
  simp only [moves,he,fullHeader]
def Covered (L:Log) :=
  Extra.bank (post (strategy (moves S base R hr fallback))) L < 1
theorem paid_binding (hc : ¬Bad L) (hb:Covered S base R hr fallback L)
    (hv:Verified L vk c packet x) :
    probePoints x.opening.core∉collide (candidates r (firstLog L packet x).V):=by
  obtain ⟨P,T,cut⟩:=List.mem_iff_append.mp hv.opening.core.bind.nonce
  exact binding_paid (plan:=moves S base R hr fallback) hr cut hc hb hv.opening.core (binding_selected S base R hr fallback cut hc hv)
theorem paid_outer_query (hl:live L) (hn:L.length≤logCap)
    (hb:Covered S base R hr fallback L) (hv:Verified L vk c packet x) :
    funded L (outer (firstLog L packet x) R r) x.opening.core.first.challenge.draw:=by
  obtain ⟨a,cap,i,rest,tr⟩:=hv.front.trace
  obtain ⟨rd,ho⟩:=hv.opening.core.first
  obtain ⟨P,T,cut⟩:=List.mem_iff_append.mp ho.first.nonce
  have hc:=(hl L ⟨[],List.append_nil _⟩).1
  have hp:=(hl P ⟨_,cut.symm⟩).2.2
  have hh:=tr.before_outer cut hc hv.opening.core rfl
  have hs:=outer_selected S base R hr fallback cut hc hv
  exact ⟨P,_,cut,hh,not_attested (b:=outer (firstLog L packet x) R r P) cut hc hn hp hb ho hs⟩
theorem paid_middle_query (hl:live L) (hn:L.length≤logCap)
    (hb:Covered S base R hr fallback L) (hv:Verified L vk c packet x)
    (hj:DateAt L packet x j) :
    funded L (middle (secondLog R hv (fullHeader S base L x j)) r) x.opening.core.second.challenge.draw:=by
  obtain ⟨_,_,_,_,ho⟩:=hv.opening.core.stage
  obtain ⟨P,T,cut⟩:=List.mem_iff_append.mp ho.first.nonce
  have hc:=(hl L ⟨[],List.append_nil _⟩).1
  have hp:=(hl P ⟨_,cut.symm⟩).2.2
  have hh:=before_middle (P:=P) (T:=T) (q:=coinKey x.opening.core.second.challenge.seed
    x.opening.core.second.challenge.nonce) (p:=x.opening.core) (pub:=inputOf (expanded packet) x.front.claim)
    (front:=logicalFront packet) (prev:=x.front.prev) (cut ▸ hv.opening.core) (cut ▸ hc)
  have hs:=middle_selected S base R hr fallback cut hc hv hj
  exact ⟨P,_,cut,hh,not_attested (b:=middle (secondLog R hv (fullHeader S base L x j)) r P)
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
  exact carry_paid (plan:=moves S base R hr fallback) hr cut hc hb ho.last (payload_span ho).1 hs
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
  exact Last.carry_paid (plan:=moves S base R hr fallback) cut hc hb ho.last (payload_span ho).1 hs
end Restricted
end
end Lvm6.ProjectedSwitch
