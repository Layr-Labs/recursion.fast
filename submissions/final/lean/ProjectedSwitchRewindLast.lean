import ProjectedSwitchRewind
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort
open ProjectedPending hiding Ev
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
open Lvm.FS (Bytes dg Scheme)
open LeanVM.Protocol.Compile (Ev)
open ProjectedFront (Input Verified inputOf expanded)
variable {P T L:Log} {vk c d a:Digest} {packet:ByteArray} {x:Input}
  {k:ByteArray} {n:ℕ} {v:Past P}
def firstDone (P:Log) (v:Past P) (draw:Digest):First :=
  let carry:=recoverEvent P v draw .outerCarry
  let ask:=recoverEvent P v carry.prev .outerQueries
  firstPast P v ask.prev ask.payload
theorem firstDone_eq (cut:L=P ++ (k,a)::T)
    (hc : ¬Bad L) (ha:ProjectedSetup.agrees (earlierKeys P) L v)
    (hv:Verified L vk c packet x)
    (hn:0 < n) (hx:Extends L x.opening.core.first.carry.draw a n) :
    firstDone P v x.opening.core.first.carry.draw=firstLog L packet x:=by
  obtain ⟨_,ho⟩:=hv.opening.core.first
  obtain ⟨he,hq⟩:=recovered_carry cut hc ha ho hn hx
  have hz:=firstPast_eq cut hc ha hv (by omega:0 < 4+n) (ho.path.trans hx)
  change recoverEvent P v x.opening.core.first.carry.draw .outerCarry=x.opening.core.first.carry at he
  change recoverEvent P v x.opening.core.first.challenge.draw .outerQueries=x.opening.core.first.challenge at hq
  simp only [firstDone,he,ho.last.parent,hq,ho.first.parent,hz]
def header (S:Scheme) (base:List Ev) (P:Log) (d:Digest) (s:Samples) :=
  ProjectedTerminalDates.start S P (date P d s.root) s base
theorem header_eq (S:Scheme) (base:List Ev) (cut:L=P ++ (k,a)::T)
    (hc : ¬Bad L) {rd:CompactB.Reader} {s:Samples}
    (hs:SampleLog L d rd s)
    (hn:0 < n) (hx:Extends L s.binding a n)
    {j:Fin L.length} (hj:L[j.val].1=rustKey d (pqDomain ++ s.root.toList)) :
    header S base P d s=ProjectedTerminalDates.start S L j.val s base:=by
  subst L
  obtain ⟨he,hlt⟩:=date_eq hc hs hn hx j.isLt hj
  simp only [header,he,ProjectedTerminalDates.start,ProjectedTerminalDates.headEvents,
    ProjectedTerminalSnap.canonical,List.take_append_of_le_length hlt.le]
def secondPast (S:Scheme) (base:List Ev) (P:Log) (v:Past P)
    (R:Outer) (d:Digest) (payload:Bytes):Second :=
  let h:=(walk P d 162).1
  let m:=rewind P v h middleTickets
  let z:=firstDone P v m.1
  let s:=sampled P d payload
  ⟨dg z.sw.payload,z.V,middleInput P v R m.1,m.2,s,header S base P h s⟩
theorem secondPast_eq (S:Scheme) (base:List Ev) (R:Outer)
    (cut:L=P ++ (k,a)::T)
    (hc : ¬Bad L) (ha:ProjectedSetup.agrees (earlierKeys P) L v)
    (hv:Verified L vk c packet x)
    {rd:CompactB.Reader}
    (hf:Fixed L (inputOf (expanded packet) x.front.claim) x.opening.core.first.carry.draw
      middleTickets x.opening.core.middle d)
    (hs:SampleLog L d rd x.opening.core.samples)
    (ho:OpenLog L (inputOf (expanded packet) x.front.claim) .middle
      (dg x.opening.core.switch.payload) x.opening.core.samples.binding rd x.opening.core.second)
    (hn:0 < n) (hx:Extends L x.opening.core.samples.binding a n)
    {j:Fin L.length} (hj:L[j.val].1=rustKey d (pqDomain ++ x.opening.core.samples.root.toList)) :
    secondPast S base P v R x.opening.core.samples.binding x.opening.core.second.challenge.payload =
      secondLog R hv (ProjectedTerminalDates.start S L j.val x.opening.core.samples base):=by
  have hhead:=header_eq S base cut hc hs hn hx hj
  subst L
  obtain ⟨hw,hs'⟩:=recovered_samples hc hs hn hx
  have hx':=hs.path.trans hx
  have hm:=rewind_eq hc ha hf (by omega:0 < 162+n) hx'
  have hx'':=hf.path.1.trans hx'
  have h₀:0 < 2*middleTickets.length+(162+n):=by omega
  have hh:=middleInput_eq R (P:=P) (T:=T) rfl hc ha hv h₀ hx''
  have hz:=firstDone_eq (P:=P) (T:=T) rfl hc ha hv h₀ hx''
  have hp:x.opening.core.second.challenge.payload=byteBlock rd 1312:=ho.data
  simp only [secondPast,hw,hm,hz,hh,hp,hs',hhead,secondLog,firstLog]
end
end Lvm6.ProjectedSwitch
