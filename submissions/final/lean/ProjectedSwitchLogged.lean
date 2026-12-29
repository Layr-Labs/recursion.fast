import ProjectedSwitchCheck
namespace Lvm6.ProjectedRun
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminal (fromProjected readProjected fromProjected_eq)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open Lvm6.V (FClaim fe2OfAns)
open ProjectedSwitch (Outer Middle)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
open ProjectedTranscript ProjectedFront
noncomputable section
variable {cfg:Config} {R:Outer} {r:Middle}
  {A:Fin (2^22)→Fin 3→Digest} {B:Fin (2^21)→Digest}
  {L:Log} {vk c:Digest} {packet:ByteArray} {x:Input}
  {pub:Public} {prev:Digest} {o:Opening}
def block (n:ℕ) (e:Event):Fin n→Digest:=fun i => e.extensions.getD i.val default
theorem block_eq {d:Digest} {t:Ticket} {e:Event} {n:ℕ}
    (h:Valid L pub d t e) (hn:(layout t).2=n):e.extensions=List.ofFn (block n e):=by
  have hl:e.extensions.length=n:=h.expanded.length_eq.symm.trans ((keys_length ..).trans hn)
  apply List.ext_getElem
  · simp only [List.length_ofFn,hl]
  intro i hi hj
  simp only [block,List.getElem_ofFn,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    Option.getD_some]
def firstTape (q:Parsed):ProjectedSwitch.Tape:=block 5 q.first.challenge
def lastTape (q:Parsed):ProjectedSwitch.Last.Tape:=block 3 q.second.challenge
theorem auth₀ (h:ParsedLog L pub prev packet o) :
    Authenticated L .outer pub.root (List.ofFn (firstTape o.core)) o.core.first.rows:=by
  obtain ⟨_,ha⟩:=h.core.first
  have hh:=h.authentication.1
  rw [block_eq (n:=5) ha.first rfl] at hh
  exact hh
theorem auth₁ (h:ParsedLog L pub prev packet o) :
    Authenticated L .middle (Lvm.FS.dg o.core.switch.payload) (List.ofFn (lastTape o.core))
      o.core.second.rows:=by
  obtain ⟨_,_,_,_,ha⟩:=h.core.stage
  have hh:=h.authentication.2
  rw [block_eq (n:=3) ha.first rfl] at hh
  exact hh
def fromFront (R:Outer) (x:Input) (h:ParsedLog L pub prev packet x.opening)
    (Y:ProjectedPack.WireWord) (V:ProjectedSwitch.Partial) :=
  handoff x.opening.core x.front.claim R Y V (auth₀ h)
theorem accept_logged (hc:Aligned cfg A B R r) (hs:Setup L A B)
    (h:ParsedLog L pub prev packet x.opening)
    (Y:ProjectedPack.WireWord) (V:ProjectedSwitch.Partial) :
    accept cfg x=terminalCheck x.opening r (fromFront R x h Y V) (auth₁ h) :=
  accept_eq hc hs x Y V (auth₀ h) (auth₁ h)
theorem run_logged (hc:Aligned cfg A B R r) (hs:Setup L A B)
    (h:(verifyWith (accept cfg) vk c packet).runLog L=some true) :
    ∃ x,∃ hv:Verified L vk c packet x,∀ Y V,
      terminalCheck x.opening r (fromFront R x hv.opening Y V) (auth₁ hv.opening)=true:=by
  obtain ⟨x,hv,he⟩:=verifyWith_logged h
  exact ⟨x,hv,fun Y V => (accept_logged hc hs hv.opening Y V).symm.trans he⟩
theorem setup_of_oracle (H:ByteArray→Digest)
    (hl : ∀ q d,(q,d)∈L→d=H q) :
    Setup L (fun i j => H (setupKey .outer i.val j.val))
      (fun i => H (setupKey .middle i.val 0)) :=
  ⟨fun _ _ _ h => hl _ _ h,fun _ _ h => hl _ _ h⟩
end
end Lvm6.ProjectedRun
