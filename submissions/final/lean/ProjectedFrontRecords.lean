import ProjectedFrontTickets
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
open ProjectedRow.LogTree.Depth (visit limitReg)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
variable {d:Digest} {i:ℕ} {p:XIR}
open ProjectedLedger
variable {a b c:ℕ} {u t:St} {f:Digest} {pub:Public} {e:Event} {r:Ticket}
attribute [local irreducible] semXIR Lvm.X.rd
def firstPart:=XIR.seq (runR 112) (.seq rewindOpen (runR 162))
def secondPart:=XIR.seq (runE 10) (.seq rewindOpen (.seq eventStep (.seq (runE 11) (back 0))))
def records:=XIR.seq beginWalk (.seq firstPart secondPart)
structure Draws (π:Proof) (L:Log) (m:Mem) (p:Parsed):Prop where
  mid:Captured π L m 296 p.middle
  outer:Captured π L m 322 p.outer.tail
  binding:Held π L m 302 p.switch
  top : ∃ prev d,Record π L m 326 (frontKey prev (logicalFront (restoreMagic π)),d)
theorem Captured.move {m n:Mem} {es:List Event} (h:Captured π L m a es)
    (hf : ∀ k,addr 0≤k→k < addr (a+2)→ rd n k=rd m k):Captured π L n a es :=
  fun j hj => (h j hj).frame fun k hk hk' => hf k
    (by unfold addr at *;omega) (by unfold addr at *;omega)
theorem Draws.move {m n:Mem} {q:Parsed} (h:Draws π L m q)
    (hf : ∀ k,addr 0≤k→k < addr 327→ rd n k=rd m k):Draws π L n q:=by
  obtain ⟨prev,d,ht⟩:=h.top
  exact ⟨h.mid.move (fun k hk hk' => hf k hk (by unfold addr at *;omega)),
    h.outer.move (fun k hk hk' => hf k hk (by unfold addr at *;omega)),
    h.binding.frame (fun k hk hk' => hf k (by unfold addr at *;omega)
      (by unfold addr at *;omega)),
    prev,d,ht.frame (fun k hk hk' => hf k (by unfold addr at *;omega) hk')⟩
theorem first_spec {o:Opening} {reader:Reader} (h:ProjectedRow.Compiled.Admissible x π L)
    (hb : ¬ProjectedTranscript.Bad L)
    (ht:TailLog L o.core.suffix o.core.second.carry.draw o.terminalDraws)
    (hp:SampleLog L d reader o.core.samples)
    (ho:OpenLog L pub .middle (dg o.core.switch.payload) o.core.samples.binding reader o.core.second)
    (hs:Cursor π L s 0 (o.terminalDraws.getD 111 default)) :
    let z:=semXIR (crTape x π L) firstPart s
    Cursor π L z 278 d∧Outside s.M z.M 0 278∧Terminal π L z.M o:=by
  obtain ⟨f,is,hf,he⟩:=ht.tape
  have hz:=rust_last hf (by rw [tail_count];decide)
  rw [tail_count,←he] at hz
  rw [hz] at hs
  obtain ⟨hu,hgu,hu'⟩:=runR_spec h hb hf hs (tail_count _) (by decide)
  obtain ⟨hv,hgv⟩:=rewindOpen_spec h hb ho hu (by decide)
  obtain ⟨js,ha,he'⟩:=hp.tape
  obtain ⟨hw,hgw,hw'⟩:=runR_spec h hb ha hv (terminal_length ..) (by decide)
  have hg:=hgv.join hgw (by decide) (by decide)
  rw [firstPart,semXIR_seq,semXIR_seq]
  refine ⟨hw,hgu.join hg (by decide) (by decide),?_,?_⟩
  · rw [he]
    exact hu'.frame (fun k hk hk' => hg k (by unfold regs addr at *;omega) (.inl hk'))
  rw [he']
  exact hw'
theorem second_spec {q:Parsed} {prev:Digest} (h:ProjectedRow.Compiled.Admissible x π L)
    (hb : ¬ProjectedTranscript.Bad L) (hq:CoreLog L pub prev (logicalFront (restoreMagic π)) q)
    (hm:Fixed L pub q.first.carry.draw middleTickets q.middle d)
    (hs:Cursor π L s 278 d) :
    let z:=semXIR (crTape x π L) secondPart s
    Cursor π L z 327 prev∧Outside s.M z.M 278 327∧Draws π L z.M q:=by
  obtain ⟨f,hf,he⟩:=hq.start
  obtain ⟨_,hop⟩:=hq.first
  obtain ⟨hu,hgu,hmu⟩:=runE_spec h hb hm hs (n:=10) rfl (by decide)
  obtain ⟨hv,hgv⟩:=rewindOpen_spec h hb hop hu (by decide)
  obtain ⟨hw,hgw,hw'⟩:=event_spec h hb hq.bind hv (by decide)
  obtain ⟨hy,hgy,hy'⟩:=runE_spec h hb he hw (n:=11) rfl (by decide)
  obtain ⟨hz,hgz,hz'⟩:=back_spec h hb hy (by decide) hf (off:=0)
    (by simp [frontKey]) (select_front _ hq.size).2
  have hg:=hgy.join hgz (by decide) (by decide)
  have hg':=hgv.join (hgw.join hg (by decide) (by decide)) (by decide) (by decide)
  simp only [secondPart,semXIR_seq]
  refine ⟨hz,hgu.join hg' (by decide) (by decide),?_,?_,?_,⟨prev,f,hz'⟩⟩
  · exact hmu.move (fun k hk hk' => hg' k (by unfold regs addr at *;omega) (.inl hk'))
  · have hc:=hy'.move (n:=(semXIR (crTape x π L) (back 0)
        (semXIR (crTape x π L) (runE 11)
          (semXIR (crTape x π L) eventStep
            (semXIR (crTape x π L) rewindOpen
              (semXIR (crTape x π L) (runE 10) s))))).M)
        (fun k hk hk' => hgz k (by unfold regs addr at *;omega) (.inl hk'))
    intro j hj
    rw [List.length_tail] at hj
    have hh:=hc (j+1) (by omega)
    rw [show 278+2*10+4+2+2*11-2-2*(j+1)=322-2*j by omega] at hh
    simpa only [eventAt,List.getD_eq_getElem?_getD,List.getElem?_tail] using hh
  exact hw'.frame (fun k hk hk' => hg k (by unfold regs addr at *;omega) (.inl hk'))
theorem records_spec {z:Input} {vk:Digest} (h:ProjectedRow.Compiled.Admissible x π L)
    (hb : ¬ProjectedTranscript.Bad L) (hv:Verified L vk x (restoreMagic π) z)
    (hl:location π z=true) (hs:Ready π L s) :
    let t:=semXIR (crTape x π L) records s
    Ready π L t∧Outside s.M t.M 0 327∧Terminal π L t.M z.opening ∧
      Draws π L t.M z.opening.core:=by
  have hlen:=(readFront_spec hv.opening.front).1
  rw [ProjectedFront.size_eq] at hlen
  obtain ⟨hu,hf⟩:=begin_spec (x:=x) hs hlen hl
  obtain ⟨_,_,hm,hp,ho⟩:=hv.opening.core.stage
  obtain ⟨hw,hgw,ht⟩:=first_spec h hb hv.opening.terminal hp ho hu
  obtain ⟨hy,hgy,hr⟩:=second_spec h hb hv.opening.core hm hw
  have hg:=hgw.join hgy (by decide) (by decide)
  simp only [records,semXIR_seq]
  exact ⟨hy.toReady,fun k hk hk' => (hg _ hk hk').trans (hf k hk),
    ht.frame (fun k hk hk' => hgy k (by unfold regs addr at *;omega) (.inl hk')),hr⟩
end Lvm6.ProjectedFront.Tape
