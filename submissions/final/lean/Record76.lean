import OpeningTrace76GridData
import Evidence76
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674 Packed674.Wire Columns14.Reader
open Trial.Entry.Opening Trial.Entry.Opening.Trace Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Opening76Domain (Live points)
open Lvm6.Balanced.Table (Assignment)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
structure Record76 (L : Log) where
  o : Transport.Opening
  p : PrefixData
  s : Initial.Data
  f : ByteArray
  z : NS
  r : Capture.Result
  v : Pending
  u : Sequence
  a : Pairs
  b : Pairs
  i : Fin L.length
  j : Fin L.length
  k : Fin L.length
variable {L : Log} {vk stmt : Digest} {pi : Proof} {t : Checked}
def Record76.weight (d : Record76 L) :=
  BEEP.frontWeight (Bridge.placed (allTerms d.r)) d.v.eq.lambda.toE2
def Record76.message (d : Record76 L) (X : Coordinates) :=
  Route.message X .first (L.take (d.i.val+1)) d.s.cap d.s.samples
structure Record76.Valid (d : Record76 L) (t : Checked) (vk stmt : Digest) (pi : Proof) : Prop where
  transport : Transport.decode (pi.extract 0 (pi.size-59)) = some d.o
  prefixOk : Initial.recover stmt pi L = some (d.p,d.s)
  body : recoverBody stmt pi L = some (d.p,d.s,patch d.o.data (d.v.high.extract 1024 1168))
  left : d.p.left.size = 7
  right : d.p.right.size = 4
  hdr : Transcript.front vk stmt (pi.extract 0 (pi.size-59)) = some d.f
  grid : BEEP.Grid.Trace L d.f (Transcript.start d.s) d.z
    (Columns14.Internal.schedule.flatMap BEEP.Grid.atoms)
  cap : Capture.shared (DynamicMatrix.evaluate t.val d.p.left d.p.right) d.f d.z.acc.reverse =
    some (d.r,[])
  shape : Capture.shape d.r
  batch : ∃ g w, Success L (takeBytes 48) (initialCursor d.o d.z.st) d.u.answers g ∧
    Success L (group 4) g d.v.eq.lambda w
  blocks : d.u.Observed L d.s (Capture.target stmt d.f d.r) d.v d.a d.b
  seed : d.u.first.seed.query = Initial.question (pi.extract 0 (pi.size-59)) d.p.state
  root₀ : Auth.RootEntry .first L d.s.cap d.i
  root₁ : Auth.RootEntry .middle L d.u.j.next.1 d.j
  root₂ : Auth.RootEntry .last L d.u.k.next.1 d.k
  tail : ∃ c result stop hist,
    Auth.Openings L .last d.u.k.next.1 d.v.cs (tailPoly d.v.high) c result stop ∧
    DrawAt L .last d.u.k.next.1 d.v.cs c hist ∧ terminalAt hist = tailPoly d.v.high
  tests : ∀ x ∈ d.v.samples, terminalCheck x (tailPoly d.v.high) = true
  chain : d.u.Chain L d.o d.s (Capture.target stmt d.f d.r) d.v d.a d.b d.z.st
  front : d.weight (view d.a d.b d.v) = d.v.eq.required.toE2
structure Record76.Guarded (d : Record76 L) : Prop where
  first : highBlock d.u.d.high 0 = true
  mid : highBlock d.u.e.high 0 = true
  last : highBlock d.v.high 1552 = true
  tagged : d.v.high.size = 1616 ∧ ∃ st tag, (digestBytes st ++ d.v.high,tag) ∈ L ∧ digestBytes tag = d.o.tag
theorem guarded_record_of_accept (clean : ¬FullBad L) (special : isS pi = true) (final : Cert.isB pi = true)
    (ok : (verify t.val vk stmt pi).runLog L = some true) :
    ∃ d : Record76 L, d.Valid t vk stmt pi ∧ d.Guarded := by
  obtain ⟨o,p,s,f,z,r,v,c,tag,a,b,ho,hp,hf,tr,_,cap,shape,run,len,_,gt,checks,mem,same,last,eq⟩ :=
    accepted special final ok
  have body := restore clean ho hp len mem same
  obtain ⟨u,g,w,result,stop,hist,ha,hg,blocks,gd,ge,seed,auth,draw,poly,chain⟩ :=
    run.sequence hp tr len mem last
  obtain ⟨_,_,_,_,_,_,auth₀,draw₀,_⟩ := blocks.seen₀
  obtain ⟨_,_,_,_,_,_,auth₁,draw₁,_⟩ := blocks.seen₁
  obtain ⟨i,r₀⟩ := draw₀.root_entry auth₀ clean
  obtain ⟨j,r₁⟩ := draw₁.root_entry auth₁ clean
  obtain ⟨k,r₂⟩ := draw.root_entry auth clean
  rw [verify,V_S _ _ _ _ special,branches,dispatch,ite_eq_left final] at ok
  obtain ⟨q,y,hq,hl,hr,_⟩ := Initial.recover_complete ok
  rw [hp] at hq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hq)
  exact ⟨⟨o,p,s,f,z,r,v,u,a,b,i,j,k⟩,⟨ho,hp,body,hl,hr,hf,tr,cap,shape,⟨g,w,ha,hg⟩,
    blocks,seed,r₀,r₁,r₂,⟨_,result,stop,hist,auth,draw,poly⟩,checks,chain,eq⟩,gd,ge,gt,len,c.st,tag,mem,same⟩
theorem record_of_accept (clean : ¬FullBad L) (special : isS pi = true) (final : Cert.isB pi = true)
    (ok : (verify t.val vk stmt pi).runLog L = some true) :
    ∃ d : Record76 L, d.Valid t vk stmt pi := by
  obtain ⟨d,h,_⟩ := guarded_record_of_accept clean special final ok
  exact ⟨d,h⟩
end
end Trial.Entry.Public
