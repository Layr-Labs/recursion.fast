import ProjectedWorkerCertificate
import ProjectedWitnessLoop
import ProjectedFrontWitness
import LogDepth
import ProjectedFuel
import ProjectedFrontOutput

-- ProjectedEntry.lean
section
namespace Lvm6.ProjectedWorker.Entry
open RecursionFast Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open CompactB ProjectedRow.LogTree Lvm6.Hybrid.Decoder
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def start:XIR := .seq locateLog (.input 248 255)
theorem fixed:Fixed start 17 0 17:=by
  exact ⟨⟨wf_init,by simp [WF]⟩,fun _ _ _ => ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩,
    fun _ => rfl,fun _ => rfl,rfl⟩
variable {c:Digest} {π:Proof} {L:Log} {s:St}
private theorem wf_parseIR (pz:Nat):WF (parseIR pz) :=
  (wf_extIRWith (pz:=pz) (dec := .blk []) (by simp [WF])).1
def parsed (inp:List Word):St :=
  semXIR inp.toArray (parseIR 0) (semXIR inp.toArray (parseIR pz6F)
    (initSt (XB.mem6B + mpwX * inp.length)))
def ready (c:Digest) (π:Proof) (L:Log):St :=
  let inp:=extractorInput c π L
  semXIR inp.toArray start (parsed inp)
theorem launch (c:Digest) {π:Proof} (L:Log) (hs:Inv s.M)
    (hπ:π.size≤8*outCap) :
    let t:=semXIR (extractorInput c π L).toArray start s
    Ptr (pos π) t∧rd t.M 248=toWord L.length:=by
  let I:=(extractorInput c π L).toArray
  let u:=semXIR I locateLog s
  have hu:Ptr (pos π) u:=init_sem c L hs hπ
  have hc:248 < u.M.size:=lt_of_lt_of_le (by decide:248 < regs) hu.1.1
  have hp:pos π < 2^64:=(pos_le hπ).trans_lt (by decide)
  rw [start,semXIR_seq]
  change Ptr (pos π) (semXIR I (.input 248 255) u)∧rd (semXIR I (.input 248 255) u).M 248=_
  refine ⟨⟨inv_sem I (P:=.input 248 255) (by simp [WF]) hu.1,?_⟩,?_⟩
  · rw [semXIR];simp only
    exact (rd_set_ne (by decide:248≠255)).trans hu.2
  rw [semXIR];simp only
  rw [rd_set_self hc,hu.2,toNat_toWord hp]
  unfold I
  rw [getD_toArray]
  exact tape_getD_posL4 c π L rfl
theorem initial (c:Digest) {π:Proof} (L:Log) (hπ:π.size≤8*outCap) :
    let s:=ready c π L
    Ptr (pos π) s∧rd s.M 248=toWord L.length ∧
    s.M.size=XB.mem6B + mpwX * (extractorInput c π L).length ∧
    s.o = #[] ∧ ∀ i,regs≤ i→ rd s.M i=0:=by
  let inp:=extractorInput c π L
  have hp:Inv (parsed inp).M :=
    inv_sem _ (wf_parseIR _) (inv_sem _ (wf_parseIR _) (inv_initSt
      (Nat.le_add_right_of_le (by decide:regs≤XB.mem6B))))
  obtain ⟨hr,hL⟩:=launch c L hp hπ
  refine ⟨hr,hL,?_,?_,?_⟩
  · simp only [ready,parsed,size_sem,initSt_M,size_runPrims,Array.size_replicate]
  · simp only [ready,parsed,sem_o _ _ _ (by rfl:hasOut start=false),parse_o,initSt_o]
  intro i hi
  have low:Lo start:=by simp +decide [start,locateLog,readAt,Lo]
  rw [ready,hframe _ _ _ low _ hi,parsed,hframe _ _ _ (lo_parseIR _) _ hi,
    hframe _ _ _ (lo_parseIR _) _ hi,initSt_M]
  simp (disch:=first | decide | (unfold regs at hi;omega)) only
    [initPs,runPrims_cons,runPrims_nil,Prim.run,cOne,cBase,cRed,c63,rd_set_ne]
  simp [rd,Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
  split <;> rfl
theorem route (d:XIR) (hS:isS π=true) (hpos:0 < π.size) (hlt:π.size < pz6F) :
    Eden XB.mem6B mpwX (extIRU2C Cert.DD (.seq start d)) c π L =
      decodeWit (semXIR (extractorInput c π L).toArray d (ready c π L)).o.toList:=by
  rw [Eden,den]
  set inp:=extractorInput c π L
  have hreg:regs≤XB.mem6B:=by decide
  have h0:Inv (initSt (XB.mem6B + mpwX * inp.length)).M:=inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5:=Lvm6.W.parse_isK pz6F inp.toArray _ h0
  have hz5:=parse_regs pz6F inp.toArray _ h0
  have h1:=inv_sem inp.toArray (wf_parseIR pz6F) h0
  have hzB:=parse_regs 0 inp.toArray _ h1
  have hb0:π.data[0]? = some sByte:=by
    have hg:π.data.getD 0 0=sByte:=by simpa [isS] using hS
    change 0 < π.data.size at hpos
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5:inp.toArray.getD 5 0 &&& 0xFF=kindS:=by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte,getD_toArray,Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ:inp.toArray.getD 4 0=toWord π.size:=by rw [getD_toArray,tape_getD4]
  have hZ6 : ¬ inp.toArray.getD 4 0=BitVec.ofNat 64 pz6F:=by
    intro h
    have e:=congrArg BitVec.toNat (hZ.symm.trans h)
    change (toWord π.size).toNat=(toWord pz6F).toNat at e
    rw [toNat_toWord (hlt.trans (by decide)),toNat_toWord (by decide:pz6F < 2^64)] at e
    exact hlt.ne e
  have hZ0 : ¬ inp.toArray.getD 4 0=BitVec.ofNat 64 0:=by
    intro h
    have e:=congrArg BitVec.toNat (hZ.symm.trans h)
    change (toWord π.size).toNat=0 at e
    rw [toNat_toWord (hlt.trans (by decide))] at e
    exact hpos.ne' e
  rw [ite_eq_left hK5] at hk5
  rw [ite_eq_right hZ6] at hz5
  rw [ite_eq_right hZ0] at hzB
  rw [extIRU2C,semXIR_seq,semXIR_ite,ite_eq_right (by rw [hk5];decide),decUIR2C,
    semXIR_ite,ite_eq_left hz5,elseBC,semXIR_seq,semXIR_ite,ite_eq_left hzB,semXIR_seq]
  rfl
theorem witness {d:XIR} {m:ProjectedPack.Message}
    (hS:isS π=true) (hpos:0 < π.size) (hlt:π.size < pz6F)
    (hw:(semXIR (extractorInput c π L).toArray d (ready c π L)).o.toList =
      witWords (ProjectedFront.witness π m)) :
    Eden XB.mem6B mpwX (extIRU2C Cert.DD (.seq start d)) c π L =
      some (ProjectedFront.witness π m):=by
  rw [route d hS hpos hlt,hw]
  exact XB.decodeWit_witOfB _ _
end Lvm6.ProjectedWorker.Entry
end

-- ProjectedCore.lean
section
namespace Lvm6.ProjectedWorker.Core
open RecursionFast Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open CompactB ProjectedRow.LogTree Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open ProjectedOuterRecovery ProjectedFront ProjectedCumulative ProjectedContract
open ProjectedTranscript ProjectedSetup
open ProjectedTerminalSnap (LastLayout)
open Lvm.Bip (BadOff)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def wrap (p:XIR):=XIR.seq Entry.start (.seq p (.seq Pairs.convert Tape.node))
structure Budget (p:XIR) (fuel rate size:ℕ):Prop where
  wf:WF p
  bounds : ∀ c π L s,W.InDomW c π L→Ptr (pos π) s →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length p s
  price : ∀ t,cost p t≤fuel + rate*t
  zero : ∀ t,outs p t=0
  space:sizeIR p≤size
variable {p q:XIR} {a b c₁ d e f₁:ℕ}
theorem Budget.thenFixed (hp:Budget p a b c₁) (hq:Fixed q d 0 e) :
    Budget (.seq p q) (a+d+1) b (c₁+e+1):=by
  refine ⟨⟨hp.wf,hq.wf⟩,fun x π L s h hs => ⟨hp.bounds x π L s h hs,hq.loops _ _ _⟩,
    ?_,?_,?_⟩
  · intro t;rw [cost,hq.cost_eq];have:=hp.price t;omega
  · intro t;rw [outs,hp.zero,hq.outs_eq]
  rw [sizeIR,hq.size_eq];have:=hp.space;omega
theorem Budget.chain (hp:Budget p a b c₁) (hq:Budget q d e f₁) (hk : ¬Writes p 255) :
    Budget (.seq p q) (a+d+1) (b+e) (c₁+f₁+1):=by
  refine ⟨⟨hp.wf,hq.wf⟩,?_,?_,?_,?_⟩
  · intro x π L s h hs
    exact ⟨hp.bounds x π L s h hs,hq.bounds x π L _ h (preserve _ _ hs hp.wf hk)⟩
  · intro t;rw [cost,Nat.add_mul];have:=hp.price t;have:=hq.price t;omega
  · intro t;rw [outs,hp.zero,hq.zero]
  rw [sizeIR];have:=hp.space;have:=hq.space;omega
theorem Budget.complete (hp:Budget p a b c₁) (h₁:a≤281406127603491)
    (h₂:b≤64000) (h₃:c₁≤586443) :
    Fuel.Checked (wrap p)∧sizeIR (wrap p)≤722064:=by
  refine ⟨⟨⟨Entry.fixed.wf,hp.wf,Pairs.fixed.wf,Tape.wf_node⟩,?_,?_,?_⟩,?_⟩
  · intro x π L s hπ he ht hi _
    refine ⟨Entry.fixed.loops _ _ _,hp.bounds _ _ _ _ ⟨hπ,he,ht⟩ (Entry.launch x L hi hπ).1,
      Pairs.fixed.loops _ _ _,boundsOk_of_noLoopT' Tape.noLoop_node _⟩
  · intro t
    rw [wrap,cost,cost,cost,Entry.fixed.cost_eq,Pairs.fixed.cost_eq]
    have:=hp.price t;have:=Tape.cost_node t
    have hbt:=Nat.mul_le_mul_right t h₂
    omega
  · intro t
    rw [wrap,outs,outs,outs,Entry.fixed.outs_eq,Pairs.fixed.outs_eq,hp.zero]
    simp only [Nat.zero_add]
    exact (Tape.outs_node t).trans (by decide)
  rw [wrap,sizeIR,sizeIR,sizeIR,Entry.fixed.size_eq,Pairs.fixed.size_eq]
  have:=Tape.size_node;have:=hp.space
  omega
variable {L:Log} {π:Proof} {c vk:Digest} {z:Input} {m:ProjectedPack.Message}
def recovered (p:XIR) (c:Digest) (π:Proof) (L:Log) (m:ProjectedPack.Message) :=
  Dense.Result (semXIR (extractorInput c π L).toArray p (Entry.ready c π L)).M
    (ProjectedOuterRecovery.pad (Lanes.message m))
attribute [local irreducible] semXIR Pairs.convert Entry.ready Tape.node
theorem Budget.decodes (hp:Budget p a b c₁) (hS:isS π=true)
    (hpos:0 < π.size) (hlt:π.size < pz6F) (hv:Verified L vk c (restoreMagic π) z)
    (hD:W.InDomW c π L) (hr:recovered p c π L m) :
    Eden XB.mem6B mpwX (extIRU2C Cert.DD (wrap p)) c π L=some (witness π m):=by
  let s:=Entry.ready c π L
  let inp:=extractorInput c π L
  let u:=semXIR inp.toArray p s
  let v:=semXIR inp.toArray Pairs.convert u
  obtain ⟨hs,_,hroom,ho,_⟩:=Entry.initial c L hD.1
  change s.o = #[] at ho
  have hu:Inv u.M:=inv_sem inp.toArray hp.wf hs.1
  have hs':2^34≤u.M.size:=by
    unfold u s;rw [size_sem,hroom]
    exact Nat.le_add_right _ _
  have h₀:u.o = #[]:=by
    have h:=outs_le (I:=inp.toArray) inp.length p s hp.wf hs.1 (hp.bounds c π L _ hD hs)
    rw [hp.zero,ho] at h
    exact Array.eq_empty_of_size_eq_zero (Nat.eq_zero_of_le_zero h)
  have h₁:v.o = #[]:=by
    have h:=outs_le (I:=inp.toArray) inp.length Pairs.convert u Pairs.fixed.wf hu
      (Pairs.fixed.loops _ _ _)
    rw [Pairs.fixed.outs_eq,h₀] at h
    exact Array.eq_empty_of_size_eq_zero (Nat.eq_zero_of_le_zero h)
  have hn:=(ProjectedParser.readFront_spec hv.opening.front).1
  rw [ProjectedFront.size_eq] at hn
  rw [wrap,Entry.route _ hS hpos hlt,semXIR_seq,semXIR_seq]
  have hh:Tape.SlotsReady v.M (stackOf m):=Pairs.convert_sem inp.toArray hu hs' hr
  have hv':Inv v.M:=inv_sem inp.toArray Pairs.fixed.wf hu
  have hvs:2^34≤v.M.size:=by unfold v;rw [size_sem];exact hs'
  exact Tape.node_decodes c π L v m hn hv' hvs hh h₁
def Recover (hg:V.guard6=true) (vk:Digest) {S:Scheme}
    (g:Both→ProjectedTerminalBank.Plan S) (f:Decisions) (p:XIR):Prop :=
  ∀ (L:Log) (c:Digest) (π:Proof) (z:Input),
    L.length≤logCap → ¬ BadOff L → ∀ t,Coverage hg vk g f L t →
    Verified L vk c (restoreMagic π) z→fast_accept z=true→location π z=true →
      ∃ m,Rel (accV projection vk) c (witness π m)∧(W.InDomW c π L→ recovered p c π L m)
theorem Budget.merge {hg:V.guard6=true} {S:Scheme}
    {g:Both→ProjectedTerminalBank.Plan S} {f:Decisions}
    (hp:Budget p a b c₁) (hm:Recover hg vk g f p) :
    Final.ProjectedMerge hg vk g f (wrap p):=by
  intro L c π z hL ho t hc hS _ hpos hlt hv ha hloc
  obtain ⟨m,he,hr⟩:=hm L c π z hL ho t hc hv ha hloc
  exact ⟨witness π m,fun hd => hp.decodes hS hpos hlt hv hd (hr hd),he⟩
theorem Budget.certify (hp:Budget p a b c₁) (h₁:a≤281406127603491)
    (h₂:b≤64000) (h₃:c₁≤586443)
    (hr : ∀ (hg:V.guard6=true) (vk:Digest),∃ (S:Scheme)
      (g:Both→ProjectedTerminalBank.Plan S) (f:Decisions),LastLayout S∧Recover hg vk g f p) :
    CertificateR Fuel.claim (Fuel.prover (wrap p)):=by
  obtain ⟨hd,hsize⟩:=hp.complete h₁ h₂ h₃
  apply Fuel.certify hd hsize
  intro hg vk
  obtain ⟨S,g,f,hs,hm⟩:=hr hg vk
  exact ⟨S,g,f,hs,hp.merge hm⟩
end Lvm6.ProjectedWorker.Core
end
