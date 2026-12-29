import ProjectedFrontRewind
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
def eventStep:=XIR.seq (back 0) (back 6)
def runE (n:ℕ):=countLoop n eventStep
structure Held (π:Proof) (L:Log) (m:Mem) (a:ℕ) (e:Event):Prop where
  nonce:Record π L m a (coinKey e.seed e.nonce,e.draw)
  seed : ∃ lo hi tag prev,
    Record π L m (a+1) (seedKey lo hi tag prev e.payload,e.seed)
  exts:List.Forall₂ (fun k d => (k,d)∈L) (keys e.ticket e.draw) e.extensions
theorem Held.frame {m n:Mem} (h:Held π L m a e)
    (hf : ∀ i,addr a≤ i→i < addr (a+2)→ rd n i=rd m i) :
    Held π L n a e:=by
  obtain ⟨lo,hi,tag,prev,hp⟩:=h.seed
  exact ⟨h.nonce.frame (fun i hi hj => hf i hi (by unfold addr at *;omega)),
    ⟨lo,hi,tag,prev,hp.frame (fun i hk hj => hf i (by unfold addr at *;omega) hj)⟩,h.exts⟩
theorem Held.dec (h:Held π L s.M a e):Held π L (decS 239 s).M a e :=
  h.frame fun _ hi _ => rd_decS (by unfold addr at hi;omega) _
theorem event_spec (h:ProjectedRow.Compiled.Admissible x π L) (hb : ¬ProjectedTranscript.Bad L)
    (he:Valid L pub d r e) (hs:Cursor π L s a e.draw) (ha:a+2≤400) :
    let z:=semXIR (crTape x π L) eventStep s
    Cursor π L z (a+2) d∧Outside s.M z.M a (a+2)∧Held π L z.M a e:=by
  obtain ⟨hu,hf,hr⟩:=back_spec h hb hs (by omega) he.nonce (off:=0) (by simp) (coin_parent ..)
  obtain ⟨hv,hg,hq⟩:=back_spec h hb hu (by omega) he.seed (off:=6) (by rw [seed_size];omega)
    (seed_parent ..)
  rw [eventStep,semXIR_seq]
  exact ⟨hv,hf.join hg (by omega) (by omega),hg.earlier hr (by omega),⟨_,_,_,_,hq⟩,
    by rw [he.step];exact he.expanded⟩
def Captured (π:Proof) (L:Log) (m:Mem) (high:ℕ) (es:List Event):Prop :=
  ∀ j,j < es.length→Held π L m (high-2*j) (eventAt es j)
theorem event_iter (h:ProjectedRow.Compiled.Admissible x π L) (hb : ¬ProjectedTranscript.Bad L)
    {ts:List Ticket} {es:List Event} (he:Fixed L pub d ts es f)
    (hs:Cursor π L s a f) (ha:a+2*es.length≤400) :
    let z:=iterL (semXIR (crTape x π L) eventStep) 239 es.length s
    Cursor π L z (a+2*es.length) d∧Outside s.M z.M a (a+2*es.length) ∧
      Captured π L z.M (a+2*es.length-2) es:=by
  induction es generalizing d ts with
  | nil =>
    cases ts with
    | nil =>
      change d=f at he
      subst d
      exact ⟨hs,fun _ _ _ => rfl,by simp [Captured]⟩
    | cons => exact False.elim he
  | cons e es ih =>
    cases ts with
    | nil => exact False.elim he
    | cons t ts =>
      rw [List.length_cons] at ha ⊢
      obtain ⟨hu,hf,hr⟩:=ih he.2.2 (by omega)
      obtain ⟨hv,hg,hh⟩:=event_spec h hb he.1 hu (by omega)
      rw [iterL_succ',show a+2*(es.length+1)=a+2*es.length+2 by omega,Nat.add_sub_cancel]
      refine ⟨hv.dec,(hf.join hg (by omega) (by omega)).dec,?_⟩
      intro j hj
      rw [List.length_cons] at hj
      cases j with
      | zero => exact hh.dec
      | succ j =>
        have heq:a+2*es.length-2*(j+1)=a+2*es.length-2-2*j:=by omega
        rw [heq]
        exact ((hr j (by omega)).frame (fun k hk hk' => hg k
          (by unfold regs addr at *;omega) (.inl (by unfold addr at *;omega)))).dec
theorem fixed_len {ts:List Ticket} {es:List Event} (he:Fixed L pub d ts es f) :
    es.length=ts.length:=by
  have hp:=congrArg List.length he.path.2
  rwa [List.length_map] at hp
theorem runE_spec (h:ProjectedRow.Compiled.Admissible x π L) (hb : ¬ProjectedTranscript.Bad L)
    {ts:List Ticket} {es:List Event} (he:Fixed L pub d ts es f)
    (hs:Cursor π L s a f) {n:ℕ} (hn:ts.length=n) (ha:a+2*n≤400) :
    let z:=semXIR (crTape x π L) (runE n) s
    Cursor π L z (a+2*n) d∧Outside s.M z.M a (a+2*n) ∧
      Captured π L z.M (a+2*n-2) es:=by
  have hh:=(fixed_len he).trans hn
  rw [←hh] at ha ⊢
  obtain ⟨heq,hi,hz,hf⟩:=loop_spec (I:=crTape x π L) (p:=eventStep) hs.toReady
    (by omega:es.length < 2^64)
  obtain ⟨ht,hg,hr⟩:=event_iter h hb he (hs.change hi hz hf) ha
  rw [runE,heq]
  exact ⟨ht,fun k hk h' => (hg _ hk h').trans (hf _ (by unfold regs at hk;omega)),hr⟩
def rewindOpen:=XIR.seq eventStep eventStep
theorem rewindOpen_spec (h:ProjectedRow.Compiled.Admissible x π L)
    (hb : ¬ProjectedTranscript.Bad L) {stage:Stage} {o:Opened} {root:Digest} {reader:Reader}
    (he:OpenLog L pub stage root d reader o)
    (hs:Cursor π L s a o.carry.draw) (ha:a+4≤400) :
    let z:=semXIR (crTape x π L) rewindOpen s
    Cursor π L z (a+4) d∧Outside s.M z.M a (a+4):=by
  obtain ⟨hu,hf,_⟩:=event_spec h hb he.last hs (by omega)
  obtain ⟨hv,hg,_⟩:=event_spec h hb he.first hu (by omega)
  rw [rewindOpen,semXIR_seq]
  exact ⟨hv,hf.join hg (by omega) (by omega)⟩
theorem rust_last {ps:List Bytes} {is:List (Fin L.length)} (he:rustTrace L d ps is f)
    (hp:0 < ps.length):(answers L is).getD (ps.length-1) default=f:=by
  induction ps generalizing is d with
  | nil => exact False.elim (Nat.not_lt_zero _ hp)
  | cons b ps ih =>
    cases is with
    | nil => exact False.elim he
    | cons i is =>
      cases ps with
      | nil =>
        cases is with
        | nil => exact he.2
        | cons => exact False.elim he.2
      | cons b ps => exact ih he.2 (by simp)
def beginWalk:=XIR.seq initialise (.blk [.const 253 (toWord (addr 0))])
theorem begin_spec {z:Input} (hs:Ready π L s) (hlen:4242≤π.size)
    (hl:location π z=true) :
    let t:=semXIR (crTape x π L) beginWalk s
    Cursor π L t 0 (z.opening.terminalDraws.getD 111 default) ∧
    ∀ k,regs≤k→ rd t.M k=rd s.M k:=by
  let I:=crTape x π L
  have hh:=initialise_sem (x:=x) (L:=L) hs.inv hlen hl
  have hu:=hs.step (I:=I) initialise_wf (fun _ hk => initialise_no (by omega))
  have hw:WF (.blk [.const 253 (toWord (addr 0))]):=by simp [WF,Prim.dst]
  have hv:=hu.step (I:=I) hw (by intro k hk;simp [Writes,Prim.dst];omega)
  have hlow:Lo beginWalk:=by
    simp +decide [beginWalk,initialise,recoverWord,joinedWord,maskWord,readAt,atShift,Lo,Prim.dst]
  refine ⟨?_,hframe _ _ _ hlow⟩
  rw [beginWalk,semXIR_seq]
  refine ⟨hv,fun j hj => (Lvm.X.frame _ _ _ hw hu.inv _ (by unfold regs;omega)
    (by simp [Writes,Prim.dst];omega)).trans (hh j hj),?_⟩
  rw [semXIR]
  simp only [runPrims,List.foldl,Prim.run]
  exact rd_set_self ((by decide:253 < regs).trans_le hu.inv.1)
end Lvm6.ProjectedFront.Tape
