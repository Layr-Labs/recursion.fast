import ProjectedPaidDraws
import ProjectedHistory
import ProjectedSwitchRun

-- ProjectedGame.lean
section
namespace Lvm6.ProjectedScheduleProof
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser ProjectedPending
open ProjectedMatrix ProjectedMatrix.Puncture LeanVM.Parameters
open ProjectedRun (Terms decode PairData)
open Lvm (FE2)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8100
attribute [local irreducible] Fintype.card Finset.univ
structure Game (s:Stage) where
  parity:Tape (reserve s)→Prop
  finish:PairData E2 (s.m+2)→PairData E2 s.m→Prop

namespace Game
variable {s:Stage} (b:Game s)
def at9 (u:PairData E2 (s.m+2)) (p:Tape (5*s.m+4)) (a:Fin 4→Tape 2) (g:Tape 2) (x:E2) (β:E2) (d:Tape 4) (r h:Tape 2) (y:E2):E2→Prop :=
  fun z => b.finish u ⟨p,a,g,x,β,d,r,h,y,z⟩
def at8 (u:PairData E2 (s.m+2)) (p:Tape (5*s.m+4)) (a:Fin 4→Tape 2) (g:Tape 2) (x:E2) (β:E2) (d:Tape 4) (r h:Tape 2):E2→Prop :=
  fun y => admits (b3 s) (b.at9 u p a g x β d r h y)
def at7 (u:PairData E2 (s.m+2)) (p:Tape (5*s.m+4)) (a:Fin 4→Tape 2) (g:Tape 2) (x:E2):E2→Prop :=
  fun β => ∀ d r h, admits (x3 s) (b.at8 u p a g x β d r h)
def at6 (u:PairData E2 (s.m+2)) (p:Tape (5*s.m+4)) (a:Fin 4→Tape 2) (g:Tape 2):E2→Prop :=
  fun x => admits (b2 s) (b.at7 u p a g x)
def at5 (u:PairData E2 (s.m+2)):Tape (5*s.m+4)→Prop :=
  fun p => ∀ a g, admits (x2 s) (b.at6 u p a g)
def at4 (p:Tape (5*(s.m+2)+4)) (a:Fin 4→Tape 2) (g:Tape 2) (x:E2) (β:E2) (d:Tape 4) (r h:Tape 2) (y:E2):E2→Prop :=
  fun z => admits (p2 s) (b.at5 ⟨p,a,g,x,β,d,r,h,y,z⟩)
def at3 (p:Tape (5*(s.m+2)+4)) (a:Fin 4→Tape 2) (g:Tape 2) (x:E2) (β:E2) (d:Tape 4) (r h:Tape 2):E2→Prop :=
  fun y => admits (b1 s) (b.at4 p a g x β d r h y)
def at2 (p:Tape (5*(s.m+2)+4)) (a:Fin 4→Tape 2) (g:Tape 2) (x:E2):E2→Prop :=
  fun β => ∀ d r h, admits (x1 s) (b.at3 p a g x β d r h)
def at1 (p:Tape (5*(s.m+2)+4)) (a:Fin 4→Tape 2) (g:Tape 2):E2→Prop :=
  fun x => admits (b0 s) (b.at2 p a g x)
def at0:Tape (reserve s+(5*(s.m+2)+4))→Prop :=
  fun t => b.parity (fun i => t (Fin.castAdd (5*(s.m+2)+4) i)) ∧
    ∀ a g, admits (x0 s) (b.at1 (fun i => t (Fin.natAdd (reserve s) i)) a g)

abbrev Data (s:Stage):=Terms (reserve s) s.m
def won (f:Data s):Prop :=
  b.parity (decode f.parity) ∧ b.finish (f.early.map FE2.toE2) (f.late.map FE2.toE2)

def cost (f:Data s):ℕ→Move
  | 0 => payField (p0 s) (b.at0)
  | 1 => payDirect (x0 s) (b.at1 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge)
  | 2 => payDirect (b0 s) (b.at2 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge (f.early.map FE2.toE2).xe)
  | 3 => payDirect (x1 s) (b.at3 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge (f.early.map FE2.toE2).xe (f.early.map FE2.toE2).βe (f.early.map FE2.toE2).deltas (f.early.map FE2.toE2).extra (f.early.map FE2.toE2).go)
  | 4 => payDirect (b1 s) (b.at4 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge (f.early.map FE2.toE2).xe (f.early.map FE2.toE2).βe (f.early.map FE2.toE2).deltas (f.early.map FE2.toE2).extra (f.early.map FE2.toE2).go (f.early.map FE2.toE2).xo)
  | 5 => payField (p2 s) (b.at5 (f.early.map FE2.toE2))
  | 6 => payDirect (x2 s) (b.at6 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge)
  | 7 => payDirect (b2 s) (b.at7 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge (f.late.map FE2.toE2).xe)
  | 8 => payDirect (x3 s) (b.at8 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge (f.late.map FE2.toE2).xe (f.late.map FE2.toE2).βe (f.late.map FE2.toE2).deltas (f.late.map FE2.toE2).extra (f.late.map FE2.toE2).go)
  | 9 => payDirect (b3 s) (b.at9 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge (f.late.map FE2.toE2).xe (f.late.map FE2.toE2).βe (f.late.map FE2.toE2).deltas (f.late.map FE2.toE2).extra (f.late.map FE2.toE2).go (f.late.map FE2.toE2).xo)
  | _ => .skip
end Game

variable (s:Stage) (E:Encoder E2 (2^s.m) s.n) (D:Encoder E2 s.n (2^s.m))
    (Ω:Finset (Fin s.n)) (S:State E2 16 (2^s.m) s.n) (ok:Tape (reserve s)→Prop)

def game:Game s where
  parity:=ok
  finish:=complete s E D Ω S
theorem game_start:admits (p0 s) (game s E D Ω S ok).at0↔chain s E D Ω S ok:=Iff.rfl
end
end Lvm6.ProjectedScheduleProof
end

-- ProjectedPlayed.lean
section
namespace Lvm6.ProjectedScheduleProof
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser ProjectedPending
open ProjectedMatrix ProjectedMatrix.Puncture LeanVM.Parameters
open ProjectedRun (Terms decode PairData)
open Lvm (FE2)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8100
attribute [local irreducible] Fintype.card Finset.univ
namespace Game
def tickets (s:Stage):=[p0 s,x0 s,b0 s,x1 s,b1 s,p2 s,x2 s,b2 s,x3 s,b3 s]
def data (s:Stage) (es:List ProjectedParser.Event):Data s :=
  Terms.fields es (reserve s) s.m
variable {s:Stage} {L:Log} {plan:Decide} {pub:Public} {d last:Digest}
  {b:Game s} {f:Data s}
structure Played (plan:Decide) (L:Log) (b:Game s) (es:List ProjectedParser.Event):Prop where
  h0:assigned plan L (p0 s) (es.getD 0 ⟨.packing,[],0,default,default,default,[]⟩) (b.cost (data s es) 0)
  h1:assigned plan L (x0 s) (es.getD 1 ⟨.packing,[],0,default,default,default,[]⟩) (b.cost (data s es) 1)
  h2:assigned plan L (b0 s) (es.getD 2 ⟨.packing,[],0,default,default,default,[]⟩) (b.cost (data s es) 2)
  h3:assigned plan L (x1 s) (es.getD 3 ⟨.packing,[],0,default,default,default,[]⟩) (b.cost (data s es) 3)
  h4:assigned plan L (b1 s) (es.getD 4 ⟨.packing,[],0,default,default,default,[]⟩) (b.cost (data s es) 4)
  h5:assigned plan L (p2 s) (es.getD 5 ⟨.packing,[],0,default,default,default,[]⟩) (b.cost (data s es) 5)
  h6:assigned plan L (x2 s) (es.getD 6 ⟨.packing,[],0,default,default,default,[]⟩) (b.cost (data s es) 6)
  h7:assigned plan L (b2 s) (es.getD 7 ⟨.packing,[],0,default,default,default,[]⟩) (b.cost (data s es) 7)
  h8:assigned plan L (x3 s) (es.getD 8 ⟨.packing,[],0,default,default,default,[]⟩) (b.cost (data s es) 8)
  h9:assigned plan L (b3 s) (es.getD 9 ⟨.packing,[],0,default,default,default,[]⟩) (b.cost (data s es) 9)
theorem at_fields (f:Data s) (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9:ProjectedParser.Event)
    (hc:acceptable plan L) (h:admits (p0 s) b.at0)
    (hv0:Valid L pub d (p0 s) e0)
    (hp0:e0.payload.length < 2^64)
    (ha0:assigned plan L (p0 s) e0 (b.cost f 0))
    (he0:(decode f.tape)=limb e0 (reserve s+(5*(s.m+2)+4)))
    (hv1:Valid L pub e0.draw (x0 s) e1)
    (hp1:e1.payload.length < 2^64)
    (ha1:assigned plan L (x0 s) e1 (b.cost f 1))
    (he1:(f.early.map FE2.toE2).xe=ProjectedCoins.scalarValue e1.draw)
    (hv2:Valid L pub e1.draw (b0 s) e2)
    (hp2:e2.payload.length < 2^64)
    (ha2:assigned plan L (b0 s) e2 (b.cost f 2))
    (he2:(f.early.map FE2.toE2).βe=ProjectedCoins.scalarValue e2.draw)
    (hv3:Valid L pub e2.draw (x1 s) e3)
    (hp3:e3.payload.length < 2^64)
    (ha3:assigned plan L (x1 s) e3 (b.cost f 3))
    (he3:(f.early.map FE2.toE2).xo=ProjectedCoins.scalarValue e3.draw)
    (hv4:Valid L pub e3.draw (b1 s) e4)
    (hp4:e4.payload.length < 2^64)
    (ha4:assigned plan L (b1 s) e4 (b.cost f 4))
    (he4:(f.early.map FE2.toE2).βo=ProjectedCoins.scalarValue e4.draw)
    (hv5:Valid L pub e4.draw (p2 s) e5)
    (hp5:e5.payload.length < 2^64)
    (ha5:assigned plan L (p2 s) e5 (b.cost f 5))
    (he5:(f.late.map FE2.toE2).pts=limb e5 (5*s.m+4))
    (hv6:Valid L pub e5.draw (x2 s) e6)
    (hp6:e6.payload.length < 2^64)
    (ha6:assigned plan L (x2 s) e6 (b.cost f 6))
    (he6:(f.late.map FE2.toE2).xe=ProjectedCoins.scalarValue e6.draw)
    (hv7:Valid L pub e6.draw (b2 s) e7)
    (hp7:e7.payload.length < 2^64)
    (ha7:assigned plan L (b2 s) e7 (b.cost f 7))
    (he7:(f.late.map FE2.toE2).βe=ProjectedCoins.scalarValue e7.draw)
    (hv8:Valid L pub e7.draw (x3 s) e8)
    (hp8:e8.payload.length < 2^64)
    (ha8:assigned plan L (x3 s) e8 (b.cost f 8))
    (he8:(f.late.map FE2.toE2).xo=ProjectedCoins.scalarValue e8.draw)
    (hv9:Valid L pub e8.draw (b3 s) e9)
    (hp9:e9.payload.length < 2^64)
    (ha9:assigned plan L (b3 s) e9 (b.cost f 9))
    (he9:(f.late.map FE2.toE2).βo=ProjectedCoins.scalarValue e9.draw)
    : b.won f:=by
  have h0:b.at0 (decode f.tape):=by
    rw [he0]
    exact paidField (A:=b.at0) hc hv0 hp0 (by cases s <;> rfl) ha0 h
  unfold at0 at h0
  simp only [decode,Terms.parity_tape,Terms.pts_tape] at h0
  have h1:b.at1 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge (f.early.map FE2.toE2).xe:=by
    rw [he1]
    exact paidDirect (A:=b.at1 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge) hc hv1 hp1 ha1 (h0.2 (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge)
  have h2:b.at2 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge (f.early.map FE2.toE2).xe (f.early.map FE2.toE2).βe:=by
    rw [he2]
    exact paidDirect (A:=b.at2 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge (f.early.map FE2.toE2).xe) hc hv2 hp2 ha2 h1
  have h3:b.at3 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge (f.early.map FE2.toE2).xe (f.early.map FE2.toE2).βe (f.early.map FE2.toE2).deltas (f.early.map FE2.toE2).extra (f.early.map FE2.toE2).go (f.early.map FE2.toE2).xo:=by
    rw [he3]
    exact paidDirect (A:=b.at3 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge (f.early.map FE2.toE2).xe (f.early.map FE2.toE2).βe (f.early.map FE2.toE2).deltas (f.early.map FE2.toE2).extra (f.early.map FE2.toE2).go) hc hv3 hp3 ha3 (h2 (f.early.map FE2.toE2).deltas (f.early.map FE2.toE2).extra (f.early.map FE2.toE2).go)
  have h4:b.at4 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge (f.early.map FE2.toE2).xe (f.early.map FE2.toE2).βe (f.early.map FE2.toE2).deltas (f.early.map FE2.toE2).extra (f.early.map FE2.toE2).go (f.early.map FE2.toE2).xo (f.early.map FE2.toE2).βo:=by
    rw [he4]
    exact paidDirect (A:=b.at4 (f.early.map FE2.toE2).pts (f.early.map FE2.toE2).ae (f.early.map FE2.toE2).ge (f.early.map FE2.toE2).xe (f.early.map FE2.toE2).βe (f.early.map FE2.toE2).deltas (f.early.map FE2.toE2).extra (f.early.map FE2.toE2).go (f.early.map FE2.toE2).xo) hc hv4 hp4 ha4 h3
  have h5:b.at5 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts:=by
    rw [he5]
    exact paidField (A:=b.at5 (f.early.map FE2.toE2)) hc hv5 hp5 (by cases s <;> rfl) ha5 h4
  have h6:b.at6 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge (f.late.map FE2.toE2).xe:=by
    rw [he6]
    exact paidDirect (A:=b.at6 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge) hc hv6 hp6 ha6 (h5 (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge)
  have h7:b.at7 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge (f.late.map FE2.toE2).xe (f.late.map FE2.toE2).βe:=by
    rw [he7]
    exact paidDirect (A:=b.at7 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge (f.late.map FE2.toE2).xe) hc hv7 hp7 ha7 h6
  have h8:b.at8 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge (f.late.map FE2.toE2).xe (f.late.map FE2.toE2).βe (f.late.map FE2.toE2).deltas (f.late.map FE2.toE2).extra (f.late.map FE2.toE2).go (f.late.map FE2.toE2).xo:=by
    rw [he8]
    exact paidDirect (A:=b.at8 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge (f.late.map FE2.toE2).xe (f.late.map FE2.toE2).βe (f.late.map FE2.toE2).deltas (f.late.map FE2.toE2).extra (f.late.map FE2.toE2).go) hc hv8 hp8 ha8 (h7 (f.late.map FE2.toE2).deltas (f.late.map FE2.toE2).extra (f.late.map FE2.toE2).go)
  have h9:b.at9 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge (f.late.map FE2.toE2).xe (f.late.map FE2.toE2).βe (f.late.map FE2.toE2).deltas (f.late.map FE2.toE2).extra (f.late.map FE2.toE2).go (f.late.map FE2.toE2).xo (f.late.map FE2.toE2).βo:=by
    rw [he9]
    exact paidDirect (A:=b.at9 (f.early.map FE2.toE2) (f.late.map FE2.toE2).pts (f.late.map FE2.toE2).ae (f.late.map FE2.toE2).ge (f.late.map FE2.toE2).xe (f.late.map FE2.toE2).βe (f.late.map FE2.toE2).deltas (f.late.map FE2.toE2).extra (f.late.map FE2.toE2).go (f.late.map FE2.toE2).xo) hc hv9 hp9 ha9 h8
  exact ⟨h0.1,h9⟩

theorem from_head (es:List ProjectedParser.Event) :
    decode (data s es).tape = limb (es.getD 0 ⟨.packing,[],0,default,default,default,[]⟩)
      (reserve s+(5*(s.m+2)+4)):=by
  rw [data,Terms.tape_fields]
  exact funext fun _ => ProjectedRun.expand_eq _

theorem from_tail (es:List ProjectedParser.Event) :
    ((data s es).late.map FE2.toE2).pts =
      limb (es.getD 5 ⟨.packing,[],0,default,default,default,[]⟩) (5*s.m+4):=by
  funext i
  simp only [data,Terms.fields,PairData.fields,PairData.map,Function.comp_apply,
    ProjectedRun.store_id,limb,Nat.zero_add]
  exact ProjectedRun.expand_eq _

theorem result {es:List ProjectedParser.Event}
    (hc:acceptable plan L) (h:admits (p0 s) b.at0)
    (hf:Fixed L pub d (tickets s) es last) (ha:Played plan L b es) :
    b.won (data s es):=by
  have hhead:=from_head (s:=s) es
  have htail:=from_tail (s:=s) es
  unfold tickets at hf
  obtain _|⟨e0,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv0,hp0,hf⟩:=hf
  obtain _|⟨e1,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv1,hp1,hf⟩:=hf
  obtain _|⟨e2,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv2,hp2,hf⟩:=hf
  obtain _|⟨e3,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv3,hp3,hf⟩:=hf
  obtain _|⟨e4,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv4,hp4,hf⟩:=hf
  obtain _|⟨e5,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv5,hp5,hf⟩:=hf
  obtain _|⟨e6,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv6,hp6,hf⟩:=hf
  obtain _|⟨e7,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv7,hp7,hf⟩:=hf
  obtain _|⟨e8,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv8,hp8,hf⟩:=hf
  obtain _|⟨e9,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv9,hp9,hf⟩:=hf
  refine at_fields _ e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 hc h
    hv0 (short_event _ hp0) ha.h0 hhead
    hv1 (short_event _ hp1) ha.h1 (ProjectedRun.direct_eq e1.draw)
    hv2 (short_event _ hp2) ha.h2 (ProjectedRun.direct_eq e2.draw)
    hv3 (short_event _ hp3) ha.h3 (ProjectedRun.direct_eq e3.draw)
    hv4 (short_event _ hp4) ha.h4 (ProjectedRun.direct_eq e4.draw)
    hv5 (short_event _ hp5) ha.h5 htail
    hv6 (short_event _ hp6) ha.h6 (ProjectedRun.direct_eq e6.draw)
    hv7 (short_event _ hp7) ha.h7 (ProjectedRun.direct_eq e7.draw)
    hv8 (short_event _ hp8) ha.h8 (ProjectedRun.direct_eq e8.draw)
    hv9 (short_event _ hp9) ha.h9 (ProjectedRun.direct_eq e9.draw)
end Game
end
end Lvm6.ProjectedScheduleProof
end

-- ProjectedPlay.lean
section
namespace Lvm6.ProjectedScheduleProof
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser ProjectedPending
open ProjectedMatrix ProjectedMatrix.Puncture LeanVM.Parameters
open ProjectedRun (Terms decode)
open Lvm (FE2)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8100
attribute [local irreducible] Fintype.card Finset.univ
namespace Game
open Lvm.FS (Bytes)
variable {s:Stage} {L:Log} {plan:Decide} {pub:Public} {d last:Digest}
    {b:Game s} {es:List ProjectedParser.Event}
abbrev Start (s:Stage) := ∀ P:Log,Past P→Digest→Game s
def request (b:Game s) (es:List ProjectedParser.Event) (msg:Bytes) (i:ℕ) :=
  let e:ProjectedParser.Event:=⟨.packing,msg,0,default,default,default,[]⟩
  b.cost (data s (es ++ [e])) i
def chooseAt (x:Start s) (i:ℕ) (P:Log) (v:Past P) (prev:Digest) (msg:Bytes) :=
  let h:=rewind P v prev ((tickets s).take i)
  request (x P v h.1) h.2 msg i
def agreesWith (plan:Decide) (x:Start s):Prop :=
  ∀ (i:ℕ) (t:Ticket),(tickets s)[i]? = some t →
    ∀ P v prev msg,plan P v t prev msg=chooseAt x i P v prev msg
def stable (x:Start s) (L:Log) (d:Digest) (b:Game s):Prop :=
  ∀ {P T:Log} {q:ByteArray} {r:Digest} {n:ℕ} {v:Past P},
    L=P ++ (q,r)::T→ProjectedSetup.agrees (earlierKeys P) L v →
    0 < n→Extends L d r n→x P v d=b
theorem one {x:Start s} {t:Ticket} {e:ProjectedParser.Event}
    {i:ℕ} {pre:List ProjectedParser.Event}
    (hc : ¬Bad L) (hr:agreesWith plan x) (hs:stable x L d b)
    (ht:(tickets s)[i]? = some t)
    (he:Valid L pub last t e)
    (hf:Fixed L pub d ((tickets s).take i) pre last)
    (ha:request b pre e.payload i=b.cost (data s es) i) :
    assigned plan L t e (b.cost (data s es) i):=by
  intro P T cut v hv
  have hx:=hf.path.1.trans he.path
  have hn:0 < 2 * ((tickets s).take i).length + 2:=by omega
  have hb:=hs cut hv hn hx
  subst L
  have hrew:=rewind_eq hc hv hf (by decide:0 < 2) he.path
  rw [he.parent,hr i t ht,chooseAt]
  simp only [hrew,hb,ha]
theorem complete {x:Start s}
    (hc : ¬Bad L) (hr:agreesWith plan x) (hs:stable x L d b)
    (hf:Fixed L pub d (tickets s) es last):Played plan L b es:=by
  unfold tickets at hf
  obtain _|⟨e0,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv0,hp0,hf⟩:=hf
  obtain _|⟨e1,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv1,hp1,hf⟩:=hf
  obtain _|⟨e2,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv2,hp2,hf⟩:=hf
  obtain _|⟨e3,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv3,hp3,hf⟩:=hf
  obtain _|⟨e4,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv4,hp4,hf⟩:=hf
  obtain _|⟨e5,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv5,hp5,hf⟩:=hf
  obtain _|⟨e6,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv6,hp6,hf⟩:=hf
  obtain _|⟨e7,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv7,hp7,hf⟩:=hf
  obtain _|⟨e8,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv8,hp8,hf⟩:=hf
  obtain _|⟨e9,es⟩:=es
  · exact False.elim hf
  obtain ⟨hv9,hp9,hf⟩:=hf
  constructor
  · exact one (es:=e0::e1::e2::e3::e4::e5::e6::e7::e8::e9::es) (i:=0) (pre:=[]) (t:=p0 s) (e:=e0)
      (pub:=pub) (last:=d) hc hr hs rfl hv0 rfl
      (by simp only [request,cost])
  · exact one (es:=e0::e1::e2::e3::e4::e5::e6::e7::e8::e9::es) (i:=1) (pre:=[e0]) (t:=x0 s) (e:=e1)
      (pub:=pub) (last:=e0.draw) hc hr hs rfl hv1 ⟨hv0,hp0,rfl⟩
      (by simp only [request,cost,data,Terms.fields,ProjectedRun.PairData.fields,ProjectedRun.PairData.map,Nat.reduceAdd,List.cons_append,List.nil_append,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some])
  · exact one (es:=e0::e1::e2::e3::e4::e5::e6::e7::e8::e9::es) (i:=2) (pre:=[e0,e1]) (t:=b0 s) (e:=e2)
      (pub:=pub) (last:=e1.draw) hc hr hs rfl hv2 ⟨hv0,hp0,⟨hv1,hp1,rfl⟩⟩
      (by simp only [request,cost,data,Terms.fields,ProjectedRun.PairData.fields,ProjectedRun.PairData.map,Nat.reduceAdd,List.cons_append,List.nil_append,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some])
  · exact one (es:=e0::e1::e2::e3::e4::e5::e6::e7::e8::e9::es) (i:=3) (pre:=[e0,e1,e2]) (t:=x1 s) (e:=e3)
      (pub:=pub) (last:=e2.draw) hc hr hs rfl hv3 ⟨hv0,hp0,⟨hv1,hp1,⟨hv2,hp2,rfl⟩⟩⟩
      (by simp only [request,cost,data,Terms.fields,ProjectedRun.PairData.fields,ProjectedRun.PairData.map,Nat.reduceAdd,List.cons_append,List.nil_append,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some])
  · exact one (es:=e0::e1::e2::e3::e4::e5::e6::e7::e8::e9::es) (i:=4) (pre:=[e0,e1,e2,e3]) (t:=b1 s) (e:=e4)
      (pub:=pub) (last:=e3.draw) hc hr hs rfl hv4 ⟨hv0,hp0,⟨hv1,hp1,⟨hv2,hp2,⟨hv3,hp3,rfl⟩⟩⟩⟩
      (by simp only [request,cost,data,Terms.fields,ProjectedRun.PairData.fields,ProjectedRun.PairData.map,Nat.reduceAdd,List.cons_append,List.nil_append,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some])
  · exact one (es:=e0::e1::e2::e3::e4::e5::e6::e7::e8::e9::es) (i:=5) (pre:=[e0,e1,e2,e3,e4]) (t:=p2 s) (e:=e5)
      (pub:=pub) (last:=e4.draw) hc hr hs rfl hv5 ⟨hv0,hp0,⟨hv1,hp1,⟨hv2,hp2,⟨hv3,hp3,⟨hv4,hp4,rfl⟩⟩⟩⟩⟩
      (by simp only [request,cost,data,Terms.fields,ProjectedRun.PairData.fields,Nat.reduceAdd,List.cons_append,List.nil_append,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some])
  · exact one (es:=e0::e1::e2::e3::e4::e5::e6::e7::e8::e9::es) (i:=6) (pre:=[e0,e1,e2,e3,e4,e5]) (t:=x2 s) (e:=e6)
      (pub:=pub) (last:=e5.draw) hc hr hs rfl hv6 ⟨hv0,hp0,⟨hv1,hp1,⟨hv2,hp2,⟨hv3,hp3,⟨hv4,hp4,⟨hv5,hp5,rfl⟩⟩⟩⟩⟩⟩
      (by simp only [request,cost,data,Terms.fields,ProjectedRun.PairData.fields,ProjectedRun.PairData.map,Nat.reduceAdd,List.cons_append,List.nil_append,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some])
  · exact one (es:=e0::e1::e2::e3::e4::e5::e6::e7::e8::e9::es) (i:=7) (pre:=[e0,e1,e2,e3,e4,e5,e6]) (t:=b2 s) (e:=e7)
      (pub:=pub) (last:=e6.draw) hc hr hs rfl hv7 ⟨hv0,hp0,⟨hv1,hp1,⟨hv2,hp2,⟨hv3,hp3,⟨hv4,hp4,⟨hv5,hp5,⟨hv6,hp6,rfl⟩⟩⟩⟩⟩⟩⟩
      (by simp only [request,cost,data,Terms.fields,ProjectedRun.PairData.fields,ProjectedRun.PairData.map,Nat.reduceAdd,List.cons_append,List.nil_append,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some])
  · exact one (es:=e0::e1::e2::e3::e4::e5::e6::e7::e8::e9::es) (i:=8) (pre:=[e0,e1,e2,e3,e4,e5,e6,e7]) (t:=x3 s) (e:=e8)
      (pub:=pub) (last:=e7.draw) hc hr hs rfl hv8 ⟨hv0,hp0,⟨hv1,hp1,⟨hv2,hp2,⟨hv3,hp3,⟨hv4,hp4,⟨hv5,hp5,⟨hv6,hp6,⟨hv7,hp7,rfl⟩⟩⟩⟩⟩⟩⟩⟩
      (by simp only [request,cost,data,Terms.fields,ProjectedRun.PairData.fields,ProjectedRun.PairData.map,Nat.reduceAdd,List.cons_append,List.nil_append,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some])
  · exact one (es:=e0::e1::e2::e3::e4::e5::e6::e7::e8::e9::es) (i:=9) (pre:=[e0,e1,e2,e3,e4,e5,e6,e7,e8]) (t:=b3 s) (e:=e9)
      (pub:=pub) (last:=e8.draw) hc hr hs rfl hv9 ⟨hv0,hp0,⟨hv1,hp1,⟨hv2,hp2,⟨hv3,hp3,⟨hv4,hp4,⟨hv5,hp5,⟨hv6,hp6,⟨hv7,hp7,⟨hv8,hp8,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩
      (by simp only [request,cost,data,Terms.fields,ProjectedRun.PairData.fields,ProjectedRun.PairData.map,Nat.reduceAdd,List.cons_append,List.nil_append,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some])
theorem settled {x:Start s}
    (hc:acceptable plan L) (hr:agreesWith plan x) (hs:stable x L d b)
    (hf:Fixed L pub d (tickets s) es last)
    (h:admits (p0 s) b.at0):b.won (data s es) :=
  result hc h hf (complete hc.1 hr hs hf)
end Game
end
end Lvm6.ProjectedScheduleProof
end

