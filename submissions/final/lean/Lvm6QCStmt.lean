import Lvm6QKStmt
import Lvm6Whir
import Lvm6WhirE2
import Lvm6Ring
import Lvm6AsmRing
import Lvm6WhirPos
import Lvm6WhirLanes
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)
inductive OEv where
  | b (l:LEv)
  | c (ht wd:ℕ)
  | o (rows:List (List (Option ℕ)))
  deriving DecidableEq,Repr
def lw (M:Mem):Option ℕ→K
  | none => 0
  | some a => lk M a
def rowsOf (M:Mem) (rows:List (List (Option ℕ))):List (List K):=rows.map (·.map (lw M))
def OEvM (M:Mem):OEv→Ev→Prop
  | .b l,e => EvM M l e
  | .c ht wd,.commit ht' wd' _ => ht'=ht∧wd'=wd
  | .o rows,.query rs => rs=rowsOf M rows
  | _,_ => False
def OEvMatch (M:Mem) (lay:List OEv) (evs:List Ev):Prop:=List.Forall₂ (OEvM M) lay evs
def PowLayO (M:Mem) (lay:List OEv):Prop :=
  ∀ a g,OEv.b (LEv.d a g)∈lay→kToNat (lk M (a + 2)) < 2 ^ (64 - g)
def HarO {α β:Type} (gate:Cell) (g:BM α) (prog:VerifierProgram β) (lay:List OEv)
    (Rep:Mem→α→β→Prop):Prop :=
  ∀ (c:Ctx) (M:Mem),gate.val M=1→HsA c M g fun o ↦
    PowLayO M lay → ∀ evs,OEvMatch M lay evs → ∃ out,prog.after evs=some (.ret out)∧Rep M o out
def bl (l:List LEv):List OEv:=l.map OEv.b
def wdOf (_:ℕ):ℕ:=32
def openStride (lev:Level):ℕ:=lev.leafB / 8 + 5 + 13 * (lev.ht - lev.lv)
def openRow (lev:Level) (wd b k:ℕ):List (Option ℕ) :=
  List.replicate (wd - lev.leafB / 8) none ++
    (List.range (lev.leafB / 8)).map fun j ↦ some (b + k * (5 + lev.leafB / 8) + j)
def openRows (lev:Level) (wd b t:ℕ):List (List (Option ℕ)) :=
  (List.range t).map (openRow lev wd b)
def layRound (g a:ℕ):List OEv:=bl (layItems [.E 4,.G g,.D 1] a)
def layRounds (g:ℕ):ℕ→ℕ→List OEv
  | 0,_ => []
  | ℓ + 1,a => layRound g a ++ layRounds g ℓ (a + 27)
def tailOpenAt (nh ko kq lvN a:ℕ):ℕ:=a + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 + 10 + 9 * (kq + 1)
def layTail (nh ko kq t:ℕ) (lev:Level) (wdI ht wd lvN gO gQ a:ℕ):List OEv :=
  let a1:=a + 2 * nh
  let a2:=a1 + 9 + 4 * 2 ^ lvN
  bl (layItems [.E nh] a) ++ [.b (.d a1 0)] ++ [.c ht wd] ++ [.b (.d a2 0)] ++
    bl (layItems [.G gO,.D ko,.E 1,.G gQ,.D (kq + 1)] (a2 + 9)) ++
    [.o (openRows lev wdI (tailOpenAt nh ko kq lvN a - 4) t)]
def layRing (g a:ℕ):List OEv:=bl (layItems [.G g,.D 16] a)
def layRing6 (g a:ℕ):List OEv:=[.b (.d a 0)] ++ bl (layItems [.G g,.D 32] (a + 9))
structure RndC where
  u₀:C2
  w:C2
  c₀:C2
  c₁:C2
  α:C2
  β:C2
def RndRep (M:Mem) (o:RndC) (r:Whir.Rnd E2):Prop :=
  ev2 M o.u₀=r.u₀∧ev2 M o.w=r.w∧ev2 M o.c₀=r.c₀∧ev2 M o.c₁=r.c₁ ∧
    ev2 M o.α=r.α∧ev2 M o.β=r.β
def RndsRep (M:Mem) (o:List RndC) (rs:List (Whir.Rnd E2)):Prop :=
  List.Forall₂ (RndRep M) o rs
structure TailOutC where
  hi:List C2
  z:List C2
  y:C2
  ps:List Cell
  lam:C2
  c:List C2
def posOf (M:Mem) (ps:List Cell):List ℕ:=ps.map fun x ↦ kToNat (kv M x)
def TailRep {ko t n:ℕ} (M:Mem) (o:TailOutC) (out:Whir.TailOut E2 ko t n):Prop :=
  o.hi.map (ev2 M)=out.hi∧o.z.map (ev2 M)=List.ofFn out.z∧ev2 M o.y=out.y ∧
    posOf M o.ps=List.ofFn (fun k ↦ (out.ps k:ℕ))∧ev2 M o.lam=out.lam ∧
    o.c.map (ev2 M)=List.ofFn out.c
def LevelRep {ko t n:ℕ} (M:Mem) (o:List RndC × TailOutC)
    (out:List (Whir.Rnd E2) × Whir.TailOut E2 ko t n):Prop :=
  RndsRep M o.1 out.1∧TailRep M o.2 out.2
structure RingC where
  f:List C2
  g:List C2
  lam:C2
def RingRep (M:Mem) (o:RingC) (out:List E2 × List E2 × E2):Prop :=
  o.f.map (ev2 M)=out.1∧o.g.map (ev2 M)=out.2.1∧ev2 M o.lam=out.2.2
structure RingPhC where
  ft:List C2
  gt:List C2
  fs:List C2
  gs:List C2
  lam:C2
  val:C2
def RingPhRep (sl:List SliceClaim) (st:List StackClaim6) (M:Mem) (o:RingPhC)
    (out:StackClaim6):Prop :=
  out=claimOf6 sl st (((o.ft.map (ev2 M),o.gt.map (ev2 M)),(o.fs.map (ev2 M),o.gs.map (ev2 M))),
    ev2 M o.lam)∧ev2 M o.val=out.2
def PosOK {n t kq:ℕ} (pos:(Fin (kq + 1)→E2)→Fin t→Fin n)
    (G:(Fin (kq + 1)→C2)→Cell→BM (List Cell)):Prop :=
  ∀ (c:Ctx) (M:Mem) (ds:Fin (kq + 1)→C2) (gate:Cell),gate.val M=1 →
    HsA c M (G ds gate) fun ps ↦ posOf M ps=List.ofFn fun k ↦ (pos (fun j ↦ ev2 M (ds j)) k:ℕ)
def ValsAt {n t:ℕ} (c:Ctx) (M:Mem)
    (vals:List E2→(Fin t→Fin n)→List (List K)→Fin t→E2)
    (G:List C2→List Cell→List (List (Option ℕ))→Cell→BM (List C2)):Prop :=
  ∀ (hi:List C2) (ps:List Cell) (rows:List (List (Option ℕ))) (gate:Cell),gate.val M=1 →
    HsA c M (G hi ps rows gate) fun cs ↦ ∀ p:Fin t→Fin n,
      posOf M ps=List.ofFn (fun k ↦ (p k:ℕ)) →
        cs.map (ev2 M)=List.ofFn (vals (hi.map (ev2 M)) p (rowsOf M rows))
def PosE2Stmt (G:ℕ→ℕ→(kq:ℕ)→ℕ→(Fin (kq + 1)→C2)→Cell→BM (List Cell)):Prop :=
  ∀ (h c kq t:ℕ) (hc:0 < c) (ht:t≤(kq + 1) * c),c * h≤128→h≤64 →
    PosOK (Whir.posE2 h c (kq + 1) t hc ht) (G h c kq t)
def ValsEStmt (G:Bool→ℕ→ℕ→ℕ→List RndC→List C2→List Cell→List (List (Option ℕ)) →
    Cell→BM (List C2)):Prop :=
  ∀ (z:Bool) (h ℓ κ:ℕ) (hh:h≤64) (t:ℕ) (c:Ctx) (M:Mem) (rc:List RndC)
    (rs:List (Whir.Rnd E2)),RndsRep M rc rs →
      ValsAt (t:=t) c M (Whir.valsE z h ℓ κ hh rs) (G z h ℓ κ rc)
def RoundHarStmt (G:ℕ→ℕ→Cell→BM RndC):Prop :=
  ∀ g,g≤64 → ∀ (a:ℕ) (gate:Cell),
    HarO gate (G g a gate) (Whir.roundP Whir.chalE2 g) (layRound g a) RndRep
def RoundsHarStmt (G:ℕ→ℕ→ℕ→Cell→BM (List RndC)):Prop :=
  ∀ g,g≤64 → ∀ (ℓ a:ℕ) (gate:Cell),
    HarO gate (G g ℓ a gate) (Whir.roundsP Whir.chalE2 g ℓ) (layRounds g ℓ a) RndsRep
def TailHarStmt {n n' m':ℕ} (L:Whir.TailIface E2 n n' m')
    (G:((Fin (L.kq + 1)→C2)→Cell→BM (List Cell)) →
      (List C2→List Cell→List (List (Option ℕ))→Cell→BM (List C2)) →
      Level→ℕ→ℕ→ℕ→Cell→BM TailOutC):Prop :=
  ∀ (vals:List E2→(Fin L.t→Fin n)→List (List K)→Fin L.t→E2) posG valsG,
    PosOK L.pos posG→(∀ c M,ValsAt c M vals valsG) →
    ∀ (ht wd i gO gQ:ℕ),gO≤64→gQ≤64 → ∀ (lev:Level) (wdI lvN a:ℕ) (gate:Cell),
      HarO gate (G posG valsG lev wdI lvN a gate) (Whir.tailP L Whir.chalE2 ht wd i gO gQ vals)
        (layTail L.nh L.ko L.kq L.t lev wdI ht wd lvN gO gQ a) TailRep
def LevelHarStmt {n n' m':ℕ} (L:Whir.TailIface E2 n n' m')
    (G:((Fin (L.kq + 1)→C2)→Cell→BM (List Cell)) →
      (List RndC→List C2→List Cell→List (List (Option ℕ))→Cell→BM (List C2)) →
      ℕ→ℕ→Level→ℕ→ℕ→ℕ→Cell→BM (List RndC × TailOutC)):Prop :=
  ∀ (vals:List (Whir.Rnd E2)→List E2→(Fin L.t→Fin n)→List (List K)→Fin L.t→E2)
    posG valsG,PosOK L.pos posG →
    (∀ c M rc rs,RndsRep M rc rs→ValsAt c M (vals rs) (valsG rc)) →
    ∀ (g ht wd i gO gQ ℓ:ℕ),g≤64→gO≤64→gQ≤64 →
    ∀ (lev:Level) (wdI lvN a:ℕ) (gate:Cell),
      HarO gate (G posG valsG g ℓ lev wdI lvN a gate)
        (Whir.levelP Whir.chalE2 L g gO gQ ht wd i ℓ vals)
        (layRounds g ℓ a ++ layTail L.nh L.ko L.kq L.t lev wdI ht wd lvN gO gQ (a + 27 * ℓ))
        LevelRep
def RingHarStmt (G:ℕ→ℕ→Cell→BM RingC):Prop :=
  ∀ g,g≤64 → ∀ (a:ℕ) (gate:Cell),
    HarO gate (G g a gate) (Ring.ringProg g) (layRing g a) RingRep
def RingPhaseHarStmt (G:ℕ→List C2→List C2→List C2→ℕ→Cell→BM RingPhC):Prop :=
  ∀ (sh:Shape) (sl:List SliceClaim) (st:List StackClaim6),ringOK sh sl →
    st.length + 2≤sh.J₀ → ∀ (svT svS vs:List C2) (a:ℕ) (gate:Cell),
      HarO gate (G sh.gRing svT svS vs a gate) (ringPhase6 sh sl st) (layRing6 sh.gRing a)
        fun M o out ↦ sl.map (fun c ↦ List.ofFn c.s)=[svT.map (ev2 M),svS.map (ev2 M)] →
          st.map (·.2)=vs.map (ev2 M)→RingPhRep sl st M o out
def RingValStmt (G:List C2→List C2→List C2→C2→List C2→Cell→BM C2):Prop :=
  ∀ (c:Ctx) (M:Mem) (sv f g:List C2) (lam:C2) (vs:List C2) (gate:Cell),
    gate.val M=1→vs.length + 1≤P18.J₀ →
    HsA c M (G sv f g lam vs gate) fun o ↦ ∀ (μ:ℕ) (r off:List E2) (cs:List Ring.Claim),
      cs.map (·.2)=vs.map (ev2 M) →
        ev2 M o=(Ring.stackClaim μ r (sv.map (ev2 M)) off cs
          (f.map (ev2 M),g.map (ev2 M),ev2 M lam)).2
def RingTargetStmt (G:List C2→List C2→List C2→Cell→BM C2):Prop :=
  ∀ (c:Ctx) (M:Mem) (sv f g:List C2) (gate:Cell),gate.val M=1 →
    HsA c M (G sv f g gate) fun o ↦
      ev2 M o=Ring.ringTarget Ring.genE2 (sv.map (ev2 M)) (f.map (ev2 M)) (g.map (ev2 M))
def BatchValStmt (G:C2→List C2→Cell→BM C2):Prop :=
  ∀ (c:Ctx) (M:Mem) (lam:C2) (vs:List C2) (gate:Cell),gate.val M=1 →
    vs.length≤P18.J₀ →
    HsA c M (G lam vs gate) fun o ↦ ev2 M o=dotF (powersF (ev2 M lam) vs.length) (vs.map (ev2 M))
def RingWeightStmt (G:List C2→List C2→List C2→List C2→Cell→BM C2):Prop :=
  ∀ (c:Ctx) (M:Mem) (r r' f g:List C2) (gate:Cell),gate.val M=1 →
    HsA c M (G r r' f g gate) fun o ↦
      ev2 M o=Ring.ringWeight (r.map (ev2 M)) (r'.map (ev2 M))
        (Ring.ringCoefficients (f.map (ev2 M)) (g.map (ev2 M)))
end Lvm6.QC
