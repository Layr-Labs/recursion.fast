import ProjectedChoice
import ProjectedPackStage
import ProjectedSwitch
import ProjectedProbePair
import LvmNovelBasis
namespace Lvm6.ProjectedScheduleProof
open ProjectedLedger ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset ProjectedScalar
open ProjectedScalar.Probe ProjectedScalar.Gain ProjectedScalar.SoundFold
open ProjectedRun ProjectedRun.PairData
open LeanVM.Protocol.Whir (bitsEquiv)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
attribute [local irreducible] Fintype.card Finset.univ
def admits {α:Type} [Fintype α] (t:Ticket) (P:α→Prop):Prop :=
  ∃ S:Finset α,fraction S≤raw t ∧ ∀ x∉S,P x
def p0:Stage→Ticket | .outer => .outerP0 | .middle => .middleP0
def x0:Stage→Ticket | .outer => .outerX0 | .middle => .middleX0
def b0:Stage→Ticket | .outer => .outerB0 | .middle => .middleB0
def x1:Stage→Ticket | .outer => .outerX1 | .middle => .middleX1
def b1:Stage→Ticket | .outer => .outerB1 | .middle => .middleB1
def p2:Stage→Ticket | .outer => .outerP2 | .middle => .middleP2
def x2:Stage→Ticket | .outer => .outerX2 | .middle => .middleX2
def b2:Stage→Ticket | .outer => .outerB2 | .middle => .middleB2
def x3:Stage→Ticket | .outer => .outerX3 | .middle => .middleX3
def b3:Stage→Ticket | .outer => .outerB3 | .middle => .middleB3
abbrev Tape (p:ℕ):=Fin p→E2
abbrev Reports:=Fin 4→Fin 2→E2
def reserveFee:Stage→ℚ | .outer => parity | .middle => 0
theorem split (s:Stage):raw (p0 s)=pairPrice s 0 + reserveFee s:=by
  cases s
  · rfl
  · exact (add_zero _).symm
theorem schedule (s:Stage) :
    raw (x0 s)=scalarPrice s 0 ∧ raw (b0 s)=batchPrice s 0 ∧
    raw (x1 s)=scalarPrice s 1 ∧ raw (b1 s)=batchPrice s 1 ∧
    raw (p2 s)=pairPrice s 2 ∧ raw (x2 s)=scalarPrice s 2 ∧
    raw (b2 s)=batchPrice s 2 ∧ raw (x3 s)=scalarPrice s 3 ∧
    raw (b3 s)=batchPrice s 3:=by cases s <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
def exit {k:ℕ} (s:Stage) (E:Encoder E2 k s.n) (D:Encoder E2 s.n k)
    (e:Fin k ≃ (Fin s.m→Bool)) (Ω:Finset (Fin s.n)) (S:State E2 16 k s.n)
    (T:State E2 2 k s.n) (fold:Group E2 16 s.n→Group E2 2 s.n)
    (p:Draws E2 s.m 5) (a:Fin 5→Tape 2) (g:Tape 2) (x β:E2):Prop :=
  ∀ u:Table E2 s.m,s.threshold≤(child (terminalRow E e Ω T) x u).card →
    ProjectedScalar.dot (stepWeight p (weightRow e T 0) (weightRow e T 1) x β) u
      = stepTarget T.σ a g x β →
    repaired E D e Ω s.agreement s.loss S T fold x u
variable (s:Stage) (E:Encoder E2 (2^s.m) s.n) (D:Encoder E2 s.n (2^s.m))
    (Ω:Finset (Fin s.n)) (S:State E2 16 (2^s.m) s.n)
def four (r:PairData E2 (s.m+2)) :=
  scalarStep (b:=4) (scalarStep (b:=8) S (evenPoint r.pts) r.ae r.ge r.xe r.βe)
    (oddPoint r.pts) r.oddAnswer r.go r.xo r.βo
def two (r:PairData E2 (s.m+2)) (u:PairData E2 s.m) :=
  scalarStep (b:=2) (four s S r) (evenPoint u.pts) u.ae u.ge u.xe u.βe
def complete (r:PairData E2 (s.m+2)) (u:PairData E2 s.m):Prop :=
  exit s E D (bitsEquiv s.m).symm Ω S (two s S r u)
    (projectRows (diag 2 u.xe) ∘ projectRows (diag 4 r.xo) ∘ projectRows (diag 8 r.xe))
    (oddPoint u.pts) u.oddAnswer u.go u.xo u.βo
def chain (ok:Tape (reserve s)→Prop):Prop :=
  admits (p0 s) fun r:Tape (reserve s+(5*(s.m+2)+4)) =>
    ok (fun i => r (Fin.castAdd _ i)) ∧
    ∀ ae:Reports,∀ ge:Tape 2,admits (x0 s) fun xe:E2 => admits (b0 s) fun βe:E2 =>
    ∀ de:Tape 4,∀ ee go:Tape 2,admits (x1 s) fun xo:E2 => admits (b1 s) fun βo:E2 =>
    admits (p2 s) fun t:Tape (5*s.m+4) =>
    ∀ ae':Reports,∀ ge':Tape 2,admits (x2 s) fun xe':E2 => admits (b2 s) fun βe':E2 =>
    ∀ de':Tape 4,∀ ee' go':Tape 2,admits (x3 s) fun xo':E2 => admits (b3 s) fun βo':E2 =>
    complete s E D Ω S ⟨fun i => r (Fin.natAdd _ i),ae,ge,xe,βe,de,ee,go,xo,βo⟩
      ⟨t,ae',ge',xe',βe',de',ee',go',xo',βo'⟩
end
end Lvm6.ProjectedScheduleProof
