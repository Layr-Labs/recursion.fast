import ProjectedCertificates
import ProjectedTransport
namespace Lvm6.ProjectedCode.Transport
open Finset RecursionFast LeanVM.Parameters ProjectedMatrix.Puncture
open ProjectedOuterRecovery.Lanes Outer Width25
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
attribute [local irreducible] Fintype.card Finset.univ
abbrev outerRows (ω:Raw):=rows parent.read (decode ω)
abbrev outerRows32 (ω:Raw):=rebase (outerRows ω)
def outerGood (ω:Raw):Prop :=
  let r:=outerRows32 ω
  ProjectedCode.Scalar (outerRows ω) 211977 940 84121∧retained (outerRows ω) ∧
  ProjectedPack.Valid r∧listBound (ProjectedPack.code r) 211977 940 ∧
    determines (ProjectedPack.code r) 211977 ∧
    ∃ D:ProjectedPack.decoder,Function.LeftInverse D (ProjectedPack.linear r)
theorem outerGood_of (ω:Raw)
    (h:ProjectedCode.Scalar (outerRows ω) 211977 940 84121∧retained (outerRows ω)) :
    outerGood ω :=
  ⟨h.1,h.2,ProjectedOuterRecovery.Lanes.valid h.1,
    @ProjectedPack.stage_certificate (outerRows32 ω) (ProjectedOuterRecovery.Lanes.valid h.1)⟩
private theorem transferSame {Ω:Type} [Fintype Ω] {A B:Ω→Prop}
    (h : ∀ ω,A ω→B ω)
    (hr : ∃ E:Finset Ω,E.card * 2^168≤Fintype.card Ω ∧ ∀ ω∉E,A ω) :
    ∃ E:Finset Ω,E.card * 2^168≤Fintype.card Ω ∧ ∀ ω∉E,B ω :=
  hr.elim fun E p => ⟨E,p.1,fun ω hw => h ω (p.2 ω hw)⟩
theorem outerStage :
    ∃ E:Finset Raw,E.card * 2^168≤Fintype.card Raw ∧
      ∀ ω∉E,outerGood ω :=
  transferSame (A:=fun ω => ProjectedCode.Scalar (outerRows ω) 211977 940 84121∧retained (outerRows ω))
    (B:=outerGood) outerGood_of physicalScalar
private theorem pair {Ω Τ:Type} [Fintype Ω] [Fintype Τ] (A:Ω→Prop) (B:Τ→Prop)
    (h : ∃ E:Finset Ω,E.card * 2^168≤Fintype.card Ω ∧ ∀ ω∉E,A ω)
    (l : ∃ E:Finset Τ,E.card * 2^180≤Fintype.card Τ ∧ ∀ τ∉E,B τ) :
    ∃ (E:Finset Ω) (T:Finset Τ),E.card * 2^168≤Fintype.card Ω ∧
      T.card * 2^180≤Fintype.card Τ∧(∀ ω∉E,A ω)∧(∀ τ∉T,B τ):=by
  obtain ⟨E,hE,x⟩:=h
  obtain ⟨T,hT,y⟩:=l
  exact ⟨E,T,hE,hT,x,y⟩
theorem setupStages :
    ∃ (E:Finset Raw) (T:Finset MiddleSetup),
      E.card * 2^168≤Fintype.card Raw ∧
      T.card * 2^180≤Fintype.card MiddleSetup ∧
      (∀ ω∉E,outerGood ω)∧(∀ τ∉T,middleGood τ) :=
  pair outerGood middleGood outerStage middleStage
end
end Lvm6.ProjectedCode.Transport
