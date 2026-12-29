import Lvm6Format
import Lvm6FormatP17
import Lvm6StmtTree
import LvmSpecRulesBasic
import LvmFrontMech
set_option autoImplicit false
namespace Lvm6
open LeanVM.Parameters LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped ENNReal
abbrev StackClaim6:Type:=(List E2→E2) × E2
def boolPt (μ x:ℕ):List E2:=(List.range μ).map fun i => if x.testBit i then 1 else 0
def StackClaim6.Holds (μ:ℕ) (c:StackClaim6) (q:Stack):Prop :=
  ∑ x:Fin (2 ^ μ),c.1 (boolPt μ x) * algebraMap K E2 (q x)=c.2
def eqPt (a b:List E2):E2:=(List.zipWith (fun r t => r * t + (1 + r) * (1 + t)) a b).prod
def StackClaim6.Multiaffine (μ:ℕ) (c:StackClaim6):Prop :=
  ∀ pt:List E2,pt.length=μ→c.1 pt = ∑ x:Fin (2 ^ μ),c.1 (boolPt μ x) * eqPt (boolPt μ x) pt
def bitE (w:K) (z:ℕ):E2:=if (K.lane w).toNat.testBit z then 1 else 0
structure SliceClaim where
  pt:List E2
  s:Fin 64→E2
def SliceClaim.Holds (μ:ℕ) (c:SliceClaim) (q:Stack):Prop :=
  ∀ z:Fin 64,∑ x:Fin (2 ^ μ),eqPt c.pt (boolPt μ x) * bitE (q x) z=c.s z
noncomputable def εI:ℝ≥0∞ := 25 * (2:ℝ≥0∞)⁻¹ ^ 133
def DoomSpec {α Cand:Type} (p:VerifierProgram α) (Good:Cand→Prop)
    (Holds:α→Cand→Prop):Prop :=
  ∀ (C:List Ev→Set Cand) (R:Cand→Prop) (G:List Ev→Prop),
    (∀ h₀ l,G h₀→C (h₀ ++ l)=C h₀)→(∀ h,G h→(C h).Subsingleton) →
    Nonempty (Spec p (fun h => G h∧Doomed C (fun q => Good q∧R q) h)
      (fun out h => Doomed C (fun q => Holds out q∧R q) h) εI 0 0)
structure TreeOut where
  slices:SliceClaim
  claims:List StackClaim6
def TreeOut.Holds (μ:ℕ) (o:TreeOut) (q:Stack):Prop :=
  o.slices.Holds μ q ∧ ∀ c∈o.claims,c.Holds μ q
def Stmt.treeSpec (treeProg:Shape→Hdr→VerifierProgram TreeOut):Prop :=
  ∀ sh x,DoomSpec (treeProg sh x) (fun q => TreeOkAt sh.logN q x.h) (fun o q => o.Holds sh.M q)
def Stmt.ringSpec6
    (ringProg:Shape→List SliceClaim→List StackClaim6→VerifierProgram StackClaim6):Prop :=
  ∀ sh sl st,sl.length≤2→sl.length + st.length≤sh.J₀→(∀ c∈st,c.Multiaffine sh.M) →
    ∀ (C:List Ev→Set Stack) (G:List Ev→Prop),(∀ h₀ l,G h₀→C (h₀ ++ l)=C h₀) →
      (∀ h,G h→(C h).Finite∧(C h).ncard≤sh.L₀) →
      Nonempty (Spec (ringProg sh sl st)
        (fun h => G h∧Doomed C (fun q => (∀ c∈sl,c.Holds sh.M q) ∧ ∀ c∈st,c.Holds sh.M q) h)
        (fun out h => out.Multiaffine sh.M∧Doomed C (fun q => out.Holds sh.M q) h) εI 0 0)
def Stmt.typedSpecE {ι:Type} (typedProgE:Shape→ι→VerifierProgram (List StackClaim6))
    (TGood:ι→Stack→Prop):Prop :=
  ∀ sh i,DoomSpec (typedProgE sh i) (TGood i) (fun out q => ∀ c∈out,c.Holds sh.M q)
structure OpeningIface where
  cands:List Ev→Set Stack
  pinned:List Ev→Prop
  pinned_append : ∀ h l,pinned h→pinned (h ++ l)
  pinned_sub : ∀ h,pinned h→(cands h).Subsingleton
  ball:List Ev→Set Stack
  L₀:ℕ
  ball_card : ∀ h,pinned h→(ball h).Finite∧(ball h).ncard≤L₀
  ball_append : ∀ h l,pinned h→ball (h ++ l)=ball h
  cands_append : ∀ h l,pinned h→cands (h ++ l)=cands h
  cands_sub : ∀ h,cands h ⊆ ball h
def OpeningIface.Tied (I:OpeningIface) (μ:ℕ) (c₀:StackClaim6) (h:List Ev):Prop :=
  ∀ q∈I.ball h,(c₀.Holds μ q↔q∈I.cands h)
theorem OpeningIface.doomed_ball {I:OpeningIface} {μ:ℕ} {c₀:StackClaim6} {h:List Ev}
    {A:Stack→Prop} (ht:I.Tied μ c₀ h) (hd:Doomed I.cands A h) :
    Doomed I.ball (fun q => c₀.Holds μ q∧A q) h :=
  fun q hq ⟨h0,ha⟩ => hd q ((ht q hq).1 h0) ha
theorem OpeningIface.Tied.append {I:OpeningIface} {μ:ℕ} {c₀:StackClaim6} {h:List Ev}
    (l:List Ev) (hp:I.pinned h) (ht:I.Tied μ c₀ h):I.Tied μ c₀ (h ++ l):=by
  intro q hq
  rw [I.cands_append h l hp]
  exact ht q (by rwa [I.ball_append h l hp] at hq)
def Stmt.noCommit {α:Type} (p:VerifierProgram α):Prop :=
  ∀ h₀ l,p.Reach h₀ l→commits l=[]
def OpeningIface.stackedSpec (I:OpeningIface) (μ:ℕ)
    (whirProg:StackClaim6→VerifierProgram Bool):Prop :=
  ∀ cl,cl.Multiaffine μ→Nonempty (Spec (whirProg cl)
    (fun h => (commits h).length=1∧Doomed I.ball (fun q => cl.Holds μ q) h)
    (fun b _ => b=false) εI 0 0)
def Stmt.commitSpec6 (I:Shape→OpeningIface)
    (commitProg:Shape→VerifierProgram StackClaim6):Prop :=
  ∀ sh,Nonempty (Spec (commitProg sh) (fun h => h=[])
    (fun c₀ h => (I sh).pinned h∧(commits h).length=1∧(I sh).Tied sh.M c₀ h) εI 0 0)
def Stmt.openSpec6 (I:Shape→OpeningIface)
    (whirProg:Shape→StackClaim6→VerifierProgram Bool):Prop :=
  ∀ sh,(I sh).stackedSpec sh.M (whirProg sh)
def openKeyAt (P sh:Shape):Bool :=
  decide (sh.M=P.M) && decide (sh.lanes=P.lanes) && decide (sh.levels=P.levels) &&
    decide (sh.finalLen=P.finalLen) && decide (sh.tail=P.tail) && decide (sh.gr=P.gr) &&
    decide (sh.L₀=P.L₀)
theorem openKeyAt_iff {P sh:Shape} :
    openKeyAt P sh=true↔sh.M=P.M∧sh.lanes=P.lanes∧sh.levels=P.levels ∧
      sh.finalLen=P.finalLen∧sh.tail=P.tail∧sh.gr=P.gr∧sh.L₀=P.L₀:=by
  simp only [openKeyAt,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
theorem openKeyAt_self (P:Shape):openKeyAt P P=true :=
  openKeyAt_iff.mpr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
/-- A shape has the opening constants of the port's shape `P17` (PORT17 L1; before the port: `P18`'s): `M = 24`,
46 lanes, `P17`'s five levels, a final polynomial of 8 scalars, two tail rounds, `grinds18`, `L₀ = 111`. -/
def openKey (sh:Shape):Bool :=
  decide (sh.M=P17.M) && decide (sh.lanes=P17.lanes) && decide (sh.levels=P17.levels) &&
    decide (sh.finalLen=P17.finalLen) && decide (sh.tail=P17.tail) && decide (sh.gr=P17.gr) &&
    decide (sh.L₀=P17.L₀)
theorem openKey_eq_openKeyAt (sh:Shape):openKey sh=openKeyAt P17 sh:=rfl
theorem openKey_iff {sh:Shape} :
    openKey sh=true↔sh.M=P17.M∧sh.lanes=P17.lanes∧sh.levels=P17.levels ∧
      sh.finalLen=P17.finalLen∧sh.tail=P17.tail∧sh.gr=P17.gr∧sh.L₀=P17.L₀:=by
  rw [openKey_eq_openKeyAt]
  exact openKeyAt_iff
theorem openKey_P17:openKey P17=true:=by
  rw [openKey_eq_openKeyAt]
  exact openKeyAt_self P17
def whirAt (whirP:StackClaim6→VerifierProgram Bool) (sh:Shape) :
    StackClaim6→VerifierProgram Bool :=
  fun cl => if openKey sh=true then whirP cl else .fail
theorem Stmt.openSpec6_whirAt {I:Shape→OpeningIface}
    {whirP:StackClaim6→VerifierProgram Bool}
    (h : ∀ sh,openKey sh=true→(I sh).stackedSpec sh.M whirP) :
    Stmt.openSpec6 I (whirAt whirP):=by
  intro sh cl hcl
  by_cases hk:openKey sh=true
  · have e:whirAt whirP sh cl=whirP cl:=ite_eq_left hk
    rw [e]
    exact h sh hk cl hcl
  · have e:whirAt whirP sh cl = .fail:=ite_eq_right hk
    rw [e]
    exact ⟨Spec.fail⟩
end Lvm6
