import LvmFieldE
namespace Lvm.M3
abbrev CPoly:=List (FK × List Nat)
namespace CPoly
def var (i:Nat):CPoly:=[(1,[i])]
def const (c:FK):CPoly:=[(c,[])]
def evalE (v:Nat→FE) (P:CPoly):FE:=(P.map fun m => FE.ofK m.1 * (m.2.map v).foldl (· * ·) 1).foldl (· + ·) 0
def Deg2 (P:CPoly):Prop := ∀ m∈P,m.2.length≤2
end CPoly
structure Key where
  sep:FK
  addr:CPoly
  val:List CPoly
def Key.Deg2 (k:Key):Prop:=k.addr.Deg2 ∧ ∀ P∈k.val,P.Deg2
inductive ColSrc where
  | com (rec:Bool) (off:Nat)
  | fix (f:Nat→FK) (ev:List FE→FE)
structure Tab where
  τ:Nat
  cols:List ColSrc
  cons:List CPoly
  reads:List (Key × Nat)
  seeds:List (Key × Nat)
  deg:(∀ C∈cons,C.Deg2)∧(∀ r∈reads,r.1.Deg2) ∧ ∀ s∈seeds,s.1.Deg2
namespace Tab
variable (t:Tab)
abbrev w:Nat:=t.cols.length
def counts:List (Fin t.w) :=
  t.reads.filterMap fun r ↦ if h:r.2 < t.w then some ⟨r.2,h⟩ else none
def fixedOf (i:Nat):Option (Nat→FK) :=
  match t.cols[i]? with
  | some (.fix f _) => some f
  | _ => none
end Tab
end Lvm.M3
