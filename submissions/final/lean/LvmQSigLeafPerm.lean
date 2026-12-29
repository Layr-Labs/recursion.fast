import RecursionFast.Contract.Signature
set_option autoImplicit false
namespace Lvm.QSig
def dLeaf:List Nat :=
  [0,1,0,2,3,2,2,1,3,2,3,1,1,3,2,1,3,2,2,3,0,3,1,0,2,2,3,3,1,0,1,0,
    1,3,0,0,2,3,0,0,3,1,2,2,0,3,2,3,1,0,2,1,2,0,2,1,3,1,2,2,2,0,1,0,
    3,2,3,0,2,1,3,1,3,1,1,0,1,1,0,2,2,0,1,1,1,3,0,2,3,1,3,2,0,3,0,0,
    2,3,0,3,1,3,2,3,1,0,1,1,3,0,0,1,0,2,1,0,3,2,3,0,1,0,1,0,0,3,3,3,
    2,0,0,3,0]
def grpC (d:Nat):List Nat:=(List.range 133).filter fun i => dLeaf.getD i 0 == d
def permC:List Nat:=grpC 0 ++ grpC 1 ++ grpC 2 ++ grpC 3
def gOffC (d:Nat):Nat:=((List.range d).map fun e => (grpC e).length).sum
def posC (i:Nat):Nat:=permC.idxOf i
end Lvm.QSig
