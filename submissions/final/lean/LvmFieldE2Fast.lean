import LvmFieldK
namespace Lvm
structure FE2 where
  re:FK
  im:FK
  deriving DecidableEq,Inhabited
namespace FE2
instance:Zero FE2:=⟨⟨0,0⟩⟩
instance:One FE2:=⟨⟨1,0⟩⟩
@[inline] def add (a b:FE2):FE2:=⟨a.re + b.re,a.im + b.im⟩
instance:Add FE2:=⟨add⟩
instance:Sub FE2:=⟨add⟩
instance:Neg FE2:=⟨fun a => a⟩
@[inline] def mul (a b:FE2):FE2 :=
  let p0:=a.re * b.re
  let p1:=a.im * b.im
  let m:=(a.re + a.im) * (b.re + b.im)
  ⟨p0 + p1,m + p0 + p1 + FK.x * p1⟩
instance:Mul FE2:=⟨mul⟩
@[inline] def mulK (a:FE2) (k:FK):FE2:=⟨a.re * k,a.im * k⟩
@[inline] def ofK (k:FK):FE2:=⟨k,0⟩
@[inline] def sq (a:FE2):FE2 :=
  let s0:=FK.sq a.re
  let s1:=FK.sq a.im
  ⟨s0 + s1,FK.x * s1⟩
def inv (a:FE2):FE2 :=
  let n:=(a.re * a.re + FK.x * a.re * a.im + a.im * a.im)⁻¹
  ⟨(a.re + FK.x * a.im) * n,a.im * n⟩
instance:Inv FE2:=⟨inv⟩
def powGo:Nat→FE2→Nat→FE2→FE2
  | 0,_,_,acc => acc
  | k + 1,b,e,acc =>
    if e=0 then acc else powGo k (sq b) (e / 2) (if e % 2=1 then acc * b else acc)
instance:Pow FE2 Nat:=⟨fun a n => powGo n a n 1⟩
def toBytes (a:FE2):List UInt8:=(FK.toBytes a.re).toList ++ (FK.toBytes a.im).toList
end FE2
end Lvm
