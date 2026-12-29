import LvmTypedLayout
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
structure Ent where
  o:ℕ
  x:ℕ
  y:ℕ
  c:FE
  deriving DecidableEq,Inhabited
def tagE (o x:ℕ) (l:List (ℕ × FE)):List Ent:=l.map fun p ↦ ⟨o,x,p.1,p.2⟩
def Ent.idx (e:Ent):ℕ:=e.o + 4 * (e.x + 2 ^ xVars * e.y)
structure Aff where
  y0:ℕ
  coef:List ℕ
  deriving DecidableEq,Repr,Inhabited
def Aff.at (a:Aff) (jf:ℕ):ℕ :=
  a.y0 + ((List.range a.coef.length).map fun i ↦ if jf.testBit i then a.coef.getD i 0 else 0).sum
def Aff.isK1 (a:Aff):Bool :=
  (a.coef.foldl (fun (acc:Option ℕ) c ↦ acc.bind fun u ↦
    if c=0 then some u else if c &&& (c - 1)=0∧u &&& c=0 then some (u ||| c) else none) (some a.y0)).isSome
inductive OpClass where
  | aff (a:Aff)
  | shift (p n:ℕ) (sh ini:Aff)
  | split (parts:List (List (ℕ × Bool) × Aff))
  | point (ys:List ℕ)
  deriving DecidableEq,Repr,Inhabited
def OpClass.at:OpClass→ℕ→ℕ
  | .aff a,jf => a.at jf
  | .shift p n sh ini,jf =>
    if (jf / 2 ^ p) % 2 ^ n=0 then ini.at jf else sh.at (jf - 2 ^ p)
  | .split parts,jf =>
    match parts.find? (fun q ↦ q.1.all fun bv ↦ jf.testBit bv.1 == bv.2) with
    | some q => q.2.at jf
    | none => 0
  | .point ys,jf => ys.getD jf 0
inductive TSrc where
  | row (b t:ℕ)
  | aux (k r:ℕ)
  deriving DecidableEq,Repr,Inhabited
structure CTerm where
  src:TSrc
  idx:ℕ
  l:ℕ
  o:ℕ
  w:FE
  x0:ℕ
  cls:OpClass
  wv:List FE:=[]
  deriving DecidableEq,Inhabited
def CTerm.wAt (c:CTerm) (jf:ℕ):FE:=if c.wv.isEmpty then c.w else c.wv.getD jf 0
def CTerm.at (c:CTerm) (jf:ℕ):Ent:=⟨c.o,c.x0 + jf,c.cls.at jf,c.wAt jf⟩
end Lvm.Typed
