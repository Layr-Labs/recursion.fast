import LvmE2QGad
import LvmE2QFieldCorrect

-- LvmE2QBuild.lean
section
set_option autoImplicit false
namespace Lvm.Loop.Build
open Lvm.Loop
theorem fk_add_self (a:FK):a + a=0:=by
  cases a with
  | mk v => show FK.mk (v ^^^ v)=FK.mk 0; rw [UInt64.xor_self]
def add2 (a b:C2):BM C2:=gE2lin 1 0 a b
def const2 (k:FE2) (x:C2):BM C2:=gE2lin 1 k x x
theorem add2_sem (c:Ctx) (M:Mem) (p:Ptr) (a b:C2) (h:SegsHold c M p (add2 a b p).2) :
    (add2 a b p).1.val M=a.val M + b.val M:=by
  rw [add2,gE2lin_sem c M p 1 0 a b h]
  rw [show FE2.ofK 1=1 from rfl,one_mul,add_zero]
theorem const2_sem (c:Ctx) (M:Mem) (p:Ptr) (k:FE2) (x:C2) (h:SegsHold c M p (const2 k x p).2) :
    (const2 k x p).1.val M=k:=by
  rw [const2,gE2lin_sem c M p 1 k x x h,show FE2.ofK 1=1 from rfl,one_mul]
  have h2:(x.val M) + x.val M=0:=by
    apply FE2.ext_coord <;> simp only [FE2.add_def,FE2.coord_false,FE2.coord_true] <;>
      exact fk_add_self _
  rw [h2,zero_add]
end Lvm.Loop.Build
end

-- LvmE2QWKit.lean
section
set_option autoImplicit false
namespace Lvm.Q2
open Lvm Lvm.Loop Lvm.Loop.Build
def ld2 (q:Nat):C2:=⟨kc q,kc (q + 1)⟩
def kC2 (b z:Cell):C2:=⟨b,z⟩
def g2Mul (a b d:C2):BM C2:=gE2mul a b d
def g2Lin (k:FK) (k':FE2) (a b:C2):BM C2:=gE2lin k k' a b
def g2Add (a b:C2):BM C2:=gE2lin 1 0 a b
def g2One (a:C2):BM C2:=gE2lin 0 1 a a
def g2Zero (a:C2):BM C2:=gE2lin 1 0 a a
def g2Const (k:FE2) (a:C2):BM C2:=gE2lin 1 k a a
def mapB {α β:Type} (f:α→BM β):List α→BM (List β)
  | [] => pure []
  | a :: as => f a >>= fun b => mapB f as >>= fun bs => pure (b :: bs)
def g2Sum:C2→List C2→BM C2
  | s,[] => pure s
  | s,c :: cs => g2Add s c >>= fun s' => g2Sum s' cs
def g2Dot:C2→List (C2 × C2)→BM C2
  | acc,[] => pure acc
  | acc,(a,b) :: r => g2Mul a b acc >>= fun acc' => g2Dot acc' r
def g2Prod (z:C2):C2→List C2→BM C2
  | acc,[] => pure acc
  | acc,x :: xs => g2Mul acc x z >>= fun acc' => g2Prod z acc' xs
def g2EqStep (z:C2) (tab:List C2) (r:C2):BM (List C2) :=
  g2One r >>= fun r1 => mapB (fun e => g2Mul e r1 z) tab >>= fun lo =>
    mapB (fun e => g2Mul e r z) tab >>= fun hi => pure (lo ++ hi)
def g2EqTab (z:C2):List C2→List C2→BM (List C2)
  | tab,[] => pure tab
  | tab,r :: rs => g2EqStep z tab r >>= fun t => g2EqTab z t rs
def g2Assert (a:C2) (gate:Cell):BM Unit:=assert0 a.re gate >>= fun _ => assert0 a.im gate
def roundLanes2:Nat:=14
def scRound2 (q:Nat) (claim:C2):BM (C2 × C2) :=
  let c0:=ld2 q
  let c2:=ld2 (q + 2)
  let r:=ld2 (q + 5)
  g2Add claim c2 >>= fun c1 => g2Mul c2 r c1 >>= fun t => g2Mul t r c0 >>= fun nc => pure (r,nc)
def sc2:Nat→Nat→C2→BM (List C2 × C2)
  | 0,_,claim => pure ([],claim)
  | R + 1,q,claim => scRound2 q claim >>= fun rc => sc2 R (q + roundLanes2) rc.2 >>= fun res =>
    pure (rc.1 :: res.1,res.2)
def sc2Pow (R q:Nat):List Nat:=(List.range R).map fun k => q + roundLanes2 * k + 7
def sc2Ans (R q:Nat):List Nat:=(List.range R).map fun k => q + roundLanes2 * k + 5
end Lvm.Q2
end
