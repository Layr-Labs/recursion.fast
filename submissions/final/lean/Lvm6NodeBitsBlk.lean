import LvmQTypedBits
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits
def rowRows6 (S:BSpec) (w x:ℕ):List ARow :=
  BSpec.chunkRows ⟨S.τ,1,S.outs,S.rd,fun _ ↦ S.wc x,fun j _ ↦ S.oc j x,S.pl,0,by intros; omega⟩ w 0 0
def rowBlk6 (S:BSpec) (w x:ℕ):ABlk:=⟨0,rowRows6 S w x⟩
def boolBlk6 (S:BSpec) (w x:ℕ):ABlk:=⟨0,(rowRows6 S w x).take 64⟩
def outBlk6 (S:BSpec) (w x:ℕ):ABlk:=⟨0,(rowRows6 S w x).drop 64⟩
end Lvm6.Node.Dep
