import LvmBits
import LvmM3FidFixC
import LvmM3Loop
section
namespace Lvm.M3
open LeanVM.Parameters LeanVM.Protocol CompPoly
open Lvm.Loop
section Aux
variable (Q:Program) (pl:ℕ→Var→Bool × ℕ) (groups:List Grp) (arrs:List InArr)
  (aux:List Tab) (L:Lay) (hτ : ∀ t∈lvmTabs Q pl groups arrs aux,t.τ≤L.μ)
end Aux
end Lvm.M3
end
set_option autoImplicit false
namespace Lvm.BitsTab
open LeanVM.Parameters LeanVM.Protocol Lvm Lvm.Bits Lvm.M3 Lvm.Loop
theorem evalB_var (u:Nat→K) (i:Nat):CPoly.evalB u (CPoly.var i)=u i:=by
  simp [CPoly.evalB,CPoly.var]
def wcons:CPoly:=(1,[0]) :: (List.range 64).map fun z => (wt z,[1 + z])
def bcons (z:Nat):CPoly:=[(1,[1 + z,1 + z]),(1,[1 + z])]
def cons:List CPoly:=wcons :: (List.range 64).map bcons
def outPoly (o:BOut):CPoly:=(List.range 64).map fun z => (o.coef z,[1 + z])
structure BSpec where
  τ:Nat
  n:Nat
  outs:List BOut
  rd:Bool
  wc:Nat→Nat
  oc:Nat→Nat→Nat
  pl:Nat→Bool × Nat
  sh:Nat
  hsh : ∀ j < sh,∀ x < n,oc j x=oc 0 x + j
namespace BSpec
variable (S:BSpec)
def out (j:Nat):BOut:=S.outs.getD j (.bit 0)
def row (x:Nat):Nat:=if x < S.n then x else 0
def nA:Nat:=if S.sh=0 then 0 else 1
def ab:Nat:=67 + S.outs.length
def width:Nat:=S.ab + S.nA + (S.outs.length - S.sh)
def adrCol (a:Nat→Nat):ColSrc :=
  .fix (fun x => FK.x ^ a (S.row x)) fun r => Loop.mle r fun x => FE.ofK (FK.x ^ a (S.row x))
def col (c:Nat):ColSrc :=
  if c=66 then S.adrCol S.wc
  else if c < S.ab then .com (S.pl c).1 (S.pl c).2
  else if S.sh≠0∧c=S.ab then S.adrCol (S.oc 0)
  else S.adrCol (S.oc (c - S.ab - S.nA + S.sh))
def oaddr (j:Nat):CPoly :=
  if j < S.sh then [(FK.x ^ j,[S.ab])] else CPoly.var (S.ab + S.nA + (j - S.sh))
def wread:Key × Nat:=(⟨sep .K,CPoly.var 66,[CPoly.var 0]⟩,65)
def oread (j:Nat):Key × Nat:=(⟨sep .K,S.oaddr j,[outPoly (S.out j)]⟩,67 + j)
def reads:List (Key × Nat) :=
  (if S.rd then [wread] else []) ++ (List.range S.outs.length).map S.oread
theorem deg_var (i:Nat):CPoly.Deg2 (CPoly.var i):=fun m hm => by
  simp [CPoly.var] at hm; subst hm; simp
def tab:Tab where
  τ:=S.τ
  cols:=(List.range S.width).map S.col
  cons:=cons
  reads:=S.reads
  seeds:=[]
  deg:=by
    refine ⟨fun C hC m hm => ?_,fun r hr => ?_,fun s hs => by simp at hs⟩
    · simp only [cons,List.mem_cons,List.mem_map,List.mem_range] at hC
      rcases hC with rfl | ⟨z,-,rfl⟩
      · simp only [wcons,List.mem_cons,List.mem_map,List.mem_range] at hm
        rcases hm with rfl | ⟨z,-,rfl⟩ <;> simp
      · simp only [bcons,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl <;> simp
    · simp only [reads,List.mem_append,List.mem_map,List.mem_range] at hr
      rcases hr with h | ⟨j,-,rfl⟩
      · split at h
        · simp only [List.mem_singleton] at h; subst h
          exact ⟨deg_var 66,fun P hP => by simp [wread] at hP; subst hP; exact deg_var 0⟩
        · simp at h
      · refine ⟨?_,fun P hP => ?_⟩
        · unfold oread oaddr; split
          · intro m hm; simp only [List.mem_singleton] at hm; subst hm; simp
          · exact deg_var _
        simp only [oread,List.mem_singleton] at hP; subst hP
        intro m hm
        simp only [outPoly,List.mem_map,List.mem_range] at hm
        obtain ⟨z,-,rfl⟩:=hm; simp
end BSpec
section Sound
variable (Q:Program) (pl:ℕ→Var→Bool × ℕ) (groups:List Grp) (arrs:List InArr)
  (aux:List Tab) (L:Lay) (hτ : ∀ t∈lvmTabs Q pl groups arrs aux,t.τ≤L.μ)
end Sound
end Lvm.BitsTab
