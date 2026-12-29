import LvmE2QGad
set_option autoImplicit false
namespace Lvm.Q2
open Lvm Lvm.Loop Lvm.Typed
def powBlk (g bw q:Nat):ABlk :=
  ⟨0,powRangeRows g (fun i => .word (bw + i) 0) (.cell ⟨.K,q + 2,[]⟩)⟩
def powWords (as:List (Nat × Nat)):Nat:=(as.map fun a => 64 - a.2).sum
theorem powBlk_ok (lay:Lay) (z:ℕ→FK) {g bw q:ℕ} (hg:g≤64) {c:FE}
    (hc:(memOf lay z).k (q + 2)=c.c₂) (h : ∀ r∈(powBlk g bw q).rows,ARowHolds lay z 0 r) :
    DM.powOKR g c=true:=by
  have hv:FE.ofK (aopVal lay z 0 (.cell ⟨.K,q + 2,[]⟩)).c₀=aopVal lay z 0 (.cell ⟨.K,q + 2,[]⟩):=rfl
  have:=powRange_sem lay z 0 g hg (fun i => .word (bw + i) 0) (.cell ⟨.K,q + 2,[]⟩)
    (fun i => ⟨bw + i,0,rfl⟩) hv h
  apply powOK_of_range hg
  rw [← hc]
  exact this
end Lvm.Q2
