import UnifiedDotCapture

namespace Packed674.Unified.Terminal
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm.Typed Lvm.Loop
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast
open Lvm6.PhB Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace Matrix

/-- Use the packed countdown loop when evaluating the low patterns. -/
def Cache.lookup (m : Cache) (f : Nat → FE2) (p : List FE2) : FE2 :=
  let ctx := mkPaired2LFaCtx p
  let tabs := mkPTTabs m.keys ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
  let low := buildLoVals ctx.wLoPlain m.plan.loPats
  evalPaired2LFaCtxSharedWithLoTabs {m.plain with gk := #[]} (m.plain.gk.getD 0 default)
    m.plan m.even m.evenPlan m.odd [] f ctx tabs low

theorem Cache.lookup_eq (m : Cache) (f : Nat → FE2) (p : List FE2) :
    m.lookup f p = m.withSelector f p := by
  simp only [lookup,withSelector,evalPaired2LFaSharedWithKs,buildLoVals_eq]

def Cache.oneLookup (m : Cache) (γ : FE2) (p : List FE2) :=
  if p.length = 41 then
    let at4 : Array FE2 := #[1, γ, γ * γ, γ * γ]
    m.lookup (fun i => at4.getD (i%4) 0) p
  else phiG4F m.eval γ p

theorem Cache.oneLookup_eq (m : Cache) (γ : FE2) (p : List FE2) :
    m.oneLookup γ p = m.onePass γ p := by
  simp only [oneLookup,onePass,lookup_eq]

end Matrix

attribute [local irreducible] liveCache liveLay program liveOk

namespace Grid

end Grid
end Packed674.Unified.Terminal
