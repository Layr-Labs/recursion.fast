import CompactColumns
import CompactProjection
namespace Packed674.Compact
open Lvm Lvm.E2V Lvm.Typed Lvm6 Lvm6.V Packed674.Unified.Terminal
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem selector (e : EntT) (ho : e.o < 4) (p : List FE2) (a b : FE2) :
    eqAtF ([a,b] ++ p) (Ty.EntT.idxE e) =
      eqAtF [a,b] e.o * eqAtF p (e.x+2^xVars*e.y) := by
  rw [eqAtF_append,eqAtF_mod [a,b],List.length_cons,List.length_singleton,Ty.EntT.idxE,
    show (e.o + 4*(e.x+2^xVars*e.y)) % 2^(1+1) = e.o by omega,
    show (e.o + 4*(e.x+2^xVars*e.y)) / 2^(1+1) = e.x+2^xVars*e.y by omega]

private theorem weighted_sum (es : List EntT) (fit : ∀ e ∈ es, e.o < 4) (γ : FE2) (p : List FE2) :
    phiG4F (fun z => sumL (es.map keyE) (eqAtF z)) γ p =
      Grid.Compact.coefficient es γ p := by
  induction es with
  | nil => simp [phiG4F,sumL,Grid.Compact.coefficient]
  | cons e es ih =>
    have ho := fit e List.mem_cons_self
    specialize ih fun e he => fit e (List.mem_cons_of_mem _ he)
    simp only [phiG4F,sumL,Grid.Compact.coefficient,List.foldr_cons,List.map_cons,List.sum_cons,
      keyE,selector e ho] at ih ⊢
    rw [← ih]
    have two : (1:FE2)+1 = 0 := by decide
    generalize e.o = k at ho ⊢
    interval_cases k <;> simp only [eqAtF_succ,eqAtF_nil,two] <;> norm_num <;> ring

def eval := Grid.localCache.direct Grid.productBank

theorem eval_ok (h : liveOk = true) :
    Grid.Compact.CoefficientOk (Matrix.substitute columns (Ty.entsE program liveLay)) eval := by
  have hc := (live_sound h).2.2.2
  rw [← Grid.localCache_eq] at hc
  have val := Unified.Terminal.Matrix.Cache.correct (live_sound h).1 hc
  have ok := Matrix.substitute_fit columns columns_fit program liveLay (live_sound h).1
  intro γ rx ry
  rw [eval,Unified.Terminal.Matrix.Cache.direct_eq _ _ hc,
    Unified.Terminal.Matrix.Cache.oneLookup_eq,Unified.Terminal.Matrix.Cache.onePass_eq _ hc,
    funext val,weighted_sum _ (fun e he => (ok e he).1)]
  exact Grid.Compact.coefficient_ok _ _ _ _

end Packed674.Compact
