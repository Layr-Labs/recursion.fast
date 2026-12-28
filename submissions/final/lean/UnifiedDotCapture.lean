import SparsePack021
import UnifiedInstance

namespace Packed674.Unified.Terminal
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm.Typed Lvm.Loop
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast
open Lvm6.PhB Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace Matrix

def Cache.withSelector (m : Cache) (f : Nat → FE2) (p : List FE2) :=
  evalPaired2LFaSharedWithKs {m.plain with gk := #[]} (m.plain.gk.getD 0 default)
    m.plan m.even m.evenPlan m.odd [] m.keys f p

theorem Cache.atSelector (m : Cache) (p : List FE2) (hp : p.length = 41) (a b : FE2) :
    m.eval ([a,b] ++ p) = m.withSelector (eqAtF [a,b]) p := by
  let t := ((List.range 4).map fun i => eqAtF [a,b] i).toArray
  have ht : (fun i => if h : i < t.size then t[i] else eqAtF [a,b] i) = eqAtF [a,b] := by
    funext i
    split
    · simp [t]
    · rfl
  rw [Cache.eval,ite_eq_left (show ([a,b] ++ p).length = 43 by simp [hp]),← ht]
  rfl

/-- The two selector coordinates occur only in the four column weights.
    Evaluate their linear combination before scanning the matrix. -/
def Cache.onePass (m : Cache) (γ : FE2) (p : List FE2) :=
  if p.length = 41 then
    let at4 : Array FE2 := #[1, γ, γ * γ, γ * γ]
    m.withSelector (fun i => at4.getD (i%4) 0) p
  else phiG4F m.eval γ p

private theorem selector_eq (γ : FE2) (i : Nat) :
    (#[1,γ,γ*γ,γ*γ] : Array FE2).getD (i%4) 0 =
      1 * eqAtF ([0,0] : List FE2) i + γ * eqAtF ([1,0] : List FE2) i +
      γ*γ * eqAtF ([0,1] : List FE2) i + γ*γ * eqAtF ([1,1] : List FE2) i := by
  have he (a b : FE2) : eqAtF [a,b] i = eqAtF [a,b] (i%4) := by simpa using eqAtF_mod [a,b] i
  rw [he 0 0,he 1 0,he 0 1,he 1 1]
  have h2 : (1 : FE2) + 1 = 0 := by decide
  have hi : i%4 < 4 := Nat.mod_lt _ (by decide)
  set j := i%4
  interval_cases j <;> simp [eqAtF_succ,eqAtF_nil,h2]

theorem Cache.onePass_eq (m : Cache) {q : Program} {lay : Lay} (ok : m.checked q lay = true)
    (γ : FE2) (p : List FE2) : m.onePass γ p = phiG4F m.eval γ p := by
  rw [onePass]
  split
  next hp =>
    simp only [checked,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨_,he⟩,ho⟩,hv⟩,hs⟩,hl⟩,hg⟩,ht⟩ := ok
    have hsums := fun f => evalPaired2LFaSharedWithKs_eq_sum m.plain m.plan m.even m.evenPlan
      m.odd [] m.keys f p hp hv hs hl hg he ht ho (by simp)
    simp only [phiG4F,atSelector m p hp,withSelector,hsums,List.flatMap_nil,List.map_nil,
      List.sum_nil,add_zero]
    have h := fun es => qv_sum_lin4 es (eqAtF (p.take 20)) (eqAtF (p.drop 20))
      1 γ (γ*γ) (γ*γ) _ _ _ _ _ (selector_eq γ)
    rw [h m.plain.ents,h (m.even.ents.flatMap (expandTwins false)),
      h (m.odd.ents.flatMap (expandTwins true))]
    ring
  · rfl

end Matrix

attribute [local irreducible] liveCache liveLay program liveOk

namespace Grid

end Grid
end Packed674.Unified.Terminal
