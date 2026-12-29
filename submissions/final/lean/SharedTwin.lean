-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import SharedInstances
import SharedCompact

namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.E2V Lvm6.V
open Lvm Lvm6.VBMulti.Shared
set_option autoImplicit false

def decodeBlock (r : Lvm6.VBMulti.Shared.BlockOut) : Packed674.Shared.BlockOut :=
  (r.1.toE2, r.2.1.map FE2.toE2, r.2.2.1.map FE2.toE2, r.2.2.2.toE2)

theorem fastBlock_eq (r : List FE2) (d g e m : ℕ) (u v : FE2) :
    TwinF decodeBlock (block (r.map FE2.toE2) d g e m u.toE2 v.toE2)
      (fastBlock r d g e m u v) := by
  unfold fastBlock block
  simp only [fSumcheckB_eq]
  refine tw_bind (tw_e2Sample 1) fun b => ?_
  have h := tw_sumcheck 2 (d+1) (r.map some) (u+b*v)
  rw [toE2_add',toE2_mul',List.map_map,
    show Option.map FE2.toE2 ∘ some = some ∘ FE2.toE2 from rfl,← List.map_map] at h
  refine tw_bind h fun x => ?_
  exact tw_bind (tw_sumcheckPlain g (e+1) m x.2) fun t => tw_pure rfl
end Packed674.Shared

namespace Packed674.Shared
open LeanVM.Parameters Lvm.E2V Lvm6 Lvm6.V Lvm6.Ty Lvm6.VBMulti
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open Lvm (FE2)
set_option autoImplicit false
set_option maxHeartbeats 650000
attribute [local irreducible] liveCache liveLay program liveOk

theorem scale_decode (a : List FE2) :
    (VBMulti.Shared.scale a).toE2 = wireScale (a.map FE2.toE2) := by
  have aux (l : List FE2) (c : FE2) :
      (l.foldl (fun u x => u*x*(1+x)) c).toE2 = c.toE2 * wireScale (l.map FE2.toE2) := by
    induction l generalizing c with
    | nil => simp [wireScale]
    | cons x l ih =>
      rw [List.foldl_cons,ih]
      simp only [wireScale,List.map_cons,List.prod_cons,toE2_mul',toE2_add',toE2_one']
      ring
  simpa only [VBMulti.Shared.scale,toE2_one',one_mul] using aux a 1

open Packed674.Compact
theorem matrix_decode (h : liveOk = true) (g : FE2) (rx y : List FE2) :
    (Packed674.Compact.eval g (rx++y)).toE2 =
      PhB.wireMES (Packed674.Compact.Matrix.substitute columns (entsE program liveLay))
        Lvm.Typed.xVars g.toE2 (rx.map FE2.toE2) (y.map FE2.toE2) :=
  eval_ok h g rx y
end Packed674.Shared
