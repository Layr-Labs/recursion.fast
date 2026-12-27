import SharedInstances
import SharedTerminal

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

theorem matrix_decode (h : liveOk = true) (g : FE2) (rx y : List FE2) :
    (localCache.direct productBank g (rx++y)).toE2 =
      wireME program liveLay g.toE2 (rx.map FE2.toE2) (y.map FE2.toE2) := by
  obtain ⟨hl,_,_,hc⟩ := live_sound h
  rw [← localCache_eq] at hc
  rw [Matrix.Cache.direct_eq localCache productBank hc, Matrix.Cache.oneLookup_eq,
      Matrix.Cache.onePass_eq localCache hc, toE2_phiG4F (Matrix.Cache.correct hl hc),
      List.map_append,← PhB.wireMES_single_eq_phiG4E]
  rfl

theorem shifted_matrix_decode (h : liveOk = true) (g : FE2) (rx a y : List FE2)
    (len : rx.length = 20) (nz : (VBMulti.Shared.shift a y).1 ≠ 0) :
    let p := VBMulti.Shared.shift a y
    (p.1 * localCache.direct productBank g (rx ++ p.2)).toE2 =
      sharp program liveLay g.toE2 (rx.map FE2.toE2) (a.map FE2.toE2) (y.map FE2.toE2) := by
  dsimp only
  rw [toE2_mul',matrix_decode h]
  have nz' : (changePoint (a.map FE2.toE2) (y.map FE2.toE2)).1 ≠ 0 := by
    rw [← shift_decode]
    intro ht
    exact nz (FE2.toE2_injective (ht.trans toE2_zero'.symm))
  rw [sharp_point _ _ _ _ _ (live_sound h).1 (by simpa using len) _ nz',← shift_decode]
end Packed674.Shared
