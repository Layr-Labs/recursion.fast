-- Adapted from SharedTwin, zkfriendly PR 1183 (Apache-2.0).
import PrivateVerifier
import TripleBlock
import SharedTwin

namespace Packed674.Columns14.Internal
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.E2V Lvm6.V
open Lvm Packed674.Shared
set_option autoImplicit false

def decodeTriple (r : FE2 × BlockOut) :=
  (r.1.toE2,decodeBlock r.2)

theorem triple_eq (r : List FE2) (d g e m : ℕ) (u v w : FE2) :
    TwinF decodeTriple (triple (r.map FE2.toE2) d g e m u.toE2 v.toE2 w.toE2)
      (fastBlock r d g e m u v w) := by
  unfold fastBlock triple
  simp only [fSumcheckB_eq]
  refine tw_bind (tw_e2Sample 1) fun b => ?_
  refine tw_bind (tw_e2Sample 1) fun a => ?_
  have h := tw_sumcheck 2 (d+1) (r.map some) (u+b*v+a*w)
  rw [toE2_add',toE2_add',toE2_mul',toE2_mul',List.map_map,
    show Option.map FE2.toE2 ∘ some = some ∘ FE2.toE2 from rfl,← List.map_map] at h
  refine tw_bind h fun x => ?_
  exact tw_bind (tw_sumcheckPlain g (e+1) m x.2) fun t => tw_pure rfl

theorem scale_eq (a : List FE2) : (scale a).toE2 = wireScale (a.map FE2.toE2) :=
  scale_decode a

theorem shift_eq_spec (a y : List FE2) :
    let p := shift a y
    (p.1.toE2,p.2.map FE2.toE2) = changePoint (a.map FE2.toE2) (y.map FE2.toE2) := by
  induction a generalizing y with
  | nil => simp [shift,changePoint]
  | cons x a ih =>
    cases y with
    | nil => simp [shift,changePoint]
    | cons s y =>
      simp only [List.map_cons,shift,changePoint,← ih y,
        toE2_add',toE2_mul',toE2_one',FE2.toE2_inv]

end Packed674.Columns14.Internal
