-- H19 port of #140 G3R24Program
import R15NodeShape

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 200000

namespace Lvm6.Node.R14

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Har LeanVM.Protocol
open LeanVM.Parameters
open Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Mb Lvm6.Ty
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.Ti (progOfSt st0Q bind_ret_cont toProgramB_eq_progOfSt regBase6)

attribute [local irreducible] node6EF24 node6EB24 ccGoF24 ccGo24 famR24

def famQ24 (lay : Lay) (T : List Lvm.M3.Tab) : BM Unit :=
  node6EB24 (tiOf24 lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun o ↦
  famR24 >>= fun _ ↦ ccGo24 o lay T ccbC gateC

def famQF24 (lay : Lay) (T : List Lvm.M3.Tab) : FM Unit :=
  node6EF24 (tiOf24 lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun o ↦
  lift famR24 >>= fun _ ↦ ccGoF24 o lay T ccbC gateC

theorem rep_famQF24 (lay : Lay) (T : List Lvm.M3.Tab) : Rep (famQF24 lay T) (famQ24 lay T) :=
  rep_bind (rep_node6EF24 _ _ _ _ _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_ccGoF24 _ _ _ _ _

theorem progMbT24_fst_def (lay : Lay) :
    (progMbT24 lay).1 = progOfSt (ccGoF24 (preQ24 lay st0Q).1 lay (progMbT24 lay).2 ccbC gateC
      (preQ24 lay st0Q).2).2 := rfl

theorem progMbT24_program (lay : Lay) :
    (progMbT24 lay).1 = Lvm.VF.toProgramF nK 0 (famQ24 lay (progMbT24 lay).2) := by
  rw [← toProgramB_eq (rep_famQF24 lay (progMbT24 lay).2) nK 0, toProgramB_eq_progOfSt, progMbT24_fst_def]
  have h := bind_ret_cont (node6EF24 (tiOf24 lay) (pubCOf lay) ainC yInC ownC ownYC gateC) (lift famR24)
    (fun o ↦ ccGoF24 o lay (progMbT24 lay).2 ccbC gateC) st0Q
  beta_reduce at h
  unfold preQ24 famQF24
  rw [h]

#print axioms progMbT24_program


#print axioms rep_famQF24
end Lvm6.Node.R14
