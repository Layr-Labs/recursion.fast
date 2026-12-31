import SmallCapsRunClock

set_option autoImplicit false
set_option maxRecDepth 1800

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X

theorem startInv (input : List Word) : Inv (initSt (mem6+mpwX*input.length)).M :=
  inv_initSt (Nat.le_add_right_of_le (show regs ≤ mem6 by decide))

theorem wf_wLayered : WF wIR :=
  (wf_extIRWith (pz := packedBytes) (dec := .blk []) (by simp [WF])).2.2

theorem outsLayeredDec (t : Nat) : outs (layeredDec descentBody) t ≤ outCap := by
  have p := front_outs_zero (posL packedBytes) recoverPacked packed_front compactChain compact_chain
    compactCapBase t
  have f := front_outs_zero (posL answerFallbackBytes) recoverFallback fallback_front fallbackChain
    fallback_chain capW6 t
  have j : outs layeredFill t = 0 := outs_cpsIR t _
  have d := descent_ok.outs t
  have o := (layered_out_bounds t).2
  change max (outs compactFront t) (outs fallbackFront t)+
    (outs layeredFill t+(outs descentBody t+outs layeredOut t)) ≤ outCap
  rw [show outs compactFront t = 0 from p,show outs fallbackFront t = 0 from f,j,d]
  simp only [max_self,Nat.zero_add]
  exact o.trans (by decide)

theorem sem_empty (I : Array Word) (s : St) : semXIR I (.blk []) s = s := by
  cases s
  rfl

attribute [local irreducible] semXIR BoundsOk

theorem dispatched_sem (I : Array Word) (s : St) (parse check dec witness : XIR) :
    let v := semXIR I parse s
    let u := semXIR I check v
    semXIR I (.seq parse (.ite rIsK (.seq check (.ite rB0 dec (.blk []))) witness)) s =
      if rd v.M rIsK = 0 then semXIR I witness v
      else if rd u.M rB0 = 0 then u else semXIR I dec u := by
  simp only [semXIR_seq,semXIR_ite,sem_empty]

end Multiproof.SmallCaps
