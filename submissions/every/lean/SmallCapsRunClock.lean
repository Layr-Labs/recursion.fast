import SmallCapsRunPrelude
import SmallCapsResourceSize

set_option autoImplicit false
set_option maxRecDepth 1800

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open ShortFrontAligned (recoverList)

theorem cost_seq_eq (p q : XIR) (t : Nat) :
    cost (.seq p q) t = cost p t + cost q t + 1 := rfl

theorem cost_ite_eq (r : Nat) (p q : XIR) (t : Nat) :
    cost (.ite r p q) t = max (cost p t) (cost q t) + 1 := rfl

theorem boundedAssembly (p q f d o parse check w : XIR) (t : Nat)
    (hp : cost p t ≤ 5300000000000+2652*t) (hq : cost q t ≤ 5300000000000+2652*t)
    (hf : cost f t ≤ 12520) (hd : cost d t ≤ 257184372088832) (ho : cost o t ≤ 25000000)
    (hparse : cost parse t ≤ 40) (hc : cost check t = 5) (hw : cost w t ≤ 30+8*t) :
    mem6+mpwX*t+cost (.seq parse (.ite rIsK (.seq check (.ite rB0
      (.seq (.ite rIsSz p q) (.seq f (.seq d o))) (.blk []))) w)) t+8 ≤ fuel6 t := by
  have front : max (cost p t) (cost q t) ≤ 5300000000000+2652*t := max_le hp hq
  have emp : cost (.blk []) t = 1 := rfl
  simp only [cost_seq_eq,cost_ite_eq,emp]
  have next : max ((max (cost p t) (cost q t)+1)+
            (cost f t+(cost d t+cost o t+1)+1)+1)
            (1) ≤ 265200000000000+2652*t := by
    apply max_le <;> omega
  have total : max (cost check t+
      (max ((max (cost p t) (cost q t)+1)+
        (cost f t+(cost d t+cost o t+1)+1)+1)
        (1)+1)+1) (cost w t) ≤ 265200000000010+2652*t := by
    apply max_le <;> omega
  simp only [mem6,mpwX,fuel6]
  norm_num
  omega

attribute [local irreducible] cost layeredIR layeredDec

theorem costLayered (t : Nat) : mem6+mpwX*t+cost (layeredIR descentBody) t+8 ≤ fuel6 t := by
  have hp := front_cost_le (posL packedBytes) frontSlots.zipIdx compactCapBase t
    (by rw [List.length_zipIdx,frontSlots_length])
  have hf := front_cost_le (posL answerFallbackBytes) fallbackSlots capW6 t (by simp [fallbackSlots])
  have hn : layeredFillTab.length = 596 := by rw [layeredFillTab,List.length_map]; exact fill_ok.2.2.2.2.2.2
  have ff := cost_cpsIR t layeredFillTab
  rw [hn] at ff
  have hd : cost descentBody t ≤ descCost6+35184372088832 := descent_ok.cost t
  have dc : descCost6 ≤ 222000000000000 := descCost6_le
  have out := (layered_out_bounds t).1
  have hp' : cost (parseIR packedBytes) t ≤ 40 := by simp [parseIR,readAt,kindPs,cost,blkSteps]
  have hc : cost checkFallbackSize t = 5 := by simp [checkFallbackSize,cost,blkSteps]
  have hw : cost wIR t ≤ 30 + 8*t := by simp [wIR,wPre,wBody,wCntPs,readAt,cost,blkSteps,Aff.eval]; omega
  have d : cost descentBody t ≤ 257184372088832 :=
    hd.trans (Nat.add_le_add_right dc 35184372088832)
  rw [layeredIR_eq]
  exact boundedAssembly compactFront fallbackFront layeredFill descentBody layeredOut
    (parseIR packedBytes) checkFallbackSize wIR t hp hf ff d out hp' hc hw

end Multiproof.SmallCaps
