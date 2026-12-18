import SmallCapsRunPrelude

set_option autoImplicit false
set_option maxRecDepth 1800

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
open ShortFrontAligned (recoverList)

theorem startInv (input : List Word) : Inv (initSt (mem6+mpwX*input.length)).M :=
  inv_initSt (Nat.le_add_right_of_le (show regs ≤ mem6 by decide))

theorem wf_wLayered : WF wIR :=
  (wf_extIRWith (pz := packedBytes) (dec := .blk []) (by simp [WF])).2.2

attribute [local irreducible] BoundsOk semXIR

theorem runBounds (c : Digest) (p : Proof) (L : Log) (hdom : W.InDomW c p L) :
    let inp := extractorInput c p L
    BoundsOk inp.toArray inp.length (layeredIR descentBody) (initSt (mem6+mpwX*inp.length)) := by
  obtain ⟨hp,hq,ht⟩ := hdom
  let inp := extractorInput c p L
  let I := inp.toArray
  let s := initSt (mem6+mpwX*inp.length)
  let v := semXIR I (parseIR packedBytes) s
  let u := semXIR I checkFallbackSize v
  have h0 := startInv inp
  have iv : Inv v.M := inv_sem I wf_parseLayered h0
  have iu : Inv u.M := inv_sem I wf_checkSize iv
  have room : mem6 ≤ u.M.size := by
    simp only [u,v,s,size_sem,initSt_M,size_runPrims,Array.size_replicate]
    omega
  have p64 : p.size < 2^64 := by have z := hp; simp only [outCap] at z; omega
  have h4 : I.getD 4 0 = toWord p.size := by rw [getD_toArray,tape_getD4]
  have ⟨pack,flag⟩ := dispatchSizes c p L s h0 p64
  dsimp only
  rw [layeredIR,boundsOk_seq]
  refine ⟨boundsOk_of_safe (safe_parseIR _ _ _) wf_parseLayered _ h0,?_⟩
  change BoundsOk I inp.length (.ite rIsK (.seq checkFallbackSize (.ite rB0 (layeredDec descentBody) (.blk []))) wIR) v
  rw [boundsOk_ite]
  by_cases kind : rd v.M rIsK = 0
  · rw [if_pos kind]
    exact boundsOk_of_safe (safe_wIR p64 h4 ((Nat.le_trans (Nat.le_add_right _ _) (tape_length c p L)))) wf_wLayered v iv
  · rw [if_neg kind,boundsOk_seq]
    refine ⟨by simp [checkFallbackSize,BoundsOk],?_⟩
    change BoundsOk I inp.length (.ite rB0 (layeredDec descentBody) (.blk [])) u
    rw [boundsOk_ite]
    by_cases sz : rd u.M rB0 = 0
    · rw [if_pos sz]; simp [BoundsOk]
    · rw [if_neg sz]
      exact bounds_layeredDec c p L u iu room hq ht pack (flag.mp sz)

end Multiproof.SmallCaps
