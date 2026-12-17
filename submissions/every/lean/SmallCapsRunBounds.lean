import SmallCapsRunClock
import SmallCapsRunSafety

set_option autoImplicit false
set_option maxRecDepth 1800

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X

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

theorem layered_run_split (I : Array Word) (s : St) (D : XIR) :
    let v := semXIR I (parseIR packedBytes) s
    let u := semXIR I checkFallbackSize v
    semXIR I (layeredIR D) s =
      if rd v.M rIsK = 0 then semXIR I wIR v
      else if rd u.M rB0 = 0 then u else semXIR I (layeredDec D) u :=
  dispatched_sem I s (parseIR packedBytes) checkFallbackSize (layeredDec D) wIR

theorem haltsLayered (c : Digest) (p : Proof) (L : Log) (hdom : W.InDomW c p L) :
    ∃ o, (layeredExt descentBody).run (extractorInput c p L) (fuel6 (extractorInput c p L).length) = some o ∧
      o.length ≤ outCap := by
  let inp := extractorInput c p L
  let I := inp.toArray
  let s := initSt (mem6+mpwX*inp.length)
  let v := semXIR I (parseIR packedBytes) s
  let u := semXIR I checkFallbackSize v
  have h0 := startInv inp
  have hv : Inv v.M := inv_sem I wf_parseLayered h0
  have hu : Inv u.M := inv_sem I wf_checkSize hv
  have vo : v.o = #[] := (parse_o ..).trans (initSt_o _)
  have uo : u.o = #[] := (checkSize_sem I v hv).2.2.trans vo
  have h4 : I.getD 4 0 = toWord p.size := by rw [getD_toArray,tape_getD4]
  have hp := hdom.1
  have p64 : p.size < 2^64 := by simp only [outCap] at hp; omega
  have hB := runBounds c p L hdom
  have hw := run_toProg (P := layeredIR descentBody) (input := inp) (f := fuel6 inp.length)
    (show regs ≤ mem6 by decide) wf_layeredIR hB (costLayered inp.length)
  refine ⟨_,hw,?_⟩
  change (semXIR I (layeredIR descentBody) s).o.toList.length ≤ outCap
  rw [layered_run_split]
  change (if rd v.M rIsK = 0 then semXIR I wIR v
    else if rd u.M rB0 = 0 then u else semXIR I (layeredDec descentBody) u).o.toList.length ≤ outCap
  split
  · have c8 : (ceil8 (I.getD 4 0)).toNat = (p.size+7)/8 := by rw [h4,toNat_ceil8 p64]
    rw [wIR_sem I v hv (by rw [c8]; clear * - p64; omega),vo,Array.toList_empty,List.nil_append,
      List.length_map,List.length_range,c8]
    clear * - hp
    omega
  · split
    · rw [uo,Array.toList_empty,List.length_nil]
      exact Nat.zero_le _
    · have branch : BoundsOk I inp.length (layeredDec descentBody) u := by
        have room : mem6 ≤ u.M.size := by simp only [u,v,s,size_sem,initSt_M,size_runPrims,Array.size_replicate]; omega
        obtain ⟨pack,flag⟩ := dispatchSizes c p L s h0 p64
        exact bounds_layeredDec c p L u hu room hdom.2.1 hdom.2.2 pack (flag.mp (by assumption))
      have b := outs_le (I := I) inp.length (layeredDec descentBody) u wf_layeredDec hu branch
      rw [uo,Array.size_empty,Nat.zero_add] at b
      rw [Array.length_toList]
      exact b.trans (outsLayeredDec inp.length)

end Multiproof.SmallCaps
