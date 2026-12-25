-- New for M-c7i (C7 stage 2, item D): **`layeredComputes2 : LayeredComputes2`**, the stage-2 extractor program
-- `layeredExt2 descentBody` computes `extractLayered2` within the fuel; a copy of `SmallCapsComputes` over
-- `SmallCapsRun2` (`haltsLayered2`, `layered_run_split2`, `dispatchSizes2`, `parser_flagW_or_empty2`).
import SmallCapsRun2
import SmallCapsCert2

set_option autoImplicit false
set_option maxRecDepth 1800

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Cert Lvm6.V
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (packedBytes2 minPackedBytes2 isCompactSize2)

attribute [local irreducible] semXIR

theorem edenLayered_W2 (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2^64) (hW : isS π = false) :
    Eden mem6 mpwX (layeredIR2 descentBody) c π L = WitnessSending.decode π := by
  let inp := extractorInput c π L
  let I := inp.toArray
  let s := initSt (mem6+mpwX*inp.length)
  let v := semXIR I (parseIR packedBytes2) s
  let u := semXIR I checkFallbackSize2 v
  have inv := startInv inp
  have h1 : Inv v.M := inv_sem I wf_parseLayered2 inv
  have hpo : v.o = #[] := (parse_o ..).trans (initSt_o _)
  have eLen : I.getD 4 0 = toWord π.size := by rw [getD_toArray,tape_getD4]
  have ceil : (ceil8 (I.getD 4 0)).toNat = (π.size+7)/8 := by rw [eLen,toNat_ceil8 hπ]
  change decodeWit (semXIR I (layeredIR2 descentBody) s).o.toList = WitnessSending.decode π
  rw [layered_run_split2]
  change decodeWit (if rd v.M rIsK = 0 then semXIR I wIR v
    else if rd u.M rB0 = 0 then u else semXIR I (layeredDec2 descentBody) u).o.toList =
    WitnessSending.decode π
  by_cases zero : rd v.M rIsK = 0
  · rw [if_pos zero,wIR_sem _ _ h1 (by rw [ceil]; omega),hpo,ceil,WitnessSending.decode]
    congr 1
    refine List.ext_getElem (by
      simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
      rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
    simp only [List.nil_append,List.getElem_map,List.getElem_range]
    rw [show I = (extractorInput c π L).toArray from rfl, getD_toArray]
    exact tape_getD_proof c π L (by rwa [packBytes_length,← WitnessSending.size_eq_length] at h2)
  · have eq : π.size = 0 := (parser_flagW_or_empty2 c π L hW s inv).resolve_left zero
    have ⟨_,flag,_⟩ := dispatchSizes2 c π L s inv hπ
    have flag0 : rd u.M rB0 = 0 := by
      by_contra nonzero
      have bad := flag.mp nonzero
      rw [eq] at bad
      exact (by unfold isCompactSize2 minPackedBytes2 packedBytes2; decide :
        ¬ (isCompactSize2 0 ∨ 0 = answerFallbackBytes2)) bad
    have uo : u.o = #[] := (checkSize_sem2 I v h1).2.2.2.2.trans hpo
    have empty : π.data.toList = [] := List.eq_nil_of_length_eq_zero ((WitnessSending.size_eq_length π).symm.trans eq)
    rw [if_neg zero,if_pos flag0,uo,WitnessSending.decode,empty]
    rfl

/-- **The stage-2 extractor program computes `extractLayered2`** (`LayeredComputes2`, `SmallCapsCert2`). -/
theorem layeredComputes2 : LayeredComputes2 := by
  show Computes canonicalSubmission2.ext canonicalSubmission2.E canonicalSubmission2.fuel
  intro c π L hp hq ht
  let dom : W.InDomW c π L := ⟨hp,hq,ht⟩
  obtain ⟨o,run,length⟩ := haltsLayered2 c π L dom
  refine ⟨o,run,length,?_⟩
  change decodeWit o = extractLayered2 c π L
  have sem : decodeWit o = Eden mem6 mpwX (layeredIR2 descentBody) c π L :=
    congrArg decodeWit (den_of_run (show regs ≤ mem6 by decide) wf_layeredIR2 run)
  by_cases kind : isS π = true
  · rw [extractLayered2,if_pos kind,if_pos dom]
    exact sem
  · rw [extractLayered2,if_neg kind]
    exact sem.trans (edenLayered_W2 c π L (by simp only [outCap] at hp; omega) (Bool.eq_false_iff.mpr kind))

/-- `layeredCertifiedWith2` with `LayeredComputes2` discharged: the stage-2 certificate from the descent law and the
node theorem. (Once `LayeredEdenLaw2` is proved, applying it here leaves `NodeBase2` as the only hypothesis.) -/
theorem layeredCertifiedWithEN2 (eden : LayeredEdenLaw2) (hnode : NodeBase2) :
    CertificateR declared6 submissionLayered2 :=
  layeredCertifiedWith2 eden layeredComputes2 hnode

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.edenLayered_W2
#print axioms Multiproof.SmallCapsX2.layeredComputes2
#print axioms Multiproof.SmallCapsX2.layeredCertifiedWithEN2
