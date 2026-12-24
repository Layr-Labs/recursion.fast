import SmallCapsMachineFacts
import Lvm6WOnly

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X

theorem parsed_length (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I (parseIR packedBytes) s).M rLen = I.getD 4 0 := by
  have size := inv.1
  simp only [regs] at size
  simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
  simp (disch := first | decide | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne]

  rw [rd_set_self (by omega : 64 < s.M.size)]
  rfl

theorem wf_checkSize : WF checkFallbackSize := by
  simp [checkFallbackSize, WF, Prim.dst, rK, rB0]

theorem checkSize_sem (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I checkFallbackSize s).M rB0 =
      rd s.M rIsSz ||| (if rd s.M rLen = toWord answerFallbackBytes then 1 else 0) ∧
    rd (semXIR I checkFallbackSize s).M rIsSz = rd s.M rIsSz ∧
    (semXIR I checkFallbackSize s).o = s.o := by
  have size := inv.1
  simp only [regs] at size
  simp only [checkFallbackSize, semXIR, runPrims, List.foldl, Prim.run, rLen, rK, rB0, rIsSz]
  simp (disch := first | decide | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne, XOp.eval]

  rw [rd_set_self (by omega : 66 < s.M.size)]
  exact ⟨rfl, trivial, trivial⟩

theorem dispatchSizes (c : Digest) (π : Proof) (L : Log) (s : St) (inv : Inv s.M) (size : π.size < 2^64) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I (parseIR packedBytes) s
    let u := semXIR I checkFallbackSize t
    (rd u.M rIsSz ≠ 0 ↔ π.size = packedBytes) ∧
    (rd u.M rB0 ≠ 0 ↔ π.size = packedBytes ∨ π.size = answerFallbackBytes) := by
  dsimp only
  let I := (extractorInput c π L).toArray
  let t := semXIR I (parseIR packedBytes) s
  have hw : WF (parseIR packedBytes) :=
    (wf_extIRWith (pz := packedBytes) (show WF (.blk []) by simp [WF])).1
  have invt : Inv t.M := inv_sem I hw inv
  have length : I.getD 4 0 = toWord π.size := by rw [getD_toArray,tape_getD4]
  have pack : toWord π.size = toWord packedBytes ↔ π.size = packedBytes := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat h
      simpa only [toNat_toWord size, toNat_toWord (by decide : packedBytes < 2^64)] using z
    · intro h; rw [h]
  have fall : toWord π.size = toWord answerFallbackBytes ↔ π.size = answerFallbackBytes := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat h
      simpa only [toNat_toWord size, toNat_toWord (by decide : answerFallbackBytes < 2^64)] using z
    · intro h; rw [h]
  have base := parse_regs packedBytes I s inv
  have ⟨flag,kept,_⟩ := checkSize_sem I t invt
  rw [flag,kept,base,parsed_length I s inv,length]
  change ((if toWord π.size = toWord packedBytes then (1:Word) else 0) ≠ 0 ↔ _) ∧ _
  rw [show BitVec.ofNat 64 packedBytes = toWord packedBytes from rfl]
  by_cases a : π.size = packedBytes <;> by_cases b : π.size = answerFallbackBytes
  · simp [if_pos (pack.mpr a), if_pos (fall.mpr b), a,b] <;> decide
  · simp [if_pos (pack.mpr a), if_neg (fun h => b (fall.mp h)), a,b]
  · simp [if_neg (fun h => a (pack.mp h)), if_pos (fall.mpr b), a,b] <;> decide
  · simp [if_neg (fun h => a (pack.mp h)), if_neg (fun h => b (fall.mp h)), a,b]

end Multiproof.SmallCaps

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X

theorem parser_flagS (c : Digest) (p : Proof) (L : Log) (hS : isS p = true)
    (s : St) (inv : Inv s.M) :
    rd (semXIR (extractorInput c p L).toArray (parseIR packedBytes) s).M rIsK ≠ 0 := by
  have b : p.data.getD 0 0 = sByte := beq_iff_eq.mp hS
  have h0 : p.data[0]? = some sByte := by
    rw [Array.getD_eq_getD_getElem?] at b
    cases h : p.data[0]? with
    | none => rw [h] at b; contradiction
    | some x => rw [h] at b; simpa using b
  have e : (extractorInput c p L).toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [W.lowByte,getD_toArray,W.tape_byte0 c p L h0]
    rfl
  rw [W.parse_isK _ _ _ inv,if_pos e]
  decide

theorem parser_flagW_or_empty (c : Digest) (p : Proof) (L : Log) (hW : isS p = false)
    (s : St) (inv : Inv s.M) :
    rd (semXIR (extractorInput c p L).toArray (parseIR packedBytes) s).M rIsK = 0 ∨ p.size = 0 := by
  rcases h : p.data[0]? with _ | b
  · rw [Array.getElem?_eq_none_iff] at h
    exact Or.inr (by change p.data.size = 0; omega)
  · left
    have hne : (extractorInput c p L).toArray.getD 5 0 &&& 0xFF ≠ kindS := by
      intro eq
      have y := congrArg BitVec.toNat eq
      rw [W.lowByte,getD_toArray,W.tape_byte0 c p L h] at y
      have hb : b = sByte := UInt8.toNat_inj.mp y
      have g : p.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?,h]; rfl
      simp [isS,g,hb] at hW
    rw [W.parse_isK _ _ _ inv,if_neg hne]

end Multiproof.SmallCaps
