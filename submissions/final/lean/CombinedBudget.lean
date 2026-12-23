-- Shared extractor dispatch, machine initialization and parsing bounds.
import Subfield32Budget
import CompactBCert
import Lvm6Inner4XDesc
import LvmXSearch
import PackedBundle0183Part1

set_option autoImplicit false
set_option maxRecDepth 500000

namespace Lvm6.CombinedCert

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm.Bip (idxIR4TDyn wf_idxIR4TDyn idxIR4TDyn_eq_and_bounds)
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (pzB capWB htB lvB occB zpB wBB bXB tPB msgsB msgB nChB chainOKB frontDB
  fillTabB reqsB reqOKB fill_okB witOfB RowsDB HeapHoldsB NDB)
open Lvm6.Inner4Ary.XDesc (decInner4 DecOk4 decOk4_main sizeIR_decInner4_le)
open scoped NNReal ENNReal

abbrev descBcC := Lvm6.Subfield32.Desc.descBcC

/-! ## 2. Unified 2-format extractor IR (`parseFinalIR`, `extIRFinal`, `extXFinal`, `EXFinal`) -/

/-- `1` iff proof byte 7 is `0x03` (Step-16 `1-SP`). -/
def rIsB : ℕ := 75
/-- Scratch flag for `shortFrontBytes ≤ |π|`. -/
def rSzLo : ℕ := 76
/-- Scratch flag for `|π| ≤ shortFrontBytes + payloadBytes`. -/
def rSzHi : ℕ := 77

/-- Parse flags:
* `rIsK  := (|π| > 0) && ((word5 &&& 0xFF) == 0x53)` (`isS π`)
* `rIsB  := (word5 >>> 56) == 0x03` (`Cert.isB π`)
* `rIsSz := logicalFrontB ≤ |π| ∧ |π| ≤ pzBC` (`SizeBC |π|`). -/
def parseFinalPs : List Prim :=
  [.const rK 0xFF, .op .and rT rB0 rK, .const rK kindS, .op .eq rIsK rT rK,
   .const rK 0, .op .ltu rSzLo rK rLen, .op .and rIsK rIsK rSzLo,
   .const rK 56, .op .shr rT rB0 rK, .const rK 3, .op .eq rIsB rT rK,
   .const rK (toWord logicalFrontB), .op .ltu rT rLen rK, .const rK 0, .op .eq rSzLo rT rK,
   .const rK (toWord (pzBC + 1)), .op .ltu rSzHi rLen rK,
   .op .and rIsSz rSzLo rSzHi]

/-- Top-level header/kind/size parser (`rLen := tape[4]`, `rB0 := tape[5]`, `parseFinalPs`). -/
def parseFinalIR : XIR :=
  .seq (readAt rLen 4) (.seq (readAt rB0 5) (.blk parseFinalPs))

/-- **Unified 2-format extractor IR**:
* `rIsK = 0` (`W` proof): `wIR`;
* `rIsK ≠ 0 ∧ rIsB ≠ 0 ∧ rIsSz ≠ 0` (Step-16 `0x03`): `decB`;
* `rIsK ≠ 0 ∧ rIsB ≠ 0 ∧ rIsSz = 0`: no-op `.blk []`;
* `rIsK ≠ 0 ∧ rIsB = 0` (`VInner4` `0x02`): `dec4`. -/
def extIRFinal (decB dec4 : XIR) : XIR :=
  .seq parseFinalIR (.ite rIsK (.ite rIsB (.ite rIsSz decB (.blk [])) dec4) wIR)

/-- **The deployed unified 2-format extractor `XProg`** (`mem = 2^36`, `mpw = 3`). -/
def extXFinal : XProg :=
  toProg XB.mem6B mpwX (extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4)

/-- The contract's `Computes` domain. -/
def InDomFinal (c : Digest) (π : Proof) (L : Log) : Prop :=
  π.size ≤ 8 * outCap ∧ (∀ e ∈ L, e.1.size < 2 ^ 64) ∧ (extractorInput c π L).length ≤ 2 ^ 64

instance (c : Digest) (π : Proof) (L : Log) : Decidable (InDomFinal c π L) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Verification key read from either Step-16 DIET-Wire v2 (`0x03`, bytes `72..104`) or
`VInner4` (`0x02`, bytes `88..120`), used only for the out-of-domain search branch. -/
def hdrKeyFinal (π : Proof) : Digest :=
  if Lvm6.Cert.isB π then hdrKey6BC π else Lvm.digestAt π 88

/-- **The deployed unified 2-format extractor specification (`EXFinal`)**:
on the contract's `Computes` domain, the exact denotation of `extXFinal`; outside the domain,
`search` for `S` proofs and `WitnessSending.decode` for `W` proofs. -/
def EXFinal (A : Digest → Digest → Signed → Bool) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π then
    if InDomFinal c π L then
      Eden XB.mem6B mpwX (extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4) c π L
    else search A (hdrKeyFinal π) c
  else decode π

/-- State immediately after `parseFinalIR` on input tape `inp` (shared entry state of `decB` and `decInner4`). -/
def initStFinal (inp : List Word) : St :=
  semXIR inp.toArray parseFinalIR (initSt (XB.mem6B + mpwX * inp.length))

/-! ## 3. Well-formedness, cost, size, and `parseFinalIR` semantics -/

theorem wf_parseFinalIR : WF parseFinalIR := by
  simp +decide only [parseFinalIR, readAt, parseFinalPs, WF, Writes, Prim.dst,
    List.mem_cons, List.mem_nil_iff, rA, rLen, rK, rT, rB0, rIsK, rIsSz, rIsB, rSzLo, rSzHi,
    regs, cTmp, cOne, forall_eq_or_imp, exists_eq_or_imp, forall_eq, exists_eq_left,
    or_false, and_true, true_and, false_or, or_self, IsEmpty.forall_iff, not_false_eq_true, implies_true]

theorem noLoopT_parseFinalIR : NoLoopT parseFinalIR := by
  simp [parseFinalIR, readAt, NoLoopT]

theorem wf_wIR : WF wIR := by
  simp +decide only [wIR, wPre, readAt, wCntPs, wBody, WF, Writes, Prim.dst,
    List.mem_cons, List.mem_nil_iff, rA, rLen, rK, rCnt, rT, rW, rPos, rC, regs, cTmp, cOne,
    forall_eq_or_imp, exists_eq_or_imp, forall_eq, exists_eq_left, or_false, and_true, true_and,
    false_or, or_self, IsEmpty.forall_iff, not_false_eq_true, implies_true]

theorem parseFinalIR_o (I : Array Word) (s : St) : (semXIR I parseFinalIR s).o = s.o := by
  simp only [parseFinalIR, readAt, semXIR]

theorem size_initSt (m : ℕ) : (initSt m).M.size = m := by
  rw [initSt_M, size_runPrims, Array.size_replicate]

theorem initStFinal_inv (inp : List Word) : Inv (initStFinal inp).M :=
  inv_sem inp.toArray wf_parseFinalIR (inv_initSt (by simp only [regs, XB.mem6B]; omega))

theorem initStFinal_o (inp : List Word) : (initStFinal inp).o = #[] := by
  rw [initStFinal, parseFinalIR_o, initSt_o]

theorem initStFinal_size (inp : List Word) :
    (initStFinal inp).M.size = XB.mem6B + mpwX * inp.length := by
  rw [initStFinal, size_sem, size_initSt]

theorem sizeIR_parseFinalIR : sizeIR parseFinalIR ≤ 45 := by decide

theorem sizeIR_wIR : sizeIR wIR ≤ 45 := by decide

theorem cost_parseFinalIR (t : ℕ) : cost parseFinalIR t ≤ 60 := by
  simp only [parseFinalIR, readAt, parseFinalPs, cost, blkSteps, List.length_cons, List.length_nil]
  decide

theorem cost_wIR (t : ℕ) : cost wIR t = 23 + 8 * t := by
  simp +decide only [wIR, wPre, readAt, wCntPs, wBody, cost, blkSteps,
    List.length_cons, List.length_nil, Aff.eval, Nat.div_one, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.zero_add, Nat.one_mul]
  omega

private theorem parseFinalIR_regs (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I parseFinalIR s).M rIsK =
      ((if I.getD 5 0 &&& 0xFF = kindS then 1 else 0) &&& (if (0 : Word) < I.getD 4 0 then 1 else 0)) ∧
    rd (semXIR I parseFinalIR s).M rIsB =
      (if I.getD 5 0 >>> 56 = 3 then 1 else 0) ∧
    rd (semXIR I parseFinalIR s).M rIsSz =
      ((if (if I.getD 4 0 < toWord logicalFrontB then 1 else 0) = (0 : Word) then 1 else 0) &&&
       (if I.getD 4 0 < toWord (pzBC + 1) then 1 else 0)) := by
  have hs := hM.1
  simp only [regs] at hs
  simp only [parseFinalIR, readAt, parseFinalPs, semXIR, runPrims, List.foldl, Prim.run,
    rA, rLen, rK, rT, rB0, rIsK, rIsSz, rIsB, rSzLo, rSzHi]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (clear * - s hs; omega) | (simp only [size_set]; (clear * - s hs; omega))) only
      [rd_set_self, rd_set_ne, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
       BitVec.ofNat_eq_ofNat, Array.getD_eq_getD_getElem?, XOp.eval]

private theorem word0_byte_val (c : Digest) (π : Proof) (L : Log) (hpos : 0 < π.size) :
    ((extractorInput c π L).toArray.getD 5 0 &&& 0xFF).toNat = (π.data.getD 0 0).toNat ∧
    ((extractorInput c π L).toArray.getD 5 0 >>> 56).toNat = (π.data.getD 7 0).toNat := by
  have h5 : (extractorInput c π L).toArray.getD 5 0 =
      (packBytes π.data.toList)[0]'(by rw [packBytes_length, ← WitnessSending.size_eq_length]; omega) := by
    rw [getD_toArray]
    simpa [Nat.add_zero] using tape_getD_proof c π L (j := 0) (by omega)
  have hpack : ((packBytes π.data.toList)[0]'(by rw [packBytes_length, ← WitnessSending.size_eq_length]; omega)) =
      toWord (∑ k ∈ Finset.range 8, (π.data.toList.getD k 0).toNat * 256 ^ k) := by
    simpa using packBytes_getElem π.data.toList (j := 0) (by rw [packBytes_length, ← WitnessSending.size_eq_length]; omega)
  have hsumLt : (∑ k ∈ Finset.range 8, (π.data.toList.getD k 0).toNat * 256 ^ k) < 2 ^ 64 := by
    have h1 : ∀ k ∈ Finset.range 8, (π.data.toList.getD k 0).toNat * 256 ^ k ≤ 255 * 256 ^ k := fun k _ =>
      Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (UInt8.toNat_lt _))
    exact (Finset.sum_le_sum h1).trans_lt (by decide)
  have hget : ∀ k, π.data.toList.getD k 0 = π.data.getD k 0 := fun k => by
    simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]
  have htoNat : ((extractorInput c π L).toArray.getD 5 0).toNat =
      ∑ k ∈ Finset.range 8, (π.data.getD k 0).toNat * 256 ^ k := by
    rw [h5, hpack, toNat_toWord hsumLt]
    exact Finset.sum_congr rfl fun k _ => by rw [hget k]
  have h7 : (∑ k ∈ Finset.range 8, (π.data.getD k 0).toNat * 256 ^ k) =
      (π.data.getD 0 0).toNat + 256 * ((π.data.getD 1 0).toNat + 256 * ((π.data.getD 2 0).toNat +
        256 * ((π.data.getD 3 0).toNat + 256 * ((π.data.getD 4 0).toNat + 256 * ((π.data.getD 5 0).toNat +
          256 * ((π.data.getD 6 0).toNat + 256 * (π.data.getD 7 0).toNat)))))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]; ring
  have hb0 := UInt8.toNat_lt (π.data.getD 0 0)
  have hb1 := UInt8.toNat_lt (π.data.getD 1 0)
  have hb2 := UInt8.toNat_lt (π.data.getD 2 0)
  have hb3 := UInt8.toNat_lt (π.data.getD 3 0)
  have hb4 := UInt8.toNat_lt (π.data.getD 4 0)
  have hb5 := UInt8.toNat_lt (π.data.getD 5 0)
  have hb6 := UInt8.toNat_lt (π.data.getD 6 0)
  have hb7 := UInt8.toNat_lt (π.data.getD 7 0)
  constructor
  · rw [BitVec.toNat_and, show (0xFF : Word).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, htoNat, h7]
    omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, htoNat, h7]
    omega

theorem parseFinalIR_flags (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64)
    (s : St) (hM : Inv s.M) :
    let s1 := semXIR (extractorInput c π L).toArray parseFinalIR s
    (rd s1.M rIsK ≠ 0 ↔ isS π = true) ∧
    (0 < π.size → (rd s1.M rIsB ≠ 0 ↔ Lvm6.Cert.isB π = true)) ∧
    (rd s1.M rIsSz ≠ 0 ↔ SizeBC π.size) := by
  intro s1
  obtain ⟨hK, hB, hSz⟩ := parseFinalIR_regs (extractorInput c π L).toArray s hM
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlt0 : ((0 : Word) < toWord π.size) ↔ 0 < π.size := by
    rw [BitVec.lt_def, toNat_toWord hπ]; rfl
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [s1]; rw [hK, h4]
    by_cases hpos : 0 < π.size
    · rw [if_pos (hlt0.mpr hpos)]
      have h0 := (word0_byte_val c π L hpos).1
      have hkind : ((extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS) ↔ isS π = true := by
        constructor
        · intro heq
          have hn := congrArg BitVec.toNat heq
          rw [h0] at hn
          have hb : π.data.getD 0 0 = sByte := UInt8.toNat_inj.mp hn
          simp [isS, hb]
        · intro hs
          have hb : π.data.getD 0 0 = sByte := beq_iff_eq.mp hs
          apply BitVec.eq_of_toNat_eq
          rw [h0, hb]; rfl
      by_cases hk : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS
      · rw [if_pos hk]; exact ⟨fun _ => hkind.mp hk, fun _ => by decide⟩
      · rw [if_neg hk]; exact ⟨fun h => absurd (by decide : ((0 : Word) &&& 1) = 0) h, fun hs => absurd (hkind.mpr hs) hk⟩
    · rw [if_neg (fun h => hpos (hlt0.mp h))]
      have h0 : π.data.size = 0 := by change π.size = 0; omega
      have hget0 : π.data.getD 0 0 = 0 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
      have hisF : isS π = false := by simp [isS, hget0, sByte]
      rw [hisF]
      constructor
      · intro h; exfalso; apply h; split_ifs <;> decide
      · intro h; cases h
  · intro hpos
    dsimp only [s1]; rw [hB]
    have h7 := (word0_byte_val c π L hpos).2
    have hisB : ((extractorInput c π L).toArray.getD 5 0 >>> 56 = 3) ↔ Lvm6.Cert.isB π = true := by
      constructor
      · intro heq
        have hn := congrArg BitVec.toNat heq
        rw [h7] at hn
        have hb : π.data.getD 7 0 = 0x03 := UInt8.toNat_inj.mp hn
        simp [Lvm6.Cert.isB, hb]
      · intro hb
        have heq : π.data.getD 7 0 = 0x03 := beq_iff_eq.mp hb
        apply BitVec.eq_of_toNat_eq
        rw [h7, heq]; rfl
    by_cases h3 : (extractorInput c π L).toArray.getD 5 0 >>> 56 = 3
    · rw [if_pos h3]; exact ⟨fun _ => hisB.mp h3, fun _ => by decide⟩
    · rw [if_neg h3]; exact ⟨fun h => absurd rfl h, fun hb => absurd (hisB.mpr hb) h3⟩
  · dsimp only [s1]; rw [hSz, h4]
    have hlo : (toWord π.size < toWord logicalFrontB) ↔ π.size < logicalFrontB := by
      rw [BitVec.lt_def, toNat_toWord hπ, toNat_toWord (by decide : logicalFrontB < 2 ^ 64)]
    have hhi : (toWord π.size < toWord (pzBC + 1)) ↔ π.size ≤ pzBC := by
      rw [BitVec.lt_def, toNat_toWord hπ,
        toNat_toWord (by decide : pzBC + 1 < 2 ^ 64)]
      omega
    by_cases h1 : π.size < logicalFrontB
    · rw [ite_eq_left (hlo.mpr h1)]
      have hne : (1 : Word) ≠ 0 := by decide
      rw [ite_eq_right hne]
      constructor
      · intro h; exfalso; apply h; split_ifs <;> decide
      · intro hs; exact absurd hs.1 (by omega)
    · rw [ite_eq_right (fun h => h1 (hlo.mp h)), ite_eq_left rfl]
      by_cases h2 : π.size ≤ pzBC
      · rw [ite_eq_left (hhi.mpr h2)]
        exact ⟨fun _ => ⟨by omega, h2⟩, fun _ => by decide⟩
      · rw [ite_eq_right (fun h => h2 (hhi.mp h))]
        exact ⟨fun h => absurd (by decide : ((1 : Word) &&& 0) = 0) h, fun hs => absurd hs.2 h2⟩

end Lvm6.CombinedCert
