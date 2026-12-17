-- Unified 2-format extractor program (`extXFinal`), specification (`EXFinal`), structural & budget
-- obligations (`decOkBC_main`, `sizeFinal`, `computesFinal`), and branch evaluators (`wBranchFinal`,
-- `edenFinal_B`, `edenFinal_4`) for Step-16 `1-SP` (`0x03`, `decBOfC frontAllBCDyn descBcC`) +
-- 3-mode 4-ary `VInner4` (`0x02`, `decInner4`). ZERO legacy 3L / P17 / Pure-Leaf_16 / SmallCaps imports!
import Subfield32Budget
import CompactBCert
import Lvm6Inner4XDesc
import LvmXSearch
import Lvm6Step16Def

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

/-! ## 1. Step-16 `1-SP` (`0x03`) decoder obligations (`decOkBC_main`, `sizeIR_decBC`) -/

abbrev descBcC := Lvm6.Subfield32.Desc.descBcC

theorem descOkGBcC : XB.DescOkGB Lvm6.CombinedCert.descBcC := Lvm6.Subfield32.descent_ok

theorem decOkBC_main : DecOkBC (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) where
  wf := ⟨wf_frontAllBCDyn, Lvm6.CombinedCert.descOkGBcC.wf, wf_nodeOutIRBC⟩
  bounds c π L s hSz hq ht hInv hMem := by
    have hπ7 : π.size + 7 < 2 ^ 64 := sizeBC_lt hSz
    have hpL60 : posL π.size ≤ 2 ^ 60 := by
      have := hSz.2; unfold posL pzBC shortFrontBytes payloadBytes at *; omega
    let I := (extractorInput c π L).toArray
    have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
    have hpLRoom : pLSlot < s.M.size := by
      have : pLSlot < XB.mem6B := by unfold pLSlot denseBase XB.mem6B; decide
      omega
    obtain ⟨hM0, hz0, -, hPL0⟩ := dynPLIR_sem I s hInv hpLRoom hπ7 hI4
    let s0 := semXIR I dynPLIR s
    have hPL0v : rd s0.M pLSlot = toWord (posL π.size) := by simpa [s0] using hPL0 pLSlot (by decide)
    have hlog := log_le_input c π L
    have hszB : bXB + L.length + L.length ≤ s0.M.size := by
      change bXB + L.length + L.length ≤ (semXIR I dynPLIR s).M.size
      rw [hz0]; simp only [XB.mem6B, bXB, mpwX] at hMem ⊢; omega
    obtain ⟨-, hbIdx⟩ := idxIR4TDyn_eq_and_bounds (bX := bXB) (pLAddr := pLSlot) (pL := posL π.size)
      (by decide) (by unfold pLSlot denseBase bXB; omega) (by unfold bXB; decide) hpL60
      c π L rfl hq ht s0 hM0 hszB hPL0v
    let s1 := semXIR I (idxIR4TDyn bXB pLSlot) s0
    have hM1 : Inv s1.M := inv_sem I (wf_idxIR4TDyn bXB pLSlot) hM0
    have hz1 : s1.M.size = s.M.size := (size_sem ..).trans hz0
    let s2 := semXIR I recoverPrefixB s1
    have hM2 : Inv s2.M := inv_sem I wf_recoverPrefixB hM1
    have hz2 : s2.M.size = s.M.size := (size_sem ..).trans hz1
    obtain ⟨hM3, hz3, -, hPL3⟩ := dynPLIR_sem I s2 hM2 (by rw [hz2]; exact hpLRoom) hπ7 hI4
    let s3 := semXIR I dynPLIR s2
    have hPL3v : rd s3.M pLSlot = toWord (posL π.size) := by simpa [s3] using hPL3 pLSlot (by decide)
    let s4 := semXIR I resetDenseB s3
    have hM4 : Inv s4.M := inv_sem I wf_resetDenseB hM3
    have hsz4 : chEnd ≤ s4.M.size := by
      have : chEnd ≤ XB.mem6B := by decide
      have hz4 : s4.M.size = s.M.size := (size_sem ..).trans (hz3.trans hz2)
      omega
    have hPL4 : rd s4.M pLSlot = toWord (posL π.size) :=
      (resetHeapB I s3 pLSlot (by decide)).trans hPL3v
    have hmodel := virtualOf_model c π L s4 hSz.1 hM4 (resetScratchB I s3 hM3)
    have htabLen : tabBC.length ≤ 8192 := by rw [tabBC_length, chainOKB.2.1]; norm_num
    have hcb := bounds_denseChainDyn c π L nChB tabBC htabLen hSz.1 hq ht s4 hmodel hsz4 hPL4
    rw [decBOfC, frontAllBCDyn, bodyIRBCDyn]
    exact ⟨⟨boundsOk_of_noLoopT' noLoop_dynPLIR _, hbIdx, boundsOk_of_noLoopT' noLoop_recoverPrefixB _,
        boundsOk_of_noLoopT' noLoop_dynPLIR _, boundsOk_of_noLoopT' noLoop_resetDenseB _,
        hcb, boundsOk_of_noLoopT' noLoopT_readsIRBCDyn _⟩,
      boundsOk_of_noLoopT' Lvm6.CombinedCert.descOkGBcC.noLoopT _, boundsOk_of_noLoopT' noLoopT_nodeOutIRBC _⟩
  cost t := by
    have hf := cost_frontAllBCDyn_le t
    have hd : cost Lvm6.CombinedCert.descBcC t ≤ 103000000000000 := by
      rw [Lvm6.Subfield32.Static.cost_fixed _ _
        ((Lvm6.Subfield32.Static.fixed_iff _).mp Lvm6.Subfield32.descent_checked.2.1)]
      exact Lvm6.Subfield32.descent_checked.2.2.2.1
    have hout := cost_nodeOutIRBC t
    have e : cost (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) t =
        cost frontAllBCDyn t + (cost Lvm6.CombinedCert.descBcC t + cost nodeOutIRBC t + 1) + 1 := rfl
    rw [e]
    have h48 : (2 : Nat) ^ 48 - 2 ^ 36 - 1000 = 281406257232920 := by norm_num
    rw [h48]
    generalize cost frontAllBCDyn t = cf at hf ⊢
    generalize cost Lvm6.CombinedCert.descBcC t = cd at hd ⊢
    generalize cost nodeOutIRBC t = co at hout ⊢
    omega
  outs t := by
    have h1 := outs_nodeOutIRBC t
    have h0 : outs frontAllBCDyn t = 0 := outs_frontAllBCDyn t
    simp only [decBOfC, outs, h0, Lvm6.CombinedCert.descOkGBcC.outs, outCap]
    omega

theorem sizeIR_decBC : sizeIR (decBOfC frontAllBCDyn Lvm6.CombinedCert.descBcC) ≤ 525000 := by
  have h1 := sizeIR_frontAllBCDyn
  have h2 : sizeIR Lvm6.CombinedCert.descBcC ≤ 362000 := Lvm6.Subfield32.descent_checked.2.2.2.2
  have h3 := sizeIR_nodeOutIRBC
  rw [decBOfC, sizeIR_seq, sizeIR_seq]
  generalize sizeIR frontAllBCDyn = a at h1 ⊢
  generalize sizeIR Lvm6.CombinedCert.descBcC = b at h2 ⊢
  generalize sizeIR nodeOutIRBC = c at h3 ⊢
  omega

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

theorem wf_extIRFinal {decB dec4 : XIR} (hB : WF decB) (h4 : WF dec4) :
    WF (extIRFinal decB dec4) :=
  ⟨wf_parseFinalIR, ⟨⟨⟨hB, by simp [WF]⟩, h4⟩, wf_wIR⟩⟩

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

theorem sizeFinal : extXFinal.body.size ≤ progCap := by
  have hB := sizeIR_decBC
  have h4 := sizeIR_decInner4_le
  have hp := sizeIR_parseFinalIR
  have hw := sizeIR_wIR
  have hinit : blkSteps initPs.length ≤ 10 := by decide
  have hblk0 : blkSteps ([] : List Prim).length ≤ 10 := by decide
  simp only [extXFinal, toProg, size_compile, extIRFinal, sizeIR, progCap]
  generalize sizeIR (decBOfC frontAllBCDyn descBcC) = sB at hB ⊢
  generalize sizeIR decInner4 = s4 at h4 ⊢
  generalize sizeIR parseFinalIR = sP at hp ⊢
  generalize sizeIR wIR = sW at hw ⊢
  generalize blkSteps initPs.length = sI at hinit ⊢
  generalize blkSteps ([] : List Prim).length = s0 at hblk0 ⊢
  omega

theorem fuel_covers_final (t : ℕ) :
    XB.mem6B + mpwX * t + cost (extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4) t + 8 ≤ XB.fuel6B t := by
  have hB := decOkBC_main.cost t
  have h4 := decOk4_main.cost t
  have hp := cost_parseFinalIR t
  have hw := cost_wIR t
  have hblk0 : blkSteps ([] : List Prim).length = 1 := by decide
  have h48 : (2 : ℕ) ^ 48 - 2 ^ 36 - 1000 = 281406257232920 := by norm_num
  rw [h48] at hB h4
  simp only [extIRFinal, cost, hblk0, hw, XB.mem6B, mpwX, XB.fuel6B]
  generalize cost parseFinalIR t = cp at hp ⊢
  generalize cost (decBOfC frontAllBCDyn descBcC) t = cB at hB ⊢
  generalize cost decInner4 t = c4 at h4 ⊢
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

/-! ## 4. Halting, `Computes`, and branch evaluators (`wBranchFinal`, `edenFinal_B`, `edenFinal_4`) -/

theorem haltsFinal (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, extXFinal.run (extractorInput c π L) (XB.fuel6B (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by unfold outCap; decide)
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have hwf := wf_extIRFinal decOkBC_main.wf decOk4_main.wf
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hsz0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := size_initSt _
  have ho0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).o = #[] := initSt_o _
  generalize hs0 : initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 hsz0 ho0
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ (extractorInput c π L).length := tape_length c π L
  have h1 : Inv (semXIR (extractorInput c π L).toArray parseFinalIR s0).M := inv_sem _ wf_parseFinalIR h0
  have hsz1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := (size_sem ..).trans hsz0
  have ho1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).o = #[] :=
    (parseFinalIR_o _ s0).trans ho0
  obtain ⟨hfK, hfB, hfSz⟩ := parseFinalIR_flags c π L hπ64 s0 h0
  generalize hs1 : semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at h1 hsz1 ho1 hfK hfB hfSz
  have hB : BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length
      (extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4) s0 := by
    rw [extIRFinal, boundsOk_seq]
    refine ⟨boundsOk_of_noLoopT' noLoopT_parseFinalIR _, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [ite_eq_left hk]
      exact boundsOk_of_safe (safe_wIR hπ64 h4 (by omega)) wf_wIR s1 h1
    · rw [ite_eq_right hk, boundsOk_ite]
      by_cases hb : rd s1.M rIsB = 0
      · rw [ite_eq_left hb]
        exact decOk4_main.bounds c π L s1 hπ64 hq ht h1 (le_of_eq hsz1.symm)
      · rw [ite_eq_right hb, boundsOk_ite]
        by_cases hz : rd s1.M rIsSz = 0
        · rw [ite_eq_left hz]; trivial
        · rw [ite_eq_right hz]
          exact decOkBC_main.bounds c π L s1 (hfSz.mp hz) hq ht h1 (le_of_eq hsz1.symm)
  have hrun := run_toProg (mem := XB.mem6B) (mpw := mpwX)
    (P := extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4)
    (input := extractorInput c π L) (f := XB.fuel6B (extractorInput c π L).length)
    hreg hwf (by rw [hs0]; exact hB) (fuel_covers_final (extractorInput c π L).length)
  rw [hs0] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR (extractorInput c π L).toArray (extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4) s0 =
        semXIR (extractorInput c π L).toArray wIR s1 := by
      rw [extIRFinal, semXIR_seq, hs1, semXIR_ite, ite_eq_left hk]
    have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 hπ64]
    have hl := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem _ s1 h1 (by rw [hw]; omega)))
    simp only [ho1, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at hl
    rw [hl]; unfold outCap at hπ ⊢; omega
  · by_cases hb : rd s1.M rIsB = 0
    · have e : semXIR (extractorInput c π L).toArray (extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4) s0 =
          semXIR (extractorInput c π L).toArray decInner4 s1 := by
        rw [extIRFinal, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_left hb]
      have ho := outs_le (I := (extractorInput c π L).toArray) (extractorInput c π L).length decInner4 s1
        decOk4_main.wf h1 (decOk4_main.bounds c π L s1 hπ64 hq ht h1 (le_of_eq hsz1.symm))
      rw [ho1, ← e] at ho
      simp only [Array.size_empty, Nat.zero_add] at ho
      rw [Array.length_toList]
      exact ho.trans (decOk4_main.outs (extractorInput c π L).length)
    · by_cases hz : rd s1.M rIsSz = 0
      · have e : semXIR (extractorInput c π L).toArray (extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4) s0 =
            semXIR (extractorInput c π L).toArray (.blk []) s1 := by
          rw [extIRFinal, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hb,
            semXIR_ite, ite_eq_left hz]
        have hl : (semXIR (extractorInput c π L).toArray
            (extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4) s0).o.toList.length = 0 := by
          rw [e]; simp only [semXIR, runPrims_nil, ho1, Array.toList_empty, List.length_nil]
        rw [hl]; exact Nat.zero_le _
      · have e : semXIR (extractorInput c π L).toArray (extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4) s0 =
            semXIR (extractorInput c π L).toArray (decBOfC frontAllBCDyn descBcC) s1 := by
          rw [extIRFinal, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hb,
            semXIR_ite, ite_eq_right hz]
        have ho := outs_le (I := (extractorInput c π L).toArray) (extractorInput c π L).length
          (decBOfC frontAllBCDyn descBcC) s1 decOkBC_main.wf h1
          (decOkBC_main.bounds c π L s1 (hfSz.mp hz) hq ht h1 (le_of_eq hsz1.symm))
        rw [ho1, ← e] at ho
        simp only [Array.size_empty, Nat.zero_add] at ho
        rw [Array.length_toList]
        exact ho.trans (decOkBC_main.outs (extractorInput c π L).length)

theorem edenFinal_W (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden XB.mem6B mpwX (extIRFinal (decBOfC frontAllBCDyn descBcC) decInner4) c π L = decode π := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have ho0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).o = #[] := initSt_o _
  rw [Eden, den]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 ho0
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 hπ]
  have h1 : Inv (semXIR (extractorInput c π L).toArray parseFinalIR s0).M := inv_sem _ wf_parseFinalIR h0
  have ho1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).o = #[] :=
    (parseFinalIR_o _ s0).trans ho0
  have hfK := (parseFinalIR_flags c π L hπ s0 h0).1
  rw [extIRFinal, semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at h1 ho1 hfK
  have hk0 : rd s1.M rIsK = 0 := by
    by_contra hne
    have hs := hfK.mp hne
    rw [hW] at hs; cases hs
  rw [ite_eq_left hk0, wIR_sem _ s1 h1 (by rw [hw]; omega), ho1, hw, WitnessSending.decode]
  congr 1
  refine List.ext_getElem (by
    simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
    rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
  simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
  exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)

theorem computesFinal (A : Digest → Digest → Signed → Bool) :
    Computes extXFinal (EXFinal A) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsFinal c π L h1 h2 h3
  have hwf := wf_extIRFinal decOkBC_main.wf decOk4_main.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; decide) hwf ho
  by_cases hS : isS π = true
  · rw [EXFinal, ite_eq_left hS, ite_eq_left ⟨h1, h2, h3⟩, Eden, ← hd]
  · have hW : isS π = false := Bool.eq_false_iff.mpr hS
    rw [EXFinal, ite_eq_right hS,
      ← edenFinal_W c π L (lt_of_le_of_lt h1 (by unfold outCap; decide)) hW, Eden, ← hd]

theorem wBranchFinal (A : Digest → Digest → Signed → Bool) (c : Digest) (π : Proof) (L : Log)
    (hW : isS π = false) : EXFinal A c π L = decode π := by
  simp [EXFinal, hW]

private theorem denFinal_B_gen (decB dec4 : XIR) {c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hB : Lvm6.Cert.isB π = true) (hπ : isSizeBC π.size = true)
    (hπ64 : π.size < 2 ^ 64) :
    Eden XB.mem6B mpwX (extIRFinal decB dec4) c π L =
      decodeWit (semXIR (extractorInput c π L).toArray decB
        (initStFinal (extractorInput c π L))).o.toList := by
  have hpos : 0 < π.size := by
    have h1 := ((sizeBC_iff _).mp hπ).1
    have h2 : 0 < logicalFrontB := by decide
    omega
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  rw [Eden, den, initStFinal]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0
  obtain ⟨hfK, hfB, hfSz⟩ := parseFinalIR_flags c π L hπ64 s0 h0
  rw [extIRFinal, semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at hfK hfB hfSz
  rw [semXIR_ite, ite_eq_right (hfK.mpr hS), semXIR_ite, ite_eq_right ((hfB hpos).mpr hB),
    semXIR_ite, ite_eq_right (hfSz.mpr ((sizeBC_iff _).mp hπ))]

private theorem denFinal_4_gen (decB dec4 : XIR) {c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hB : Lvm6.Cert.isB π = false) (hpos : 0 < π.size)
    (hπ64 : π.size < 2 ^ 64) :
    Eden XB.mem6B mpwX (extIRFinal decB dec4) c π L =
      decodeWit (semXIR (extractorInput c π L).toArray dec4
        (initStFinal (extractorInput c π L))).o.toList := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  rw [Eden, den, initStFinal]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0
  obtain ⟨hfK, hfB, -⟩ := parseFinalIR_flags c π L hπ64 s0 h0
  rw [extIRFinal, semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at hfK hfB
  have hb0 : rd s1.M rIsB = 0 := by
    by_contra hne
    have hbt := (hfB hpos).mp hne
    rw [hB] at hbt; cases hbt
  rw [semXIR_ite, ite_eq_right (hfK.mpr hS), semXIR_ite, ite_eq_left hb0]

/-- On an in-domain Step-16 `1-SP` (`0x03`) proof with `isSizeBC π.size = true`, `EXFinal` evaluates
`decBOfC frontAllBCDyn descBcC` starting from `initStFinal (extractorInput c π L)`. -/
theorem exFinal_B_eq (A : Digest → Digest → Signed → Bool) {c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hB : Lvm6.Cert.isB π = true) (hπ : isSizeBC π.size = true)
    (hD : InDomFinal c π L) :
    EXFinal A c π L =
      decodeWit (semXIR (extractorInput c π L).toArray (decBOfC frontAllBCDyn descBcC)
        (initStFinal (extractorInput c π L))).o.toList := by
  rw [EXFinal, ite_eq_left hS, ite_eq_left hD]
  exact denFinal_B_gen (decBOfC frontAllBCDyn descBcC) decInner4 hS hB hπ
    (lt_of_le_of_lt hD.1 (by unfold outCap; decide))

/-- On an in-domain `VInner4` (`0x02`) proof (`isS π = true`, `isB π = false`), `EXFinal` evaluates
`decInner4` starting from `initStFinal (extractorInput c π L)`. -/
theorem exFinal_4_eq (A : Digest → Digest → Signed → Bool) {c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hB : Lvm6.Cert.isB π = false) (hpos : 0 < π.size)
    (hD : InDomFinal c π L) :
    EXFinal A c π L =
      decodeWit (semXIR (extractorInput c π L).toArray decInner4
        (initStFinal (extractorInput c π L))).o.toList := by
  rw [EXFinal, ite_eq_left hS, ite_eq_left hD]
  exact denFinal_4_gen (decBOfC frontAllBCDyn descBcC) decInner4 hS hB hpos
    (lt_of_le_of_lt hD.1 (by unfold outCap; decide))

private theorem decBOfC_sem_gen (I : Array Word) (frontB descB : XIR) (s : St) :
    semXIR I (decBOfC frontB descB) s =
      semXIR I nodeOutIRBC (semXIR I descB (semXIR I frontB s)) := rfl

private theorem decBOfC_size_gen (I : Array Word) (frontB descB : XIR) (s : St) :
    (semXIR I descB (semXIR I frontB s)).M.size = s.M.size := by
  rw [size_sem, size_sem]

private theorem nodeOutIRBC_decode (I : Array Word) (sPre : St) (q32 : Stack) (x : Hdr)
    (hI : Inv sPre.M) (hO : sPre.o = #[]) (hroom : tB6 + XB.halfStrideB ≤ sPre.M.size)
    (hH : HeapHoldsB sPre.M q32) (hTape : HdrTapeC I x) :
    decodeWit (semXIR I nodeOutIRBC sPre).o.toList = some (witOfB x q32) := by
  have h1 := nodeOutIRBC_sem I sPre hI hroom x.c' x.h hTape.2.2 hTape.2.1
  rw [hO, Array.toList_empty, List.nil_append] at h1
  have hleaf : leafStmt x.h 131072 = leafStmt x.h x.n.toNat := congrArg (leafStmt x.h) hTape.1.symm
  have h2 :
      Wit.node x.c' (leafStmt x.h 131072)
        (let tr0 := readTrace6 (blkLens Lvm6.Inner4Ary.Out.pure4OutSpec.trBlks) (XB.unpackRd sPre.M XB.tBA)
         ⟨Lvm6.Inner4Ary.Link4.reassemble4 Lvm6.Inner4Ary.planPure4_t7 tr0, tr0, sigOf (XB.unpackRd sPre.M XB.tBA) (15 * 2 ^ 11)⟩)
        (let tr1 := readTrace6 (blkLens Lvm6.Inner4Ary.Out.leaf4OutSpec.trBlks) (XB.unpackRd sPre.M XB.tBB)
         ⟨Lvm6.Inner4Ary.Link4.reassemble4 Lvm6.Inner4Ary.planLeaf4_t8 tr1, tr1, sigOf (XB.unpackRd sPre.M XB.tBB) (15 * 2 ^ 11)⟩) =
      witOfB x q32 := by
    refine (congrArg (fun d => Wit.node x.c' d _ _) hleaf).trans (XB.out_witOfB hH x)
  exact (congrArg decodeWit (h1.trans (congrArg witWords h2))).trans (XB.decodeWit_witOfB x q32)

/-- End-to-end Step-16 `1-SP` (`0x03`) output witness equality on `EXFinal`. -/
theorem exFinal_B_some (A : Digest → Digest → Signed → Bool) {c : Digest} {π : Proof} {L : Log}
    (q32 : Stack) (x : Hdr)
    (hTape : HdrTapeC (extractorInput c π L).toArray x)
    (hS : isS π = true) (hB : Lvm6.Cert.isB π = true) (hπ : isSizeBC π.size = true)
    (hD : InDomFinal c π L)
    (sPre : St)
    (hsPre : sPre = semXIR (extractorInput c π L).toArray descBcC
      (semXIR (extractorInput c π L).toArray frontAllBCDyn (initStFinal (extractorInput c π L))))
    (hI : Inv sPre.M) (hO : sPre.o = #[]) (hH : HeapHoldsB sPre.M q32) :
    EXFinal A c π L = some (witOfB x q32) := by
  have h1 := exFinal_B_eq A hS hB hπ hD
  have h2 : semXIR (extractorInput c π L).toArray (decBOfC frontAllBCDyn descBcC)
      (initStFinal (extractorInput c π L)) = semXIR (extractorInput c π L).toArray nodeOutIRBC sPre := by
    rw [decBOfC_sem_gen, ← hsPre]
  have hroom : tB6 + XB.halfStrideB ≤ sPre.M.size := by
    have hz : sPre.M.size = XB.mem6B + mpwX * (extractorInput c π L).length := by
      rw [hsPre, decBOfC_size_gen, initStFinal_size]
    rw [hz]; simp only [tB6, XB.halfStrideB, XB.mem6B]; omega
  rw [h1, h2]
  exact nodeOutIRBC_decode (extractorInput c π L).toArray sPre q32 x hI hO hroom hH hTape

end Lvm6.CombinedCert
