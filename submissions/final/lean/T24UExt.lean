/-
  CryptoOps RECURSION R12 (2026-12-12): the T24 union extractor program, on frozen PR #78
  (`85abf755b99007bb73f9af3f2999418ef5875fec`).

  `extIRT24` is PR #78's `extIRU3C` with the child dispatch replaced by Codex's checked T24 child decoder `dec24` at
  `pz24` (`extIRWithChild24`), the empty `pzG` branch kept, and R11F's T24 shape-B decoder `decBOf24` at `pzBC`.
  This module proves the program obligations PR #78 proves for `extIRU3C`: well-formedness, fuel, the program-size
  cap, halting with the output cap, `Computes` against `EXT24`, the `W` branch, and the two `S`-branch
  correspondences (the T24 child, from Codex's `descends24`; shape B, from R11F's `extEqBC_tape24`).

  Model-assisted (claude-opus-5-5); human-directed. Lineage: PR #78 (`CompactBCert`: `extIRU3C`, `haltsU3C`,
  `computesU3C`, `edenU3C_W`), Codex G3 (`dec24`, `safe_dec24`, `cost_dec24`, `outs_dec24`, `eden_child24`,
  `eden24_W`, `descends24`, `extEq6_at24`), R11F (`decBOf24`, `decOkBC24`, `sizeIR_decB24`, `extEqBC_tape24`).
-/
import G3C24UnionChild
import T24HOut

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The child branch on the union program -/

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open Lvm6.V.T24 (P17T24 shV24)
open Lvm6.V.T24N
open Lvm6.Ty

/-- **The T24 child on any union program with Codex's child dispatch** (`extEq6_at24` without `Avail`: the replay,
the extraction invariant and the log facts it uses, as hypotheses). -/
theorem eden_child_of24 (tail : XIR) {i : Hdr → TyInst6} {vk c : Digest} {π : Proof} {L : Log}
    {x : List UInt8} {h : List Ev} (hS : isS π = true)
    (hp : (scheme24 (instOfTy24 i) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hG : ExtGood24 i iface24 openingGood24 x h) (hD : W.InDomW c π L) (hBad : ¬ Bad L) :
    Eden XB.mem6B mpwX (extIRWithChild24 tail) c π L = some (extractMap24 (iface24 P17T24) c x h) := by
  obtain ⟨a, _, hr⟩ := ex_run24 hp
  have hlen : π.size = pz24 := ScheduleChain.replaySize24 _ vk π L x a h hr
  rw [eden_child24 tail XB.mem6B (by decide) hS hlen]
  obtain ⟨hI, hO, hH⟩ := descends24 XB.mem6B (by decide) hp hD.2.1 hD.2.2 hBad hG
  obtain ⟨t6, t7, t8, t12⟩ := hdrTape24 c π L x h hp
  rw [Eden, den, extIR24]
  set inp := extractorInput c π L
  have hreg : regs ≤ XB.mem6B := (show regs ≤ mem6 by decide).trans (by decide)
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz24 inp.toArray _ h0
  have hz5 := parse_regs pz24 inp.toArray _ h0
  have hb0 : π.data[0]? = some sByte := by
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      rw [← this, hlen, pz24_value]
      decide
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pz24 := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  rw [ite_eq_left hK5] at hk5
  rw [ite_eq_left hZ] at hz5
  rw [extIRWith, semXIR_seq, semXIR_ite, ite_eq_right (by rw [hk5]; decide), semXIR_ite,
    ite_eq_right (by rw [hz5]; decide), dec24, semXIR_seq, semXIR_seq]
  have hpre : semXIR inp.toArray descentIR24 (semXIR inp.toArray frontIR24 (semXIR inp.toArray (parseIR pz24)
      (initSt (XB.mem6B + mpwX * inp.length)))) = preOut24 XB.mem6B c π L := by
    rw [descentIR24, semXIR_seq]
    rfl
  rw [hpre]
  rw [outIR24_sem inp.toArray _ hI t6 (UInt64.toNat_lt _) (hdrView P17T24 x).c' (hdrView P17T24 x).h
    (hdrView P17T24 x).n.toNat t12 t8 t7 (UInt64.toNat_lt _), hO, Array.toList_empty, List.nil_append,
    out_witOf24 hH]
  exact decodeWit_witWords _ (fits_witOf24 _ _)

end Lvm6.X

/-! ## The union program -/

namespace Lvm6.CompactB.T24U

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open Lvm6.CompactB

/-- R11F's T24 shape-B decoder at PR #78's compact front and descent. -/
def decB24 : XIR := XB.T24H.decBOf24 frontIRBC descBcC

/-- **The T24 union extractor program**: Codex's T24 child at `pz24`, then PR #78's tail (empty at `pzG`, shape B at
`pzBC`). -/
def extIRT24 : XIR := extIRU24G pz24 dec24 (.blk []) decB24

theorem extIRT24_child : extIRT24 = extIRWithChild24 (tailU24 (.blk []) decB24) := rfl

/-- **The T24 union extractor** (the deployed `ext`). -/
def extXT24 : XProg := toProg XB.mem6B mpwX extIRT24

/-- **The T24 union extractor specification** (the deployed `E`; PR #78's `EXU3C` shape). -/
def EXT24 (A : Digest → Digest → Signed → Bool) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π = true then
    (if W.InDomW c π L then Eden XB.mem6B mpwX extIRT24 c π L else search A (hdrKey6 π) c)
  else decode π

theorem wf_extIRT24 : WF extIRT24 :=
  ⟨wf_parseIR _, ⟨wf_dec24, wf_parseIR _, decOkG_nil.wf, wf_parseIR _, decOkBC24.wf, by simp [WF]⟩, wf_wIR⟩

theorem fuel_coversT24 (t : Nat) : XB.mem6B + mpwX * t + cost extIRT24 t + 8 ≤ XB.fuel6B t := by
  have a := cost_dec24 t; have b := decOkG_nil.cost t
  have b' : cost decB24 t ≤ 2 ^ 48 - 2 ^ 33 + 8000 * t := decOkBC24.cost t
  have e : blkSteps 0 ≤ 8 := by simp [blkSteps]
  simp only [extIRT24, extIRU24G, tailU24, elseBC, cost, cost_parseIR, cost_wIR, List.length_nil, XB.mem6B, mpwX,
    XB.fuel6B] at *
  generalize blkSteps 0 = z at e
  (clear * - a b b' e; omega)

theorem sizeIR_dec24_le : sizeIR dec24 ≤ 330000 := by
  have hF := sizeIR_front24
  have hO := sizeIR_out24
  have h1 : sizeIR fillIR24 ≤ 2944 := by
    have hs := sizeIR_cpsIR fillTab24
    rw [fill24_ok.2.2.2.2.2.2] at hs
    exact hs
  have h2 := XB.sizeIR_descX6D
  rw [dec24, sizeIR_seq, sizeIR_seq, descentIR24, sizeIR_seq]
  omega

/-- The program-size cap over abstract decoders (PR #78's `sizeU3C_gen` pattern): the kernel never evaluates a
concrete program's size. -/
theorem sizeT24_gen {D B : XIR} (h : sizeIR D + sizeIR B ≤ 2 ^ 20 - 512) :
    (toProg XB.mem6B mpwX (extIRU24G pz24 D (.blk []) B)).body.size ≤ progCap := by
  rw [body_size_toProg]
  have e : sizeIR (extIRU24G pz24 D (.blk []) B) = 3 * sizeIR (parseIR 0) + sizeIR D + sizeIR (.blk [] : XIR) +
      sizeIR B + sizeIR (.blk [] : XIR) + sizeIR wIR + 7 := by
    simp only [extIRU24G, tailU24, elseBC, sizeIR_seq, sizeIR, sizeIR_parseIR pzG, sizeIR_parseIR pz24,
      sizeIR_parseIR pzBC]
    omega
  have hw : sizeIR wIR + sizeIR (parseIR 0) + 3 + sizeIR (.blk [] : XIR) = 53 := by
    have := sizeIR_extIRWith 0 (.blk [])
    simp only [extIRWith, sizeIR_seq, sizeIR] at this ⊢
    omega
  have hp : sizeIR (parseIR 0) ≤ 53 := by omega
  rw [e]
  simp only [progCap]
  omega

/-- **The program-size cap at T24**: `dec24` (≤ 330000) plus R11F's shape-B decoder (≤ 565000) fit `progCap`. -/
theorem sizeT24 : extXT24.body.size ≤ progCap := by
  show (toProg XB.mem6B mpwX (extIRU24G pz24 dec24 (.blk []) decB24)).body.size ≤ progCap
  refine sizeT24_gen ?_
  have h1 := sizeIR_dec24_le
  have h2 : sizeIR decB24 ≤ 565000 := sizeIR_decB24
  generalize sizeIR dec24 = a at h1 ⊢
  generalize sizeIR decB24 = b at h2 ⊢
  omega

theorem blk_o (I : Array Word) (s : St) : (semXIR I (.blk []) s).o = s.o := by
  simp only [semXIR, runPrims_nil]

/-- Off `pzBC` the union program's output is Codex's child-only program's. -/
theorem o_extIRT24 (I : Array Word) (s : St) (hM : Inv s.M)
    (h : I.getD 5 0 &&& 0xFF = kindS → I.getD 4 0 ≠ BitVec.ofNat 64 pzBC) :
    (semXIR I extIRT24 s).o = (semXIR I extIR24 s).o := by
  have hk5 := Lvm6.W.parse_isK pz24 I s hM
  have h1 : Inv (semXIR I (parseIR pz24) s).M := inv_sem I (wf_parseIR _) hM
  rw [extIRT24, extIRU24G, extIR24, extIRWith, semXIR_seq, semXIR_seq]
  generalize semXIR I (parseIR pz24) s = s1 at hk5 h1
  simp only [semXIR_ite]
  by_cases hk : rd s1.M rIsK = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk]
    by_cases hz : rd s1.M rIsSz = 0
    · rw [if_pos hz, if_pos hz, tailU24, semXIR_seq, semXIR_ite, blk_o]
      have hK : I.getD 5 0 &&& 0xFF = kindS := by
        by_contra hn; rw [if_neg hn] at hk5; exact hk hk5
      have h2 : Inv (semXIR I (parseIR pzG) s1).M := inv_sem I (wf_parseIR _) h1
      have ho2 : (semXIR I (parseIR pzG) s1).o = s1.o := XB.T24H.o_parse pzG I s1
      generalize semXIR I (parseIR pzG) s1 = s2 at h2 ho2
      by_cases hz2 : rd s2.M rIsSz = 0
      · rw [if_pos hz2, o_elseBC decB24 I s2 h2 (h hK), ho2]
      · rw [if_neg hz2, blk_o, ho2]
    · rw [if_neg hz, if_neg hz]

theorem wBranchT24 (A : Digest → Digest → Signed → Bool) (c : Digest) (π : Proof) (L : Log)
    (hW : isS π = false) : EXT24 A c π L = decode π := by
  rw [EXT24, if_neg (by simp [hW])]

theorem edenT24_W (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden XB.mem6B mpwX extIRT24 c π L = decode π := by
  rw [← eden24_W XB.mem6B (by decide) c π L hπ hW, Eden, Eden, den, den]
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have hInv := inv_initSt (Nat.le_trans hreg (Nat.le_add_right XB.mem6B (mpwX * (extractorInput c π L).length)))
  have hnotS : ∀ pz : Nat, 0 < pz → pz < 2 ^ 64 →
      (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS →
      (extractorInput c π L).toArray.getD 4 0 ≠ BitVec.ofNat 64 pz := fun pz hpz hpz64 hK he => by
    rw [getD_toArray, tape_getD4] at he
    have hsz := toWord_inj_lt hπ hpz64 he
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      omega
    have h0 : π.data[0]? = some (π.data[0]) := Array.getElem?_eq_getElem hpos
    have h2 := congrArg BitVec.toNat hK
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h0] at h2
    have hb : π.data[0] = sByte := UInt8.toNat_inj.mp h2
    have hg : π.data.getD 0 0 = sByte := by rw [Array.getD_eq_getD_getElem?, h0]; exact hb
    simp [isS, hg] at hW
  rw [o_extIRT24 _ _ hInv (hnotS pzBC (by decide) (by decide))]

theorem haltsT24 (c : Digest) (π : Proof) (L : Log) (hπ : π.size ≤ 8 * outCap)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, extXT24.run (extractorInput c π L) (XB.fuel6B (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIRT24
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; norm_num
  have h0 : Inv (initSt (XB.mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hmem0 : XB.mem6B ≤ (initSt (XB.mem6B + mpwX * inp.length)).M.size := by
    rw [initSt_M, size_runPrims, Array.size_replicate]; omega
  generalize hs0 : initSt (XB.mem6B + mpwX * inp.length) = s0 at h0 hmem0
  generalize hI : inp.toArray = I at h4
  have hsz : ∀ (pz : Nat) (s : St), Inv s.M → pz < 2 ^ 64 → rd (semXIR I (parseIR pz) s).M rIsSz ≠ 0 →
      π.size = pz := by
    intro pz s hs hpz h
    rw [parse_regs pz I s hs, h4] at h
    by_contra hne
    refine h (if_neg fun he => hne (toWord_inj_lt (by (clear * - ha; omega)) hpz he))
  have h1 : Inv (semXIR I (parseIR pz24) s0).M := inv_sem I (wf_parseIR _) h0
  have hmem1 : XB.mem6B ≤ (semXIR I (parseIR pz24) s0).M.size := by rw [size_sem]; exact hmem0
  have hpo : (semXIR I (parseIR pz24) s0).o = #[] := by rw [parse_o, ← hs0, initSt_o]
  have hpi := hsz pz24 s0 h0 (by rw [pz24_value]; norm_num)
  generalize hs1 : semXIR I (parseIR pz24) s0 = s1 at h1 hmem1 hpi hpo
  have h2 : Inv (semXIR I (parseIR pzG) s1).M := inv_sem I (wf_parseIR _) h1
  have hmem2 : XB.mem6B ≤ (semXIR I (parseIR pzG) s1).M.size := by rw [size_sem]; exact hmem1
  have hpG := hsz pzG s1 h1 (by simp only [pzG]; norm_num)
  have hpo2 : (semXIR I (parseIR pzG) s1).o = #[] := by rw [parse_o, hpo]
  generalize hs2 : semXIR I (parseIR pzG) s1 = s2 at h2 hmem2 hpG hpo2
  have h3 : Inv (semXIR I (parseIR pzBC) s2).M := inv_sem I (wf_parseIR _) h2
  have hmem3 : XB.mem6B ≤ (semXIR I (parseIR pzBC) s2).M.size := by rw [size_sem]; exact hmem2
  have hpB := hsz pzBC s2 h2 (by simp only [pzBC, shortFrontBytes, payloadBytes]; norm_num)
  have hpo3 : (semXIR I (parseIR pzBC) s2).o = #[] := by rw [parse_o, hpo2]
  generalize hs3 : semXIR I (parseIR pzBC) s2 = s3 at h3 hmem3 hpB hpo3
  have hB' : BoundsOk I inp.length extIRT24 s0 := by
    rw [extIRT24, extIRU24G, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz24 _ _) (wf_parseIR _) _ h0, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [if_pos hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) wf_wIR _ h1
    · rw [if_neg hk, boundsOk_ite]
      by_cases hz : rd s1.M rIsSz = 0
      · rw [if_pos hz, tailU24, boundsOk_seq]
        refine ⟨boundsOk_of_safe (safe_parseIR pzG _ _) (wf_parseIR _) _ h1, ?_⟩
        rw [hs2, boundsOk_ite]
        by_cases hz2 : rd s2.M rIsSz = 0
        · rw [if_pos hz2, elseBC, boundsOk_seq]
          refine ⟨boundsOk_of_safe (safe_parseIR pzBC _ _) (wf_parseIR _) _ h2, ?_⟩
          rw [hs3, boundsOk_ite]
          by_cases hz3 : rd s3.M rIsSz = 0
          · rw [if_pos hz3]; trivial
          · rw [if_neg hz3, ← hI]
            exact decOkBC24.bounds c π L s3 (hpB hz3) hq ht h3 hmem3
        · rw [if_neg hz2, ← hI]
          exact boundsOk_of_safe (decOkG_nil.safe c π L (hpG hz2) hq ht) decOkG_nil.wf _ h2
      · rw [if_neg hz, ← hI]
        exact boundsOk_of_safe (safe_dec24 c π L (hpi hz) hq ht) wf_dec24 _ h1
  have hrun := run_toProg (P := extIRT24) (input := inp) (f := XB.fuel6B inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB') (fuel_coversT24 _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I extIRT24 s0 = semXIR I wIR s1 := by
      rw [extIRT24, extIRU24G, semXIR_seq, hs1, semXIR_ite, if_pos hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by (clear * - ha; omega))]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    (clear * - ha hw this; omega)
  · by_cases hz : rd s1.M rIsSz = 0
    · by_cases hz2 : rd s2.M rIsSz = 0
      · by_cases hz3 : rd s3.M rIsSz = 0
        · have e : semXIR I extIRT24 s0 = semXIR I (.blk []) s3 := by
            rw [extIRT24, extIRU24G, semXIR_seq, hs1, semXIR_ite, if_neg hk, semXIR_ite, if_pos hz, tailU24,
              semXIR_seq, hs2, semXIR_ite, if_pos hz2, elseBC, semXIR_seq, hs3, semXIR_ite, if_pos hz3]
          have hl : (semXIR I extIRT24 s0).o.toList.length = 0 := by
            rw [e]; simp [semXIR, hpo3]
          rw [hl]; exact Nat.zero_le _
        · have e : semXIR I extIRT24 s0 = semXIR I decB24 s3 := by
            rw [extIRT24, extIRU24G, semXIR_seq, hs1, semXIR_ite, if_neg hk, semXIR_ite, if_pos hz, tailU24,
              semXIR_seq, hs2, semXIR_ite, if_pos hz2, elseBC, semXIR_seq, hs3, semXIR_ite, if_neg hz3]
          have := outs_le (I := I) inp.length decB24 _ decOkBC24.wf h3
            (hI ▸ decOkBC24.bounds c π L s3 (hpB hz3) hq ht h3 hmem3)
          rw [hpo3, ← e] at this
          have h3' := decOkBC24.outs inp.length
          simp only [Array.size_empty, Nat.zero_add] at this
          rw [Array.length_toList]; exact this.trans h3'
      · have e : semXIR I extIRT24 s0 = semXIR I (.blk []) s2 := by
          rw [extIRT24, extIRU24G, semXIR_seq, hs1, semXIR_ite, if_neg hk, semXIR_ite, if_pos hz, tailU24,
            semXIR_seq, hs2, semXIR_ite, if_neg hz2]
        have hl : (semXIR I extIRT24 s0).o.toList.length = 0 := by
          rw [e]; simp [semXIR, hpo2]
        rw [hl]; exact Nat.zero_le _
    · have e : semXIR I extIRT24 s0 = semXIR I dec24 s1 := by
        rw [extIRT24, extIRU24G, semXIR_seq, hs1, semXIR_ite, if_neg hk, semXIR_ite, if_neg hz]
      have := outs_le (I := I) inp.length dec24 _ wf_dec24 h1
        (boundsOk_of_safe (hI ▸ safe_dec24 c π L (hpi hz) hq ht) wf_dec24 _ h1)
      rw [hpo, ← e] at this
      have h3' := outs_dec24 inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h3'

/-- **`Computes` for the T24 union extractor** at PR #78's declared fuel. -/
theorem computesT24 (A : Digest → Digest → Signed → Bool) : Computes extXT24 (EXT24 A) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsT24 c π L h1 h2 h3
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; norm_num) wf_extIRT24 ho
  by_cases hS : isS π = true
  · rw [EXT24, if_pos hS, if_pos ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXT24, if_neg hS, ← edenT24_W c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

/-- **The T24 child on the union program, on the domain.** -/
theorem extEqT24_child (A : Digest → Digest → Signed → Bool) {i : Hdr → Ty.TyInst6} {vk c : Digest} {π : Proof}
    {L : Log} {x : List UInt8} {h : List LeanVM.Protocol.Compile.Ev} (hS : isS π = true)
    (hp : (V.T24N.scheme24 (V.T24N.instOfTy24 i) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hG : V.T24N.ExtGood24 i V.T24N.iface24 V.T24N.openingGood24 x h) (hD : W.InDomW c π L)
    (hBad : ¬ Bad L) :
    EXT24 A c π L = some (V.T24N.extractMap24 (V.T24N.iface24 Lvm6.V.T24.P17T24) c x h) := by
  rw [EXT24, if_pos hS, if_pos hD, extIRT24_child]
  exact eden_child_of24 _ hS hp hG hD hBad

/-- **Shape B on the union program, on the domain** (R11F's `extEqBC_tape24` at `pz24`). -/
theorem extEqT24_B (A : Digest → Digest → Signed → Bool) (q : Stack) {c : Digest} {π : Proof} {L : Log} (x : Hdr)
    (hT : HdrTape (extractorInput c π L).toArray x) (hS : isS π = true) (hlen : π.size = pzBC)
    (hD : W.InDomW c π L)
    (hI : Inv (preOutBC frontIRBC descBcC (extractorInput c π L)).M)
    (hO : (preOutBC frontIRBC descBcC (extractorInput c π L)).o = #[])
    (hH : XB.HeapHoldsB (preOutBC frontIRBC descBcC (extractorInput c π L)).M q) :
    EXT24 A c π L = some (NodeB.T24H.witOfB24 x q) := by
  rw [EXT24, if_pos hS, if_pos hD, extIRT24, decB24,
    extEqBC_tape24 pz24 (by rw [pz24_value]; decide) dec24 (.blk []) q x hT hS hlen hI hO hH]
  simp only [NodeB.R11F.witOfB24, NodeB.R11F.childB24_15, NodeB.R11F.childB24_24, NodeB.T24H.witOfB24]

end Lvm6.CompactB.T24U
