-- H19 specialization of Mickey Johnnysson / CryptoOps #140. Original upstream credits in the package.
import R16Driver
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
namespace Lvm6.Node.R14

open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.QSig Lvm.QLink Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QD Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.Mb Lvm6.Ty
attribute [local irreducible] P6T24 progMbT24 opens24
variable (lay : Lay) (P : V.PT)
local notation "Circuit" => (tiOfLM24 lay (progMbT24 lay))
/-- The external lanes of G3R24NodeInputs depend only on wiring and the node flag. -/
theorem copyInputs24 (pw : ℕ → FK) (q : Stack)
    (h : StaticFacts24 Circuit P)
    (hW : WiringRelE (Circuit).Q lay ((Circuit).zOf L6 pw (toPair24 q).1 (toPair24 q).2))
    (hflag : (memTi Circuit L6 pw (toPair24 q)).k lay6.fg = 1) :
    let Ti := Circuit
    let M := memTi Ti L6 pw (toPair24 q)
    let so := soOf24 lay
    QIn6 P6T24 opens24 lay6 (wsOf M) M ∧
      SigBits sigI so.1 M.k ∧ SigBitsC sigIl so.2.pa M.k ∧
      PowLanes6 P6T24 (wsOf M) := by
  let Ti := Circuit
  let M := memTi Ti L6 pw (toPair24 q)
  let z := Ti.zOf L6 pw (toPair24 q).1 (toPair24 q).2
  have hGrd := grdB_sound h.layout h.grounded
  have hok : Ti.Ok := ⟨h.layout, h.one⟩
  have hrows : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r :=
    fun _ hblk ↦ blkRows_of_tgoodE (noMb Ti) L6 (noMb_τ _ _) pw (toPair24 q) hok hGrd.noE3
      (tgoodE_noMb Ti pw (toPair24 q) hW) hblk
  have hl := h.nodeLayout
  simp only [nodeLayB3T24, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨hp, hq⟩, -⟩, -⟩, hb⟩, -⟩ := hl
  have hb' := bitsAux24_sound hb
  have hc : lay.cst = [(zC, [0]), (qtC, qltData6 P6T24 lay6)] := by
    have ht := of_decide_eq_true hq
    simpa only [tiOfLM24, cstOf6T24, qltData6F_eq] using ht
  have hs : ∀ j < 2 ^ 18, M.k (sbC + j) = laneK (wsOf M) j :=
    fun j hj ↦ (laneK_wsOf M hj).symm
  have hp' : PowRowsHold24 lay z := by
    intro a ha
    obtain ⟨bw, hmem⟩ := powAuxInB24_sound hp a ha
    exact ⟨bw, hrows _ hmem⟩
  have hw : hashedLen6 P6T24 ≤ 8 * (wsOf M).length := by
    rw [plan24_eq, R15.Schedule.blocks_P17T24.1, wsOf_length]
    decide
  exact ⟨⟨hflag, hs, fun _ hx ↦ qlt_of_cst_aux hc z hx, posBits24_of hb' hrows⟩,
    sigBits24P hb' hrows, sigBitsC24P hb' hrows,
    powLanes24_of_rows hp' hs hw (wsOf_length M).le⟩

end Lvm6.Node.R14
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

namespace Lvm6.Node.R14

open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm.T Lvm.Typed Lvm.QSig Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open LeanVM.Parameters

open Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Ty
attribute [local irreducible] P6T24 progMbT24 opens24

variable (lay : Lay) (P : V.PT)
local notation "Circuit" => (tiOfLM24 lay (progMbT24 lay))
local notation "viewMem" x:max q:max =>
  (memTi Circuit L6 (pwOf Circuit (Lvm6.hdrBytes x)) (toPair24 q))

/-- The sponge and both signature gadgets run on this view. Keep the signed
child facts together with the lane facts needed for the arithmetic replay. -/
theorem copyLinked24 (hg : StaticFacts24 Circuit P) (x : Hdr) (q : Stack)
    (hb : x.b = 1) (hs : SP.SGood24 q)
    (hW : WiringRelE (Circuit).Q lay ((Circuit).zOf L6 (pwOf Circuit (Lvm6.hdrBytes x))
      (toPair24 q).1 (toPair24 q).2))
    (hOk : OkAt (ctxOf (Circuit).Q) (viewMem x q) (famQ24 lay (Circuit).mbT) ⟨nK, 0⟩) :
    QIn6 P6T24 opens24 lay6 (wsOf (viewMem x q)) (viewMem x q) ∧
      PowLanes6 P6T24 (wsOf (viewMem x q)) ∧
      LinkOk6 P6T24 x.c' (Cert.trace24 q) ∧ ChildHdr6 x.vk x.c' (Cert.trace24 q) ∧
      SigOk x.vk (traceDigest (Cert.trace24 q)) (Cert.childSig24 q) = true ∧
      PowOK6 P6T24 (Cert.trace24 q) := by
  set pw := pwOf Circuit (Lvm6.hdrBytes x)
  set M := memTi Circuit L6 pw (toPair24 q)
  have hp := nodePub24 hg
  have hfl : M.k (pbC + 1) = 1 := flag_cell hp L6 x (toPair24 q) hb
  obtain ⟨hin, hbits, hbitsL, hpow⟩ := copyInputs24 lay P pw q hg hW hfl
  have hptr : soOf24 lay = (qsig6 sigI sigIl sbC (pS24 lay ⟨nK, 0⟩)).1 := by
    rw [soOf24, pSF24_parts]
  rw [hptr] at hbits hbitsL
  have hA := ksAlias_of_static24 hg pw q
  have hks := sigKS_of_alias24 hs.2.1 (spongeLink24 hs) hA
  have hInj : GInj (max ((ctxOf (Circuit).Q).cells .K) (sbC + 2 ^ 18)) := ginj14 hg.asm
  have hLink := famQ24_link (c := ctxOf (Circuit).Q) (M := M) (lay := lay) (T := (Circuit).mbT)
    (p := ⟨nK, 0⟩) (ws := wsOf M) hOk hin (wsOf_length M).ge hInj
    (le_max_left _ _) (le_max_right _ _) pow_inj1024 hfl hks.1 hbits hfl hks.2 hbitsL
  have hS := linkHdrSig24 (M := M) (I := sigI) ⟨hLink.1, hLink.2.1, hLink.2.2.1, hLink.2.2.2.1⟩
    hs.2.1 (spongeLink24 hs) (msgLanes24 lay P hg pw q) hA.md
  have hpw := powOK6_of_lanes streamOk24 hLink.2.1.size hpow
  have hw : decode6 P6T24 (wsOf M) = Cert.trace24 q := by
    rw [wsOf_eq24 lay P hg pw q, Cert.trace24]
  have hkey : digAt M.k sigI.vk = x.vk := key_cells hp L6 x (toPair24 q)
  have hcp : digAt M.k sigI.cL = x.c' := cp_cells hp L6 x (toPair24 q)
  have hsg := (stored_signatures24 lay P hg pw q).1
  rw [hkey, hcp, hw, show sigI.sg = sgC from rfl, hsg] at hS
  exact ⟨hin, hpow, hS.1, hS.2.1, hS.2.2, hw ▸ hpw⟩

#print axioms copyLinked24
end Lvm6.Node.R14
