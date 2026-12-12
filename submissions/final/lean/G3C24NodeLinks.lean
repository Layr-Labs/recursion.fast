import G3C24Pub

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 300000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm.T Lvm.Typed Lvm.QSig Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har
open LeanVM.Parameters
open Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.Split24 Lvm6.Ty
open Lvm6.V.T24 (shV24)
open Lvm6.V.T24N

attribute [local irreducible] P6T24 progMbT24 Cert.trace24

section Deployed

variable (lay : Lay) (P : V.PT) (hg : StaticFacts24 (tiOfLM24 lay (progMbT24 lay)) P)
local notation "Ti" => (tiOfLM24 lay (progMbT24 lay))
local notation "hb24" => (typedBusFacts_progMbT24 lay)

include hg in
/-- The actual node proof gives the linked child, the two stored signatures and the checked PoW lanes. -/
theorem nodeLinked24 (x : Hdr) (q : Stack) (hb : x.b = 1) (hs : SP.SGood24 q)
    (ht : TGoodE Ti L6 (hb24).depth (pwOf Ti (Lvm6.hdrBytes x)) (toPair24 q)) :
    LinkOk6 P6T24 x.c' (Cert.trace24 q) ∧ ChildHdr6 x.vk x.c' (Cert.trace24 q) ∧
      SigOk x.vk (traceDigest (Cert.trace24 q)) (Cert.childSig24 q) = true ∧
      SigOk x.vk (traceDigest []) (Cert.leafSig24 q) = true ∧
      PowOK6 P6T24 (Cert.trace24 q) := by
  set pw := pwOf Ti (Lvm6.hdrBytes x)
  set M := memTi Ti L6 pw (toPair24 q)
  have hOk := nodeRows24 lay P hg pw q ht
  have hp := nodePub24 hg
  have hfl : M.k (pbC + 1) = 1 := flag_cell hp L6 x (toPair24 q) hb
  obtain ⟨hin, hbits, hbitsL, hpow⟩ := nodeInputs24 lay P pw q hg ht hfl
  have hptr : soOf24 lay = (qsig6 sigI sigIl sbC (pS24 lay ⟨nK, 0⟩)).1 := by
    rw [soOf24, pSF24_parts]
  rw [hptr] at hbits hbitsL
  have hA := ksAlias_of_static24 hg pw q
  have hks := sigKS_of_alias24 hs.2.1 (spongeLink24 hs) hA
  have hInj : GInj (max ((ctxOf (Ti).Q).cells .K) (sbC + 2 ^ 18)) := ginj6 hg.asm
  have hLink := famQ24_link (c := ctxOf (Ti).Q) (M := M) (lay := lay) (T := (Ti).mbT)
    (p := ⟨nK, 0⟩) (ws := wsOf M) hOk hin (wsOf_length M).ge hInj
    (le_max_left _ _) (le_max_right _ _) pow_inj1024 hfl hks.1 hbits hfl hks.2 hbitsL
  have hS := linkHdrSig24 (M := M) (I := sigI) ⟨hLink.1, hLink.2.1, hLink.2.2.1, hLink.2.2.2.1⟩
    hs.2.1 (spongeLink24 hs) (msgLanes24 lay P hg pw q) hA.md
  have hpow' := powOK6_of_lanes streamOk24 hLink.2.1.size hpow
  have hw : decode6 P6T24 (wsOf M) = Cert.trace24 q := by
    rw [wsOf_eq24 lay P hg pw q, Cert.trace24]
  have hkey : digAt M.k sigI.vk = x.vk := key_cells hp L6 x (toPair24 q)
  have hcp : digAt M.k sigI.cL = x.c' := cp_cells hp L6 x (toPair24 q)
  obtain ⟨hsg, hsl⟩ := stored_signatures24 lay P hg pw q
  have hSL : sigAtP M.k sigIl.sg = Cert.leafSig24 q := (copied_leaf_sig24 hOk hfl).trans hsl
  have hright := hLink.2.2.2.2
  change SigOk (digAt M.k sigI.vk) (traceDigest []) (sigAtP M.k sigIl.sg) = true at hright
  rw [hkey, hSL] at hright
  rw [hkey, hcp, hw, show sigI.sg = sgC from rfl, hsg] at hS
  exact ⟨hS.1, hS.2.1, hS.2.2, hright, hw ▸ hpow'⟩


end Deployed

#print axioms nodeLinked24

end Lvm6.Node.T24
