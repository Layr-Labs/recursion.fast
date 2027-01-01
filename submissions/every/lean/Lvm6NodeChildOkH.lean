-- Wave 1A (RideH1 + FROB6 + P17 WHIR): child decision `dec_of_runsH` and `dec_of_splitH`.
import Lvm6NodeChildOk
import Lvm6NodeSplitH

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK Lvm6.QK.W Lvm.QSig Lvm.QLink
open Lvm6.RideH1 (RidePreOut ridePrefixH1 rideBodyH1 stackedClaimsH1 length_stackedClaimsH1)
open Lvm6.RideH1.Q (preFrobItems)
open Lvm6.QC.Frob6 (frobEnd6 batchOnly6)

/-! ## Wave 1A phases at `P17H` -/

theorem contRows6H_Bh : SP.contRows6H = rowsBK2 Bh 3471 3936 :=
  Lvm6.Q.contRows6H_derived

theorem batchOK_P17H : Lvm6.AsmFrob6.batchOK P17H := by decide

theorem treePhaseH1_P17H (inst : Hdr → Lvm6.Ty.TyInst6) (x : Hdr) :
    treePhaseH1 inst P17H x =
      rideBodyH1 (inst x).Ti (inst x).pw (inst x).acc SP.contRows6H x.h >>= fun out ↦
        pure ⟨⟨[], 0⟩, out.1 :: out.2⟩ := by
  unfold treePhaseH1
  exact ite_eq_left (by decide)

theorem phases6H_commit {inst : Hdr → Lvm6.Ty.TyInst6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} : (phases6H inst w).commit = commit6 := rfl

theorem phases6H_tree {inst : Hdr → Lvm6.Ty.TyInst6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} : (phases6H inst w).tree = treePhaseH1 inst := rfl

theorem phases6H_sponge {inst : Hdr → Lvm6.Ty.TyInst6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} :
    (phases6H inst w).sponge = fun _ _ ↦ pure ⟨⟨[], 0⟩, []⟩ := rfl

theorem phases6H_typed {inst : Hdr → Lvm6.Ty.TyInst6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} :
    (phases6H inst w).typed = fun _ _ ↦ pure [] := rfl

theorem phases6H_ring {inst : Hdr → Lvm6.Ty.TyInst6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} :
    (phases6H inst w).ring = batchOnly6L := rfl

/-- The header view `F6H` replays `prog6H` at. -/
def hdrOf6H (π : ByteArray) : Hdr := hdrView P17H ((Lvm.Replay.bl π).take (V.hdrLen (toVH P17H)))

/-- **Wave 1A `dec` from `ridePrefixH1` run + `frobEnd6` + `batchOnly6` + `whir`**. -/
theorem dec_of_runsH {M : Mem} {inst : Hdr → Lvm6.Ty.TyInst6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {vk : Digest} {π : ByteArray} {acc : List V.NV}
    {P : RidePreOut → Prop}
    (hPre : Runs M (layItems preFrobItems aTreeH)
      (ridePrefixH1 (inst (hdrOf6H π)).Ti (inst (hdrOf6H π)).pw (inst (hdrOf6H π)).acc (rowsBK2 Bh 3471 3936)) P)
    {vc vp vf vb vo : List V.Val}
    (hsplit : (acc.map (V.NV.val π)).reverse = vc ++ (vp ++ (vf ++ (vb ++ vo))))
    (hpP : PowLay M (layItems preFrobItems aTreeH)) (hnP : NoRows vp)
    (heP : EvMatch M (layItems preFrobItems aTreeH) (vp.map toEv))
    {c0 : StackClaim6} (hc : afterV (commit6 P17H) vc = some (.ret c0))
    (htail : ∀ p, P p →
      ∃ μ rls fcl lam cl,
        afterV (frobEnd6 p.trBc.pt p.trBc.om p.trBc.v p.spBc.pt p.spBc.om p.spBc.v) vf =
          some (.ret (μ, rls, fcl)) ∧
        afterV (batchOnly6 P17.gRing fcl
            (c0 :: stackedClaimsH1 (hdrOf6H π).h (inst (hdrOf6H π)).Ti p.δ p.ρ p.dd p.u p.o p.st)) vb =
          some (.ret (lam, cl)) ∧
        afterV (whir P17H cl) vo = some (.ret true)) :
    F6H inst whir P17H vk π acc = true := by
  unfold F6H prog6H
  rw [hsplit]
  have ex : hdrOf6H π = hdrView P17H ((Lvm.Replay.bl π).take (V.hdrLen (toVH P17H))) := rfl
  rw [ex] at hPre htail
  generalize (Lvm.Replay.bl π).take (V.hdrLen (toVH P17H)) = xb at hPre htail ⊢
  obtain ⟨p, hpRun, hpP'⟩ := afterV_of_runs hPre hpP hnP heP
  obtain ⟨μ, rls, fcl, lam, cl, hfEnd, hBat, hWhir⟩ := htail p hpP'
  set st := stackedClaimsH1 (hdrView P17H xb).h (inst (hdrView P17H xb)).Ti p.δ p.ρ p.dd p.u p.o p.st
  have ht : afterV (treePhaseH1 inst P17H (hdrView P17H xb)) (vp ++ vf) =
      some (.ret ⟨⟨[], 0⟩, fcl :: st⟩) := by
    rw [treePhaseH1_P17H, rideBodyH1, contRows6H_Bh, bind_assoc, afterV_bind_append _ hpRun,
      bind_assoc, ← List.append_nil vf, afterV_bind_append _ hfEnd]
    rfl
  have hs : afterV ((phases6H inst whir).sponge P17H (hdrView P17H xb)) [] = some (.ret ⟨⟨[], 0⟩, []⟩) := rfl
  have hy : afterV ((phases6H inst whir).typed P17H (hdrView P17H xb)) [] = some (.ret []) := rfl
  have hst_eq : stackedOf c0 ⟨⟨[], 0⟩, fcl :: st⟩ ⟨⟨[], 0⟩, []⟩ [] = c0 :: fcl :: st := by
    simp [stackedOf]
  have hJ : [((⟨⟨[], 0⟩, fcl :: st⟩ : TreeOut).slices), ((⟨⟨[], 0⟩, []⟩ : TreeOut).slices)].length +
      (stackedOf c0 ⟨⟨[], 0⟩, fcl :: st⟩ ⟨⟨[], 0⟩, []⟩ []).length ≤ P17H.J₀ := by
    rw [hst_eq]
    have hlen : st.length = 46 := length_stackedClaimsH1 _ _ _ _ _ _ _ _
    show 2 + (1 + (1 + st.length)) ≤ 64
    omega
  have hr : afterV ((phases6H inst whir).ring P17H [⟨[], 0⟩, ⟨[], 0⟩]
      (stackedOf c0 ⟨⟨[], 0⟩, fcl :: st⟩ ⟨⟨[], 0⟩, []⟩ [])) vb = some (.ret cl) := by
    have hBat' : afterV (batchOnly6 P17H.gRing fcl (c0 :: st)) vb = some (.ret (lam, cl)) := hBat
    rw [phases6H_ring, hst_eq, batchOnly6L_eq_S, Lvm6.AsmFrob6.batchOnly6S,
      ← List.nil_append vb, afterV_bind_append _ (afterV_require batchOK_P17H),
      ← List.append_nil vb, afterV_bind_append _ hBat']
    rfl
  have hcat : vc ++ (vp ++ (vf ++ (vb ++ vo))) = vc ++ ((vp ++ vf) ++ ([] ++ ([] ++ (vb ++ vo)))) := by
    simp only [List.append_assoc, List.nil_append]
  rw [hcat]
  exact replay_prog6 (phases6H inst whir) P17H vk xb hc ht hs hy hJ hr hWhir

end Lvm6.Node

namespace Lvm6.Node.Split

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK.W Lvm.QSig LeanVM.Parameters
open Lvm6.RideH1 (RidePreOut ridePrefixH1 stackedClaimsH1)
open Lvm6.RideH1.Q (preFrobItems)
open Lvm6.QC.Frob6 (frobEnd6 batchOnly6)

section H

variable {ws : List Word} (hw : hashedLen6 (planOfH P17H) ≤ 8 * ws.length) {M : Lvm.Loop.Mem}
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 (planOfH P17H) ws)

local notation "τWH" => decode6 (planOfH P17H) ws
local notation "πWH" => reassemble6 (planOfH P17H) (decode6 (planOfH P17H) ws)

include hw hM hpow in
theorem dec_of_splitH {inst : Hdr → Lvm6.Ty.TyInst6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {vk : Digest}
    {P : RidePreOut → Prop}
    (hPre : Runs M (layItems preFrobItems aTreeH)
      (ridePrefixH1 (inst (hdrOf6H πWH)).Ti (inst (hdrOf6H πWH)).pw (inst (hdrOf6H πWH)).acc (rowsBK2 Bh 3471 3936)) P)
    (htail : ∀ c0, afterV (commit6 P17H) (segCH ws) = some (.ret c0) →
      ∀ p, P p →
        ∃ μ rls fcl lam cl,
          afterV (frobEnd6 p.trBc.pt p.trBc.om p.trBc.v p.spBc.pt p.spBc.om p.spBc.v) (segFrobEndH ws) =
            some (.ret (μ, rls, fcl)) ∧
          afterV (batchOnly6 P17.gRing fcl
              (c0 :: stackedClaimsH1 (hdrOf6H πWH).h (inst (hdrOf6H πWH)).Ti p.δ p.ρ p.dd p.u p.o p.st))
              (segBatchH ws) = some (.ret (lam, cl)) ∧
          afterV (whir P17H cl) (segOH ws) = some (.ret true)) :
    F6H inst whir P17H vk πWH (accOfH P17H πWH τWH) = true := by
  obtain ⟨⟨pP, nP, eP⟩, -⟩ := split6H hw hM hpow
  obtain ⟨c0, hc⟩ := hc6H hw hM hpow
  exact dec_of_runsH hPre (split_accH ws) pP nP eP hc (htail c0 hc)

end H

end Lvm6.Node.Split
