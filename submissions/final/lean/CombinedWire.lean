-- Deployed compact Shape-B verifier `VSBcompact` (`M = 22`, `25x24x24-TIGHT-b224`, bipartite 224-bit `VBip`):
-- guard-off rejection (`VSBcompact_off`), query cap (`queries_VSBcompact`), scheme congruence
-- (`combined_schemeBU_eq`), and replay refinement (`VSBcompact_replays`).
import CombinedEnd
import Subfield32TwinVTwBFast
import CompactBCert

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000

namespace Lvm6.CombinedWire

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V

def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if V.flagB = true then
    if isSizeBC π.size = true then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B)
          (Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFast6G pwSdep) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

/-- **The deployed compact Shape-B verifier** (`expandFront` fixes header word `b = 1` unconditionally). -/
def VSBcompact : Lvm.T.SProg := Lvm6.CombinedWire.VSBcompactRaw

/-! ## 1. Guard-off rejection & query cap -/

theorem VSBcompact_off (h : ¬ V.guard6 = true) : Lvm6.CombinedWire.VSBcompact = W.VSoff := by
  funext vk c π
  have hfl : V.flagB = false := by
    unfold V.flagB
    cases hg : V.guard6
    · rfl
    · exact (h hg).elim
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw W.VSoff
  simp [hfl]

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw
  generalize (Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFast6G pwSdep) = F
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_le H front (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17B))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes π.size, 0⟩, #[]⟩
              (finishC front F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2 := qSchedC_P17B
            change ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedC (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]

/-! ## 2. Direct `Lvm.Bip.VBip` congruence & replay theorem -/

open LeanVM.Parameters Lvm.FS Lvm.Replay Lvm6.Cert in
theorem combined_schemeBU_eq (Φ : Phases) (vk : Digest) (c : Digest) (π : Proof)
    (hb : (Lvm.u64At π 8 == 1) = true) :
    Lvm.Bip.VBip (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)) (fun _ => .mchg) c π =
      Lvm.Bip.VBip (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂) (fun _ => .mchg) c π := by
  unfold Lvm.Bip.VBip
  have hhdr : (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).hdr π =
      (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).hdr π := rfl
  rw [hhdr]
  rcases e : (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).hdr π with _ | ⟨x, body⟩
  · rfl
  · dsimp only
    have hx : x = π.data.toList.take 824 := Lvm6.Cert.hdr6_some e
    have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [hx, Lvm6.Subfield32.Snd.u64At_take]
    have hok : Lvm6.Subfield32.Snd.ok₂ vk c x =
        hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ := by
      unfold Lvm6.Subfield32.Snd.ok₂
      rw [hb', hb, Bool.true_and]
    have hpre : (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).preOk c x =
        (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).preOk c x := by
      show (Lvm6.Subfield32.Snd.ok₂ vk c x && decide (32 + (enc6 x).length ≤ queryCap)) =
        (hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ &&
          decide (32 + (enc6 x).length ≤ queryCap))
      rw [hok]
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      refine Lvm.Bip.runWBip_congr (S := (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).atS x)
        (T := (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).atS x)
        (funext fun n => Nat.max_eq_right (V.rwOf_pos (sched6B P17B) n)) rfl rfl rfl rfl rfl .mchg _ _ _ _ _ _
    · rfl

/-- **Main replay theorem for `Lvm6.CombinedWire.VSBcompact`**: every proof accepted by `VSBcompact` on log `L`
has an admissible compact size `SizeBC π.size` and yields a canonical expanded `front` and unpacked `raw` proof of size
`pzB` sharing the exact same 4 front segments and accepted by `Lvm.Bip.VBip (schemeBU ...) (fun _ => .mchg)` on `L`. -/
theorem VSBcompact_replays (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true) :
    SizeBC π.size ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.Bip.VBip (Cert.schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk))
          (fun _ => .mchg) c raw).runLog L = some true := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw at hacc
  split at hacc
  · rename_i hfl
    split at hacc
    · rename_i hszπ
      cases hexp : expandFront π with
      | none => rw [hexp] at hacc; simp [OProg.runLog] at hacc
      | some front =>
        rw [hexp] at hacc
        dsimp only at hacc
        rw [OProg.runLog_bind] at hacc
        obtain ⟨res, hver, hret⟩ := Option.bind_eq_some_iff.mp hacc
        simp only [OProg.runLog, Option.some.injEq] at hret
        cases res with
        | none => cases hret
        | some dec =>
          have h := verifyCompactWith_replays L
            (Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFast6G pwSdep) vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨(isSizeBC_iff _).mp hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hf' : (guard6 && regChkB base6.Ti) = true := hfl
          simp only [Bool.and_eq_true] at hf'
          have hFBeq : Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFast6G pwSdep =
              Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep := by
            have e1 : Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFast6G pwSdep =
                Lvm6.Subfield32.Fast.FBc iBdep phiFast6 tyFfast := by
              rw [Lvm6.Subfield32.Fast.FBcBD_eq iBfast phiFast6 phiFast6G phiFast6G_eq pwSdep
                    (by rw [iBfast_eq]; exact pwSdep_f),
                  iBfast_eq, tyFfastB_eq]
            rw [e1]
            funext π' acc
            exact Lvm6.Subfield32.Fast.FBc_eq iBdep tyCdep (maokB iBdep) phiFast6 (instOkB_dep_fast hf'.1) tyFfast
              (fun x o => by rw [tyFfast, claimsBFF_eq base6.Ti (instOkB_dep_fast hf'.1 x).str hf'.2]; exact tyFdep_dec x o)
              π' acc
          have hspec : (Lvm.Bip.VS6MBip Cert.magicB (toVB P17B)
              (Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep) vk c dec.1).runLog L = some true := by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [Lvm.Bip.VS6MBip_eq Cert.magicB (toVB P17B) vk
            (fun x acc => V.replay (Lvm6.Subfield32.Snd.P₂ x) acc.reverse)
            (Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep) (fun _ _ => rfl)] at hspec
          rw [combined_schemeBU_eq Φ vk c dec.1 h.2.2.2.2.1]
          exact Lvm.Bip.replay_refinesMBip Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂ L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

end Lvm6.CombinedWire
