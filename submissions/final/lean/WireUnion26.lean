import UnionReplay26
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
namespace Lvm6.CompactB.B26
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Wide LeanVM.Parameters Lvm.FS Lvm.FST Lvm.Replay
theorem VSBcompact_union (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (VSBcompactRawwide vk c π).runLog L = some true) :
    π.size ∈ sizesBCwide ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = wideRawBytes ∧
        FrontMatches front raw ∧
        (Lvm.FST.VT (Cert.B26.schemeBU Φ vk Lvm6.Subfield32.Snd.B26.P₂ (Lvm6.VB.ok₂ vk)) (fun _ => true) c raw).runLog L = some true := by
  unfold VSBcompactRawwide at hacc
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
          have h := verifyCompactWith_replays L (FBcBwide iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hf' : (guard6 && PhBTab.capInB && regChkB base6.Ti) = true := hfl
          simp only [Bool.and_eq_true] at hf'
          have hFBeq : FBcBwide iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep = Lvm6.Subfield32.SpecB.B26.FBspec iBdep tyCdep := by
            rw [eval11_plans]
            have e1 : FBcBwide iBfast base6.P.eval8 tyFfastB pwSdep = Lvm6.Subfield32.Fast.B26.FBc iBdep base6.P.eval8 tyFfast := by
              rw [Lvm6.Subfield32.Fast.B26.FBcB_eq iBfast base6.P.eval8 tyFfastB pwSdep (by rw [iBfast_eq]; exact pwSdep_f),
                  iBfast_eq, tyFfastB_eq]
            rw [e1]
            funext π' acc
            exact Lvm6.Subfield32.Fast.B26.FBc_eq iBdep tyCdep (maokB iBdep) base6.P.eval8 (instOkB_dep hf'.1.1) tyFfast
              (fun x o => by rw [tyFfast, claimsBFF6_eq hf'.2, claimsBFF_eq base6.Ti (instOkB_dep hf'.1.1 x).str hf'.2]; exact tyFdep_dec x o) π' acc
          have hspec : (VS6MT Cert.magicB (toVB P17Bwide) (Lvm6.Subfield32.SpecB.B26.FBspec iBdep tyCdep) vk c dec.1).runLog L = some true := by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [VS6MT_eq Cert.magicB (toVB P17Bwide) vk (fun x acc => V.replay (Lvm6.Subfield32.Snd.B26.P₂ x) acc.reverse)
            (Lvm6.Subfield32.SpecB.B26.FBspec iBdep tyCdep) (fun _ _ => rfl)] at hspec
          rw [Cert.B26.V_schemeBU_T_eq Φ vk hf'.1.2 c dec.1 h.2.2.2.2.1]
          exact replay_refinesMT Cert.magicB (toVB P17Bwide) vk Lvm6.Subfield32.Snd.B26.P₂ L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

end Lvm6.CompactB.B26
