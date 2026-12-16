import FocusCompleteKS
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.FS.Scheme Lvm6.V
open scoped NNReal
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def keyOf (π : Proof) : Digest :=
  match expandFront π with
  | some front => Lvm.digestAt (front.extract 0 (V.hdrLen (toVB focusShape))) 88
  | none => default

theorem keyOf_eq {vk c : Digest} {π : Proof} {L : Log}
    (acc : (verify vk c π).runLog L = some true) : keyOf π = vk := by
  unfold verify at acc
  split at acc
  · split at acc
    · cases h : expandFront π with
      | none => simp [h,OProg.runLog] at acc
      | some front =>
        rw [h] at acc
        dsimp only at acc
        rw [Lvm6.CompactB.OProg.runLog_bind] at acc
        obtain ⟨res,hv,hr⟩ := Option.bind_eq_some_iff.mp acc
        cases res with
        | none => cases hr
        | some dec =>
          unfold verifyCompactWith at hv
          split at hv
          · dsimp only at hv
            split at hv
            · rename_i ok
              simp only [hdrOkWithM,Bool.and_eq_true,decide_eq_true_eq] at ok
              rw [keyOf,h]
              exact ok.1.1.1.1.1.2
            · cases hv
          · cases hv
    · cases acc
  · cases acc

noncomputable def extractFocus (c : Digest) (π : Proof) (L : Log) :=
  extract (keyOf π) c π L

theorem secure_focus (vk : Digest) :
    KS (Rel (accV (Cert.VScU4 verify) vk)) (verify vk) extractFocus
      ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  obtain ⟨queries,sound⟩ := knowledge_sound vk
  refine ⟨queries,fun A Q hA hQ => ?_⟩
  refine le_trans (prob_mono (fun x L win => ?_) _ _) (sound A Q hA hQ)
  refine ⟨win.1,?_⟩
  intro ew
  exact win.2 (by unfold extractFocus; rw [keyOf_eq win.1]; exact ew)
#print axioms secure_focus
end Lvm6.FocusWire
