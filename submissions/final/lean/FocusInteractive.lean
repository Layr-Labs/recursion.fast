import FocusState
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
namespace Lvm.Bip
open RecursionFast Lvm.FS Lvm6.FocusWire Lvm6.FocusWire.Frozen
open scoped NNReal
variable {S : Scheme} {R : Digest → Wit → Prop} (modeX : S.Stmt → BipMode)

noncomputable def forestState (K : KCertMchg S modeX R) (hNoFS : NoMerkleFS S modeX)
    (hProg : MchgProgOK S modeX)
    (budget : max (K.K0.ε + K.K0.εB) K.εM ≤ 2046 / 2^139)
    (lab : Label) (pin : Pins) : FocusTail.Interactive lab pin where
  W := forestW modeX K
  init := by simp [forestW,not_fullBad_nil,not_badP17_nil,sumTP17,sumTMchg]
  step := by
    intro L q hl _ small fresh
    obtain ⟨fb,_,_,lt⟩ := FocusTail.safe (lab:=lab) (pin:=pin) hl.le
      (lt_of_le_of_lt le_self_add small)
    apply forest_step modeX K hNoFS hProg budget L q hl fb _ (lt_of_le_of_lt le_add_self small) fresh
    intro P D e
    subst L
    exact snapshot_prefix hl.le lt

theorem forest_small (K : KCertMchg S modeX R) {L : Log}
    (fb : ¬FullBad L) (small : forestW modeX K L < 1) :
    ¬ BadP17 L ∧ sumTP17 modeX K.K0 L < 1 ∧ sumTMchg modeX K L < 1 := by
  rw [forestW,ite_eq_right fb] at small
  split at small
  · exact False.elim ((lt_irrefl _) small)
  · exact ⟨by assumption,lt_of_le_of_lt le_self_add small,lt_of_le_of_lt le_add_self small⟩
#print axioms forestState
end Lvm.Bip
