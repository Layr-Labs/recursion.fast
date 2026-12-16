-- Specialize the A3b probability decomposition to Focus's actual verifier.
import FocusUnion
namespace Lvm.Bip.FocusTail
open RecursionFast Lvm6 Lvm6.FocusWire Lvm6.FocusWire.Frozen Lvm.FS Lvm.FS.Scheme Lvm.T
open scoped NNReal
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Conditional knowledge-soundness reduction. To obtain a certificate one
must supply the interactive potential and the final witness implication. -/
theorem union_safe_ks (vk : Digest) (roots pin : Pins)
    (R : Digest → Wit → Prop) (E' : Digest → Proof → Log → Option Wit)
    (state : Interactive (pathLabel roots) pin)
    (finish : ∀ L c π, L.length ≤ logCap → ¬FullBad L →
      ¬failed (pathLabel roots) pin L → state.W L < 1 →
      (Vwith (Cert.VScU4 verify) vk c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w) :
    KS R (Vwith (Cert.VScU4 verify) vk) E' ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  have hqV := fun H => V_queries_le (Cert.VScU4 verify) H (fun v c π _ => Cert.queries_VScU4 verify queries_VSBcompact H v c π) vk
  have hfinal : ∀ L c π, L.length ≤ logCap → ¬ BadOff L → joint state L < 1 →
      (Vwith (Cert.VScU4 verify) vk c π).runLog L = some true → ∃ w, E' c π L = some w ∧ R c w := by
    intro L c π len off small
    rw [joint,ite_eq_right off] at small
    obtain ⟨fb,no,ok,lt⟩ := safe (lab:=pathLabel roots) (pin:=pin) len (lt_of_le_of_lt le_self_add small)
    have good : ¬failed (pathLabel roots) pin L := by unfold failed; grind
    exact finish L c π len fb good (lt_of_le_of_lt le_add_self small)
  refine ⟨hqV, fun A Q hA hQ => ?_⟩
  set G : OProg (Digest × Proof) := A.bind fun x => ((Vwith (Cert.VScU4 verify) vk) x.1 x.2).bind fun _ => .ret x
  set n := Q + qVlvm
  have hG : ∀ H, (G.queries H).length ≤ n := fun H => by
    rw [OProg.queries_bind, OProg.queries_bind, List.length_append, List.length_append]
    have hret : ((OProg.ret (A.run H) : OProg (Digest × Proof)).queries H).length = 0 := rfl
    simp only [OProg.queries, List.length_nil, add_zero]
    exact Nat.add_le_add (hA H) (hqV H _ _)
  let Win : (Digest × Proof) → Log → Prop := fun x L =>
    ((Vwith (Cert.VScU4 verify) vk) x.1 x.2).runLog L = some true ∧ ¬ ∃ w, E' x.1 x.2 L = some w ∧ R x.1 w
  have hsplit : prob Win G [] ≤ prob (fun _ L => BadOff L) G [] +
      prob (fun x L => ¬ BadOff L ∧ Win x L) G [] := by
    refine (prob_mono (fun x L hw => ?_) G []).trans (prob_or_le _ _ G [])
    by_cases ho : BadOff L
    · exact Or.inl ho
    · exact Or.inr ⟨ho, hw⟩
  have h1 : prob (fun _ L => BadOff L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 :=
    prob_badOff_le G n hG hQ
  let kDummy : KState R (fun _ _ => .ret false) (fun _ _ _ => none) (2047 / 2^139) :=
    { μ := joint state
      empty := joint_empty state
      step := joint_step state
      final := fun _ _ _ _ _ h => by simp [OProg.runLog] at h }
  have h2 : prob (fun x L => ¬ BadOff L ∧ Win x L) G [] ≤ (n : ℝ≥0) * (2047 / 2^139) :=
    PaperTheorem.prob_le_of_pot kDummy (fun x L => ¬ BadOff L ∧ Win x L)
      (fun x L ⟨hno, hacc, hext⟩ hlen => not_lt.mp fun hlt => hext (hfinal L x.1 x.2 hlen hno hlt hacc))
      G n hG hQ
  calc prob Win G []
      ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * (2047 / 2^139) := hsplit.trans (add_le_add h1 h2)
    _ ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 + (n : ℝ≥0) * (2047 * (2 : ℝ≥0)⁻¹ ^ 139) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (by rw [div_eq_mul_inv,inv_pow]) zero_le)
    _ = ((Q : ℝ≥0) + (qVlvm : ℝ≥0)) * (2 : ℝ≥0)⁻¹ ^ 128 := by
        have h2048 : (2 : ℝ≥0)⁻¹ ^ 139 + 2047 * (2 : ℝ≥0)⁻¹ ^ 139 = (2 : ℝ≥0)⁻¹ ^ 128 := by
          rw [← NNReal.coe_inj]; push_cast; norm_num
        rw [← mul_add, h2048]; simp [n]
#print axioms union_safe_ks
end Lvm.Bip.FocusTail
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip FocusTail Frozen
open Lvm6.BipBridge (mode4 noMerkleFS_scheme4 mchgProgOK_scheme4 commitsTagOK0_scheme4 VBip4_off VBip4_leaf)
open Lvm6.Subfield32.Snd (P₂ ok₂ followsP₂)
open Lvm6.Cert (scheme4 isB VScU4 VScU4_other VScU4_isLeaf VScU4_isB VSc6_replays)
open Multiproof.SmallCaps (rawBytes)
open RecursionFast.WitnessSending (decode)
open scoped NNReal
set_option maxRecDepth 30000
set_option maxHeartbeats 800000

noncomputable def fromRaw (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true)
    (vk c : Digest) (raw : Proof) (L : Log) :=
  forestExt (S:=scheme4 (V.Φ6 V.base6 hB) vk P₂ (ok₂ vk)) mode4 (focusK hB hG vk) c raw L

noncomputable def unionExtract (hB : V.staticOk6 V.base6 = true)
    (hG : Lvm6.Leaf.Asm.guardLeaf = true) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π then
    if isB π then transcriptExtractor hB hG (keyOf π) c π L
    else fromRaw hB hG (rawKey (legacyRaw π)) c (legacyRaw π) L
  else decode π

theorem recursive_on (hB : V.staticOk6 V.base6 = true) (hG : Lvm6.Leaf.Asm.guardLeaf = true)
    (vk : Digest) :
    KS (Rel (accV (Cert.VScU4 verify) vk)) (Vwith (VScU4 verify) vk) (unionExtract hB hG)
      ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  let Φ := V.Φ6 V.base6 hB
  let S := Cert.scheme4 Φ vk P₂ (ok₂ vk)
  have fs := noMerkleFS_scheme4 Φ (V.phasesFollow6 V.base6 hB) vk P₂ (ok₂ vk) followsP₂
  have prog := mchgProgOK_scheme4 Φ vk (ok₂ vk)
  have tags := commitsTagOK0_scheme4 Φ (V.phasesFollow6 V.base6 hB) vk P₂ (ok₂ vk)
  let roots := rootsAt S mode4
  let pin : Pins := fun _ _ => default
  let state := forestState (S:=S) mode4 (focusK hB hG vk) fs prog (focus_budget hB hG vk) (pathLabel roots) pin
  refine union_safe_ks vk roots pin (Rel (accV (Cert.VScU4 verify) vk)) (unionExtract hB hG) state ?_
  intro L c π len fb good small acc
  cases hS : isS π
  · simpa only [unionExtract,hS,Bool.false_eq_true,↓reduceIte] using V_W_runLog (VScU4 verify) vk c π hS acc
  rw [V_S (VScU4 verify) vk c π hS] at acc
  rw [unionExtract,ite_eq_left hS]
  cases hb : isB π
  · obtain ⟨hk,va⟩ := legacy_dispatch hB vk c π L hb acc
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [hk]
    exact finish (S:=S) mode4 (focusK hB hG vk) fs prog tags L c (legacyRaw π) fb len good small va
  · rw [VScU4_isB verify vk c π hb] at acc
    obtain ⟨_,_,raw,_,hr,_,_,_,_,va⟩ := focus_dispatch Φ L vk c π acc
    rw [ite_eq_left rfl,keyOf_eq acc]
    unfold transcriptExtractor
    rw [hr,Option.bind_some]
    exact finish (S:=S) mode4 (focusK hB hG vk) fs prog tags L c raw fb len good small va
#print axioms recursive_on
end Lvm6.FocusWire
