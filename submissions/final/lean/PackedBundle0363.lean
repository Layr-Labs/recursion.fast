import PackedBundle0362

section ScopePackedJointExtractCertificate


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 8000

theorem certificate_of_joint_extraction (extra : Chain.Extras) (off : Log → Prop)
    (additional : Log → ℝ≥0)
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141)
    (law : MaskLaw (jointPotential extra additional))
    (opening : ∀ vk, OpeningLaw vk extra off additional)
    (eligible : ∀ vk, Eligibility vk extra) :
    CertificateR XB.declared6B (candidate packedProgram) := by
  exact certificate_of_ks _ packed_resources.1 packed_resources.2 fun vk =>
    mask_ks (load_budget small) _ vk law
      (jointExtract_of_eligible vk extra off additional (opening vk) (eligible vk))

end Packed674.Machine

end ScopePackedJointExtractCertificate

section ScopePackedOpeningLaw


namespace Packed674.Binding
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {L pre tail t : Log} {q : ByteArray} {a root : Digest} {k : Fin 3} {i : Nat}
    {req : Request} {v : Proof} {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor}
    {j : Fin L.length}


attribute [local irreducible] ragSumHMchg ragMTop PTop ragBadTop28 retro ragBadMchg
theorem opening (vk : Digest) :
    OpeningLaw vk extra Packed674.Late.Bad (bindingCost retro) := by
  intro L c π a e book cost safe live h
  have good : ¬(ragBadTop28 L ∨ retro L) := by
    intro bad
    rw [bindingCost,ite_eq_left bad] at cost
    exact (lt_irrefl _ cost)
  rw [bindingCost,ite_eq_right good] at cost
  have top : ¬ragBadTop28 L := fun bad => good (.inl bad)
  have no : ¬retro L := fun bad => good (.inr bad)
  have rest : ragSumHMchg L < 1 := lt_of_le_of_lt (show ragSumHMchg L ≤ PTop (ragMTop L) + ragSumHMchg L from le_add_self) cost
  have low := ragNot_badMchg_of_sumHMchg_lt_one (L := L) rest
  constructor
  · obtain ⟨_,_,_,_,seed,_⟩ := h.run.lastSeed
    obtain ⟨t,dh,_⟩ := final_draw_history h.view h.run.last h.hist.last h.ver
    exact bind_tree live.clean safe live.cap dh seed h.hist.right.beforeDraw e.last top low no
  · obtain ⟨_,_,_,_,seed,_⟩ := h.run.middleSeed
    obtain ⟨t,dh⟩ := early_draw_history (k := 1) (req := a.exec.middle.request) (by decide)
      h.hist.right.draw h.ver
    exact bind_tree live.clean safe live.cap dh seed h.hist.left.beforeDraw e.middle top low no
  · have seed : Seeded L 0 a.initial {pi := π,st := a.st,k := Front.packedSize} a.u :=
      ⟨⟨h.seed,h.anchored⟩⟩
    obtain ⟨t,dh⟩ := early_draw_history (k := 0) (req := a.exec.first.request) (by decide)
      h.hist.left.draw h.ver
    exact bind_tree live.clean safe live.cap dh seed h.before e.first top low no

theorem small (G : OProg (Digest × Proof)) (n : Nat) (bound : ∀ H, (G.queries H).length ≤ n)
    (_ : n ≤ logCap) :
    prob (fun _ L => Packed674.Late.Bad L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141 := by
  by_cases zero : n = 0
  · subst n
    cases G with
    | ret x => simp [prob,Packed674.Late.not_bad_nil]
    | query q f => simpa [OProg.queries] using bound (fun _ => default)
  refine (Packed674.Late.prob_bad_le G).trans ?_
  have one : (1 : ℝ≥0) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  calc
    _ ≤ (2 : ℝ≥0)⁻¹ ^ 141 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
    _ ≤ _ := le_mul_of_one_le_left (by positivity) one

end
end Packed674.Binding

end ScopePackedOpeningLaw

section ScopePackedJointExtract



namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 9000

theorem packed_eligible (vk : Digest) (extra : Chain.Extras) : Eligibility vk extra := by
  intro L π c a u paid e paths
  exact paid.eligible e (paid.holds e paths)

theorem jointExtract (vk : Digest) (extra : Chain.Extras)
    (off : Log → Prop) (additional : Log → ℝ≥0) (opening : OpeningLaw vk extra off additional) :
    MaskExtraction (fun L => BadOff L ∨ off L) packedProgram (jointPotential extra additional) vk :=
  jointExtract_of_eligible vk extra off additional opening (packed_eligible vk extra)

theorem jointCertificate (extra : Chain.Extras) (off : Log → Prop) (additional : Log → ℝ≥0)
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141)
    (law : MaskLaw (jointPotential extra additional))
    (opening : ∀ vk, OpeningLaw vk extra off additional) :
    CertificateR XB.declared6B (candidate packedProgram) :=
  certificate_of_joint_extraction extra off additional small law opening (fun vk => packed_eligible vk extra)

end Packed674.Machine

end ScopePackedJointExtract

section ScopePackedCertified




namespace Packed674.Machine
open RecursionFast Lvm6 Lvm6.CombinedCert

/-- The three packed commitments share a single log and a single error budget. -/
theorem packedCertificate : CertificateR XB.declared6B (candidate packedProgram) :=
  jointCertificate Binding.extra Packed674.Late.Bad (bindingCost Binding.retro)
    Binding.small (jointLaw Binding.extra Binding.retro Binding.retro_law) Binding.opening

end Packed674.Machine

end ScopePackedCertified
