import PackedBundle0362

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
