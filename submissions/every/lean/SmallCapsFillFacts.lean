import SmallCapsFillRows

set_option autoImplicit false
set_option maxRecDepth 1500

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6 Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open ShortFrontAligned (denseBase)

attribute [local irreducible] semXIR fillTab layeredFillTab cpsIR

theorem fillFacts {Φ : Phases} (hF : PhasesFollow Φ P17)
    (hW : ∀ cl, QLen tPD (Φ.whir P17 cl))
    {vk c : Digest} {raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
    (hs : raw.size = 178272) (A B : Mem) (ready : FrontReady A raw L)
    (keep : ∀ y, regs ≤ y → 67108864 ≤ y → rd B y = rd A y)
    (copy : ∀ e ∈ fillTab, rd B e.2.2 = cpV (extractorInput c raw L).toArray A e) :
    RowsD B h ∧ FrontSeg B h ∧
    ∀ (cl : StackClaim6) (n : Nat) (b : Bool), (whirP cl).after (h.drop n) = some (.ret b) → n = ND := by
  obtain ⟨_,comm,hist⟩ := front6_hist hF hW hE
  refine ⟨restoreRows ready comm keep, ?_, ?_⟩
  · apply frontSeg_of
    · intro n dst hr cc he
      exact req_smp_late (I := (extractorInput c raw L).toArray) (Mf := A) (M := B)
        hist copy ready.2.1 hr he
    · intro n dst hr cc he
      exact req_rd (I := (extractorInput c raw L).toArray) (Mf := A) (M := B)
        rfl rfl hs hist copy hr he
  · intro cl n b ex
    exact n0_eq hist ex

end Multiproof.SmallCaps
