import SmallCapsFillFacts

set_option autoImplicit false
set_option maxRecDepth 1500

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6 Lvm6.X Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open ShortFrontAligned (denseBase)

attribute [local irreducible] semXIR fillTab layeredFillTab cpsIR

theorem fillFromReadyWith {Φ : Phases} (hF : PhasesFollow Φ P17)
    (hW : ∀ cl, QLen tPD (Φ.whir P17 cl))
    {vk c : Digest} {π raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
    (hs : raw.size = 196096) (front : St) (m1 : Inv front.M) (m2 : front.o = #[])
    (tab : List (Bool × Nat × Nat))
    (tabOk : tab.all (cpOK 33554432 67108864) = true)
    (uniq : (tab.map fun e => e.2.2).Nodup)
    (destinations : tab.map (fun e => e.2.2) = fillTab.map (fun e => e.2.2))
    (maps : ∀ e ∈ fillTab, relocatedSource e ∈ tab)
    (ready : FrontReady front.M raw L) (hsz : 67108864 ≤ front.M.size) :
    let final := semXIR (extractorInput c π L).toArray (cpsIR tab) front
    Inv final.M ∧ final.o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) → rd final.M y = rd front.M y) ∧
    RowsD final.M h ∧ FrontSeg final.M h ∧
    ∀ (cl : StackClaim6) (n : Nat) (b : Bool), (whirP cl).after (h.drop n) = some (.ret b) → n = ND := by
  dsimp only
  obtain ⟨reads,keep,inv,same, _⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864
    tab front m1 hsz tabOk uniq
  let final := semXIR (extractorInput c π L).toArray (cpsIR tab) front
  have unaffected : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) → rd final.M y = rd front.M y :=
    fun y hy out => keep y hy (by rw [destinations]; exact notin_dsts out)
  have copy : ∀ e ∈ fillTab, rd final.M e.2.2 =
      cpV (extractorInput c raw L).toArray front.M e := by
    intro e he
    have hCopy := maps e he
    have hRead := reads _ hCopy
    rw [relocated_dst] at hRead
    exact hRead.trans (layeredFill_word c π raw L front hs ready.2.2 e he)
  exact ⟨inv,same.trans m2,unaffected,
    fillFacts hF hW hE hs front.M final.M ready (fun y hy high => unaffected y hy (Or.inr high)) copy⟩

theorem layeredFill_eq : layeredFill = cpsIR layeredFillTab := rfl

theorem fillFromReady {Φ : Phases} (hF : PhasesFollow Φ P17)
    (hW : ∀ cl, QLen tPD (Φ.whir P17 cl))
    {vk c : Digest} {π raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
    (hs : raw.size = 196096) (front : St) (m1 : Inv front.M) (m2 : front.o = #[])
    (ready : FrontReady front.M raw L) (hsz : 67108864 ≤ front.M.size) :
    let final := semXIR (extractorInput c π L).toArray layeredFill front
    Inv final.M ∧ final.o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) → rd final.M y = rd front.M y) ∧
    RowsD final.M h ∧ FrontSeg final.M h ∧
    ∀ (cl : StackClaim6) (n : Nat) (b : Bool), (whirP cl).after (h.drop n) = some (.ret b) → n = ND := by
  rw [layeredFill_eq]
  exact fillFromReadyWith hF hW (π := π) hE hs front m1 m2 layeredFillTab
    layeredFill_ok.1 layeredFill_ok.2 layeredFillDests
    (fun e he => by unfold layeredFillTab; exact List.mem_map.mpr ⟨e,he,rfl⟩) ready hsz

end Multiproof.SmallCaps
