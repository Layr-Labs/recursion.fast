import Subfield32Static
set_option autoImplicit false
set_option maxRecDepth 800000
set_option maxHeartbeats 5500000
namespace Lvm6.Subfield32
open RecursionFast Lvm.X Lvm6.CompactB Lvm6.Subfield32.Static
/-- F-p2: the copies have no output (as `Lvm6.X.hasOut_cpsIR`). -/
theorem hasOutF_cpsIR : ∀ tab, Lvm6.FD.hasOutF (Lvm6.X.cpsIR tab) = false
  | [] => rfl
  | e :: es => by
    rcases e with ⟨b, _, _⟩
    cases b <;> simp [Lvm6.X.cpsIR, Lvm6.X.cp1IR, Lvm6.FD.hasOutF, hasOutF_cpsIR es]

/-- F-p2: the five facts of the descent without the fill block (`sizeIR` is `306,039`); the bounds leave room for a
fill block of `21 * 596 + 4` statements and steps. -/
theorem descB_checked :
    wellFormed (Desc.descB Lvm6.X.FDep) = true ∧ fixed (Desc.descB Lvm6.X.FDep) = true ∧
    Lvm6.FD.hasOutF (Desc.descB Lvm6.X.FDep) = false ∧ cost (Desc.descB Lvm6.X.FDep) 0 ≤ 199999999987479 ∧
    sizeIR (Desc.descB Lvm6.X.FDep) ≤ 332479 := by decide +kernel

/-- Check the five closed facts together so the kernel can reuse the expanded decoder. -/
theorem descent_checked :
    wellFormed Desc.descBcC = true ∧ fixed Desc.descBcC = true ∧
    Lvm6.FD.hasOutF Desc.descBcC = false ∧ cost Desc.descBcC 0 ≤ 200000000000000 ∧
    sizeIR Desc.descBcC ≤ 345000 := by
  -- F-p2: the fill block by the generic `cpsIR` lemmas (its table is not evaluated), the rest by `descB_checked`.
  have e : Desc.descBcC = .seq (Lvm6.X.cpsIR fillTabBC) (Desc.descB Lvm6.X.FDep) := rfl
  have sw : ∀ p q, wellFormed (.seq p q) = (wellFormed p && wellFormed q) := fun _ _ => rfl
  have sf : ∀ p q, fixed (.seq p q) = (fixed p && fixed q) := fun _ _ => rfl
  have sh : ∀ p q, Lvm6.FD.hasOutF (.seq p q) = (Lvm6.FD.hasOutF p || Lvm6.FD.hasOutF q) := fun _ _ => rfl
  have sc : ∀ p q, cost (.seq p q) 0 = cost p 0 + cost q 0 + 1 := fun _ _ => rfl
  have ss : ∀ p q, sizeIR (.seq p q) = sizeIR p + sizeIR q + 1 := fun _ _ => rfl
  have hc := Lvm6.X.cost_cpsIR 0 fillTabBC
  have hs := Lvm6.X.sizeIR_cpsIR fillTabBC
  rw [fillTabBC_facts.2.2] at hc hs
  obtain ⟨d1, d2, d3, d4, d5⟩ := descB_checked
  rw [e, sw, sf, sh, sc, ss, (wellFormed_iff _).mpr (Lvm6.X.wf_cpsIR _), (fixed_iff _).mpr (Lvm6.X.noLoopT_cpsIR _),
    hasOutF_cpsIR, d1, d2, d3]
  exact ⟨rfl, rfl, rfl, by omega, by omega⟩

theorem descent_ok : Lvm6.XB.DescOkGB Desc.descBcC where
  wf := (wellFormed_iff _).mp descent_checked.1
  noLoopT := (fixed_iff _).mp descent_checked.2.1
  outs t := outs_zero _ t descent_checked.2.2.1
  cost t := by
    rw [cost_fixed _ _ ((fixed_iff _).mp descent_checked.2.1)]
    exact descent_checked.2.2.2.1

end Lvm6.Subfield32
