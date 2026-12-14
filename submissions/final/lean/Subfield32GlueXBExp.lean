import Lvm6XBExp
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

open Lvm6.X

attribute [local irreducible] entryK storeM

theorem expIR_holdsB (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 46 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 46 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrowL : ∀ p < 2 ^ h, (row p).length = 46)
    (hrow : ∀ p < 2 ^ h, ∀ t < 46, rdK s.M (base + 46 * p + t) = (row p).getD t 0) :
    HoldsW (semXIR I (expIRB h base buf) s).M buf h 6
      (fun u p ↦ Lvm6.Subfield32.Deployed.laneVal true (List.replicate 18 0 ++ row p) (bitsToNat u)) := by
  obtain ⟨-, -, hv, -⟩ := expIRB_sem I s hM hb hb2 hbuf hbuf2 hsz hdis
  intro p u
  dsimp only
  have hu : bitsToNat u < 64 := bitsToNat_lt u
  obtain ⟨e0, e1⟩ := hv p p.2 (bitsToNat u) hu
  have ea : buf + 2 * ((p : ℕ) * 2 ^ 6 + bitsToNat u) = buf + 2 * (64 * p + bitsToNat u) := by ring
  have hl64 : (List.replicate 18 (0 : BF64) ++ row p).length = 64 := by simp [hrowL p p.2]
  rw [rdE2, ea, Lvm6.Subfield32.Deployed.laneVal, if_pos rfl, hl64, if_neg (by decide), QuadraticAlgebra.algebraMap_eq]
  by_cases hk : bitsToNat u < 46
  · rw [getD_pad_shiftB _ _ hk, ← hrow p p.2 (45 - bitsToNat u) (by omega)]
    rw [if_pos hk, show base + 46 * (p : ℕ) + 45 - bitsToNat u = base + 46 * p + (45 - bitsToNat u) by omega]
      at e0
    simp only [rdK, e0, e1]
    rfl
  · rw [getD_replicate_ltB _ _ (by omega)]
    rw [if_neg hk] at e0
    simp only [rdK, e0, e1]
    rfl

theorem expIR_holds_wordEB (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 46 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 46 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrowL : ∀ p < 2 ^ h, (row p).length = 46)
    (hrow : ∀ p < 2 ^ h, ∀ t < 46, rdK s.M (base + 46 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = List.replicate 18 0 ++ row p) :
    HoldsW (semXIR I (expIRB h base buf) s).M buf h 6 (Lvm6.Subfield32.Deployed.wordE true 0 6 h cs) := by
  have H := Lvm6.Subfield32.XB.expIR_holdsB I s hM hb hb2 hbuf hbuf2 hsz hdis row hrowL hrow
  intro p u
  rw [H p u, Lvm6.Subfield32.Deployed.wordE, hc]
  dsimp only
  rw [hc1, Nat.mod_eq_of_lt p.2, hcr p p.2]
  all_goals rfl

end Lvm6.Subfield32.XB
