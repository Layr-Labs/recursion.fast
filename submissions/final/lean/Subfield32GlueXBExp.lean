import Lvm6XBExp
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
set_option autoImplicit false
set_option maxRecDepth 8000

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

open Lvm6.X

attribute [local irreducible] entryK storeM

theorem expIR_holdsB (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 32 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 32 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 32, rdK s.M (base + 32 * p + t) = (row p).getD t 0) :
    HoldsW (semXIR I (expIRB h base buf) s).M buf h 6
      (fun u p ↦ Lvm6.Subfield32.Deployed.laneVal true (row p) (bitsToNat u)) := by
  obtain ⟨-, -, hv, -⟩ := expIRB_sem I s hM hb hb2 hbuf hbuf2 hsz hdis
  intro p u
  dsimp only
  have hu : bitsToNat u < 64 := bitsToNat_lt u
  obtain ⟨e0, e1⟩ := hv p p.2 (bitsToNat u) hu
  have ea : buf + 2 * ((p : ℕ) * 2 ^ 6 + bitsToNat u) = buf + 2 * (64 * p + bitsToNat u) := by ring
  rw [rdE2, ea, Lvm6.Subfield32.Deployed.laneVal, ite_eq_left rfl, QuadraticAlgebra.algebraMap_eq]
  have hr := hrow p p.2 (31 - bitsToNat u / 2) (by omega)
  have hwd : (rd s.M (base + 32 * (p : ℕ) + (31 - bitsToNat u / 2))).toNat =
      ((row p).getD (31 - bitsToNat u / 2) 0).toBitVec.toNat := by
    rw [← hr]; unfold rdK wK; simp [BF64.toBitVec_ofBitVec]
  have hkdiv : (63 - bitsToNat u) / 2 = 31 - bitsToNat u / 2 := by omega
  have hlt64 : ((row p).getD (31 - bitsToNat u / 2) 0).toBitVec.toNat < 2 ^ 64 :=
    ((row p).getD (31 - bitsToNat u / 2) 0).toBitVec.isLt
  have hbits : (if bitsToNat u % 2 = 0
        then (rd s.M (base + 32 * (p : ℕ) + (31 - bitsToNat u / 2))).toNat / 2 ^ 32
        else (rd s.M (base + 32 * (p : ℕ) + (31 - bitsToNat u / 2))).toNat % 2 ^ 32) =
      Lvm6.Subfield32.Deployed.lane32Bits (row p) (bitsToNat u) := by
    unfold Lvm6.Subfield32.Deployed.lane32Bits
    dsimp only
    rw [hkdiv, hwd]
    by_cases hpar : bitsToNat u % 2 = 0
    · rw [ite_eq_left hpar, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right hpar, ite_eq_left (by omega)]
  rw [hbits] at e0
  show (⟨rdK (semXIR I (expIRB h base buf) s).M (buf + 2 * (64 * (p : ℕ) + bitsToNat u)),
         rdK (semXIR I (expIRB h base buf) s).M (buf + 2 * (64 * (p : ℕ) + bitsToNat u) + 1)⟩ : E2) =
       ⟨Lvm6.Subfield32.point (Lvm6.Subfield32.Deployed.lane32Bits (row p) (bitsToNat u)), 0⟩
  simp only [rdK, e0, e1]
  rfl

theorem expIR_holds_wordEB (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 32 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 32 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 32, rdK s.M (base + 32 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = row p) :
    HoldsW (semXIR I (expIRB h base buf) s).M buf h 6 (Lvm6.Subfield32.Deployed.wordE true 0 6 h cs) := by
  have H := Lvm6.Subfield32.XB.expIR_holdsB I s hM hb hb2 hbuf hbuf2 hsz hdis row hrow
  intro p u
  rw [H p u, Lvm6.Subfield32.Deployed.wordE, hc]
  dsimp only
  rw [hc1, Nat.mod_eq_of_lt p.2, hcr p p.2]
  rfl

end Lvm6.Subfield32.XB
