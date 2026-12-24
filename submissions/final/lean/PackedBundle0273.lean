import Lvm6VBRing
import Lvm6PhBClaims
import PackedBundle0266
import PackedBundle0252Part1
import PackedBundle0200
import PackedBundle0250
import Lvm6XBOut

section ScopeLvm6VTwBMA
-- Multiaffinity of the Step-16 `1-SP` phases (`M_32 = 21`, `liftTower`, `4×8` `Ring32`, `SP-NO-SEG0`, `Φ_both`).






set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring Lvm6.Tower32

theorem commitB_ma :
    RetAll (fun c : StackClaim6 × StackClaim6 ↦ c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
      ProgB.commitB := by
  unfold ProgB.commitB
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y' ↦ ?_) _)
  exact ⟨eqClaim_multiaffine P17B.M (z.take P17B.M) y, eqClaim_multiaffine P17B.M (z.drop P17B.M) y'⟩

theorem ringPhaseB_ma (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6)
    (hfb : fb.Multiaffine sh.M) (hst : ∀ c ∈ st, c.Multiaffine sh.M) :
    RetAll (fun c : StackClaim6 => c.Multiaffine sh.M) (ProgB.ringPhaseB sh fb st) := by
  have hst' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc => (multiaffine_iff_mle sh.M c).mp (hst c hc)
  unfold ProgB.ringPhaseB
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ => ?_) _
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun _ => ?_) _
    unfold ProgB.ringBodyB
    refine RetAll.bind ?_
    refine RetAll.of_forall (fun cs => ?_) _
    refine RetAll.bind ?_
    unfold VerifierProgram.require
    split
    · exact (multiaffine_iff_mle sh.M _).mpr (claimOfBH_mleV sh.M fb st (ProgB.ringOutB1 cs) hfb hst')
    · trivial
  · trivial

end Lvm6

namespace Lvm6.V

open LeanVM.Parameters LeanVM.Protocol.Compile Lvm6.Tower32

/-- **The multiaffinity the fast Step-16 `1-SP` opening needs** (on `M_32 = 21` variables, zero `spLink`!). -/
structure MAOKB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) : Prop where
  commit : RetAll (fun c : StackClaim6 × StackClaim6 => c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
    ProgB.commitB
  typed : ∀ x, RetAll (fun o : PhB.OutB => ∀ c ∈ tyC x o, c.Multiaffine P17B.M)
    (PhB.typedProgB (iB x).Ti0 (iB x).Ti1 (iB x).pwA (iB x).pwB (iB x).acc)
  frob : ∀ sp o, RetAll (fun fb : FrobBundle32 => fb.Multiaffine P17B.M) (ProgB.frobEndB sp o)
  ring : ∀ fb st, fb.Multiaffine P17B.M → (∀ c ∈ st, c.Multiaffine P17B.M) →
    RetAll (fun c : StackClaim6 => c.Multiaffine P17B.M) (ProgB.ringPhaseB P17B fb st)

/-- **`MAOKB` at every instance map**, with the typed claims `claimsOnStackB`. -/
theorem maokB (iB : Hdr → ProgB.InstB) : MAOKB iB (fun x o => PhB.claimsOnStackB (iB x).Ti0 (iB x).Ti1 o) where
  commit := commitB_ma
  typed := fun x => PhB.typedProgB_ma _ _ _ _ _
  frob := frobEndB_ma
  ring := ringPhaseB_ma P17B

end Lvm6.V

end ScopeLvm6VTwBMA

section ScopeLvm6XBInd
-- Shape B (`A3b`, `M = 21` / `M_32 = 22`): level 0's column counts (`100` cols = `50` `GF(2^32)` lanes),
-- layout (`2^36` heap), buffer bounds, and glue (`ncB0`, `grpsOKB0`, `layB0`, `numB0`, `glueDB0`).



set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.X

/-! ## Level 0's groups (`T0-3L-S6D4-Mid`, 64 `GF(2^32)` lanes = 128 columns) -/

/-- The columns of level 0's round `r` (`2, 4, 8, 16, 32, 64, 128`). -/
def ncB0 (r : ℕ) : ℕ := 2 * 2 ^ r

/-- **`GrpsOK` at shape B's level 0** inside a `≥ 2^36` heap (`5` groups). -/
theorem grpsOKB0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ 6 0 (XGB.tbD 0) (XGB.tSD 0) (XGB.bfD 0) 6)
    (hL : ∀ r < 6, (sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) r
      (colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ r)).length = dB 0 + 3) :
    GrpsOK M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ ncB0 sz
      gsB0 0 := by
  have hbf : ∀ k ≤ 6, XGB.bfD 0 k < 2 ^ 64 := fun k hk ↦ by interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 6 → (sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) (r + j)
      (colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ (r + j))).length = dB 0 + 3 :=
    fun r j h ↦ hL (r + j) h
  simp only [gsB0, GrpsOK]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    refine grpOK_of hT hbf (by norm_num) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz)
      (by decide) (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpB0] at hj ⊢; omega)) <;>
    simp only [grpB0] at hj <;> interval_cases j <;> decide +kernel

/-- **Level 0's layout facts** (`2^36` heap, height 25, 6 rounds, 128 columns). -/
theorem layB0 :
    XGB.ht6 0 + 1 ≤ 64 ∧ regs ≤ XGB.BD 0 ∧ fdEnd (XGB.BD 0) (XGB.ht6 0) < 2 ^ 64 ∧
      (XGB.ht6 0 + 1) * (XGB.ht6 0 + 1) ≤ 8 * 2 ^ XGB.ht6 0 ∧ dB 0 + 3 ≤ 2 ^ XGB.ht6 0 ∧
      fdEnd (XGB.BD 0) (XGB.ht6 0) ≤ XGB.colBD 0 ∧ 2 ^ XGB.ht6 0 ≤ XGB.strD 0 ∧ regs ≤ XGB.tbD 0 ∧ regs ≤ XGB.tSD 0 ∧
      XGB.tbD 0 + 2 * 6 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 6 + 1 < XGB.BD 0 ∧ XGB.colBD 0 + XGB.strD 0 * 128 ≤ 2 ^ 36 := by
  decide +kernel

/-- **Level 0's buffers and tables** (`32 * 2^25 = 1,073,741,824` row words, `2^36` heap). -/
theorem numB0 :
    (∀ k ≤ 6, regs ≤ XGB.bfD 0 k ∧ XGB.bfD 0 k + bsz 25 0 6 k ≤ 2 ^ 36 ∧ XGB.wB6 0 + 1073741824 ≤ XGB.bfD 0 k ∧
      XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.colBD 0) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.bfD 0 k' ∨
      XGB.bfD 0 k' + bsz 25 0 6 k' ≤ XGB.bfD 0 k) ∧
    (∀ k ≤ 6, (XGB.tbD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.tbD 0) ∧
      (XGB.tSD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.tSD 0)) ∧
    XGB.wB6 0 + 1073741824 ≤ XGB.tbD 0 ∧ XGB.tbD 0 + 2 * 6 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 6 ≤ XGB.colBD 0 ∧
    regs ≤ XGB.wB6 0 ∧ (gsB0.map GroupX.nr).sum = 6 ∧ 128 ≤ ncB0 6 := by
  decide +kernel

/-! ## The glue at level 0 -/

/-- **The glue at level 0**: from level 1's first 32 columns (`κ' = 12, ℓ' = 4`) and `F.hi 0` (6 scalars). -/
theorem glueDB0 (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (s : St) (hM : Inv s.M)
    (hsz : 2 ^ 36 ≤ s.M.size) {Tc' : CT E2 4} {hv : List E2}
    (hsrc : ColsRepN (2 ^ XGB.kapD 1 - 1 + 4) (2 * 2 ^ 4)
      (fun q x ↦ rdK s.M (XGB.colBD 1 + XGB.strD 1 * q + x)) Tc')
    (hhi : SclOK s.M (F.hi 0) 6 hv) :
    ColsRep (dB 0) (fun q x ↦ rdK (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1)
        (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).M (XGB.colBD 0 + XGB.strD 0 * q + x)) (candC (XGB.kapD 0) Tc' hv) ∧
      (∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 2 * XGB.strD 0 ≤ x) →
        rd (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0)
          (XGB.strD 0)) s).M x = rd s.M x) ∧
      Inv (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).M ∧
      (semXIR I (glueIR (XGB.kapD 1) 4 6 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0)) s).o = s.o := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := XGB.glueLay (i := 0) (by norm_num)
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have e32 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e4 : (2 : ℕ) ^ 4 = 16 := by norm_num
  have hcw : XGB.wB6 0 ≤ XGB.colBD 0 := by decide +kernel
  obtain ⟨hA1, hA2⟩ := hF.2.1 0 (by norm_num)
  simp only [Nat.zero_add, XGB.rndD] at g0 g1 g2 g3 g4 g5 g6 g7 g8 hA2
  obtain ⟨a1, a2, a3, a4⟩ := glueIR_cols I s hM (κ' := XGB.kapD 1) (ℓ' := 4) (ℓ := 6)
    (colB' := XGB.colBD 1) (str' := XGB.strD 1) (hA := F.hi 0) (colB := XGB.colBD 0) (str := XGB.strD 0)
    g1 g2 hA1 g3 g4 g5 g6 (by omega) (by omega) g8 (Or.inr (by omega)) (Tc := Tc') (hi := hv)
    (fun u i' y hy ↦ hsrc u i' (by have := bitsToNat_lt u; have := i'.isLt; omega) y
      (by have := Nat.one_le_two_pow (n := XGB.kapD 1); omega)) hhi
  refine ⟨fun u i' x hx ↦ ?_, a2, a3, a4⟩
  have hx' : x < 2 ^ (4 + XGB.kapD 1) + 6 := by
    have := Nat.one_le_two_pow (n := XGB.kapD 0)
    simp only [dB, rndB] at hx; rw [g0] at hx this; omega
  rw [g0]
  exact a1 u i' x hx'

end Lvm6.XB

end ScopeLvm6XBInd
