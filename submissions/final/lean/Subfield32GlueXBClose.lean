import Lvm6XBClose
import Subfield32Good
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueFXBDesc
import Subfield32GlueXBFill
import Subfield32GlueXBInd
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev VerifierProgram)

open Lvm6.X

theorem rows0_bridgeB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} (h0 : 0 < cs.length)
    (hc1 : (cs.getD 0 default).1 = 25) (hz : ∀ p, ∀ t < 18, ((cs.getD 0 default).2.2 p).getD t 0 = 0)
    (hrow : ∀ p < 2 ^ 25, ∀ t < 46, rdK M (XGB.wB6 0 + 46 * p + t) = ((cs.getD 0 default).2.2 p).getD (18 + t) 0) :
    ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 25 ∧
      (∀ p < 2 ^ 25, c.2.2 p = List.replicate 18 0 ++ row p) ∧
      Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs ∧
      ∀ p < 2 ^ 25, ∀ t < 46, rdK M (XGB.wB6 0 + 46 * p + t) = (row p).getD t 0 := by
  let row : ℕ → List BF64 := fun p ↦ ((cs.getD 0 default).2.2 p).drop 18
  have hrow' : ∀ p, ∀ t < 46, (row p).getD t 0 = ((cs.getD 0 default).2.2 p).getD (18 + t) 0 := fun p t _ ↦ by
    simp only [row, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have key : ∀ q, ∀ k < 64, (List.replicate 18 (0 : BF64) ++ row q).getD k 0 =
      ((cs.getD 0 default).2.2 q).getD k 0 := by
    intro q k hk
    by_cases h14 : k < 18
    · rw [hz q k h14, List.getD_append _ _ _ _ (by simp [h14]), List.getD_eq_getElem?_getD,
        List.getElem?_replicate, if_pos h14]
      rfl
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate, List.getD_eq_getElem?_getD,
        show row q = ((cs.getD 0 default).2.2 q).drop 18 from rfl, List.getElem?_drop,
        show 18 + (k - 18) = k by omega, ← List.getD_eq_getElem?_getD]
  refine ⟨row, (25, (cs.getD 0 default).2.1, fun p ↦ List.replicate 18 0 ++ row p), rfl, fun _ _ ↦ rfl, ?_,
    fun p hp t ht ↦ by rw [hrow p hp t ht, hrow' p t ht]⟩
  have e : cs[0]? = some (cs.getD 0 default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]; rfl
  funext u p
  have hs : bitsToNat u < 64 := bitsToNat_lt u
  simp only [Lvm6.Subfield32.Deployed.wordE, List.getElem?_cons_zero, e, Lvm6.Subfield32.Deployed.laneVal, ↓reduceIte, hc1]
  rw [key _ _ (by omega)]

theorem holdsW_rowsB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {i h ℓ : ℕ}
    (hi : i < cs.length) (hc1 : (cs.getD i default).1 = h) (hz : zpB i = 0) (ho : occB i = 2 * 2 ^ ℓ)
    (hrow : ∀ p < 2 ^ h, ∀ t < occB i, rdK M (XGB.wB6 i + occB i * p + t) =
      ((cs.getD i default).2.2 p).getD (zpB i + t) 0) :
    HoldsW M (XGB.wB6 i) h (0 + ℓ) (Lvm6.Subfield32.Deployed.wordE false i (0 + ℓ) h (cs.take (i + 1))) := by
  intro p u
  have hu : bitsToNat u < 2 ^ ℓ := by simpa using bitsToNat_lt u
  have e : (cs.take (i + 1))[i]? = some (cs.getD i default) := by
    rw [List.getElem?_take, if_pos (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by rw [ho]; omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by rw [ho]; omega)
  rw [ho, hz] at a0 a1
  rw [Nat.zero_add (2 * bitsToNat u)] at a0
  rw [Nat.zero_add (2 * bitsToNat u + 1)] at a1
  simp only [Lvm6.Subfield32.Deployed.wordE, e, Lvm6.Subfield32.Deployed.laneVal, Bool.false_eq_true, ↓reduceIte, hc1, Nat.mod_eq_of_lt hp, show Lvm6.Subfield32.Whir.bitsToNat u = LeanVM.Protocol.Whir.bitsToNat u from rfl]
  rw [show XGB.wB6 i + 2 * (↑p * 2 ^ (0 + ℓ) + bitsToNat u) = XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + 2 * bitsToNat u by
      simp only [Nat.zero_add]; ring,
    ← a0, ← a1,
    show XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + (2 * bitsToNat u + 1) = XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + 2 * bitsToNat u + 1 by omega]
  rfl

theorem frontHeapB {M : Mem} {h : List Ev} (hR : RowsDB M h) (hS : Lvm6.Subfield32.XB.FrontSegB M h) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 (h.drop NDB) rs0 o0 l1 → Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 →
      Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
      Lvm6.Subfield32.XB.FrontHeapB FDep M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨c0, c1, c2, i0, i1, s0⟩ := hS rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨hlen, hrows⟩ := hR
  obtain ⟨a1, -, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
  exact ⟨Lvm6.Subfield32.XB.rows0_bridgeB (by omega) a1 a3 a4,
    Lvm6.Subfield32.XB.holdsW_rowsB (i := 1) (h := 23) (ℓ := 4) (by omega) b1 rfl rfl b4,
    Lvm6.Subfield32.XB.holdsW_rowsB (i := 2) (h := 23) (ℓ := 5) (by omega) d1 rfl rfl d4,
    c0, c1, c2, i0, i1, s0⟩

def BackB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) : Prop :=
  DegLE (2 ^ 17 - 1 + 6) U ∧
    2112196 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 (LeanVM.Protocol.Compile.commits h))).card ∧
    Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.w₀B cl) U = cl.2

theorem back_holdsB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) (hU : DegLE (2 ^ 17 - 1 + 6) U)
    (hA : 2112196 - 6 ≤
      (agree (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 (LeanVM.Protocol.Compile.commits h))).card)
    (hW : Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.w₀B cl) U = cl.2) : Lvm6.Subfield32.Deployed.decDB U ∈ Lvm6.Subfield32.Deployed.ballDB h ∧ cl.Holds 23 (Lvm6.Subfield32.Deployed.decDB U) := by
  refine ⟨?_, Lvm6.Subfield32.Deployed.hholdDB cl (LeanVM.Protocol.Compile.commits h) U hU hA hW⟩
  rw [Lvm6.Subfield32.Deployed.ballDB_eq]
  exact ⟨U, (mem_tupleList _ _ _ _ _).mpr ⟨hU, hA⟩, rfl⟩

theorem pick6_eq_decDB {h : List Ev} {cl : StackClaim6} {U : Tup E2 (0 + 6)} (hp : Lvm6.Subfield32.Deployed.IDB.pinned h)
    (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h, cl.Holds 23 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h) (hU : Lvm6.Subfield32.XB.BackB cl h U) :
    pick6 Lvm6.Subfield32.Deployed.IDB h = Lvm6.Subfield32.Deployed.decDB U := by
  obtain ⟨hb, hcl⟩ := Lvm6.Subfield32.XB.back_holdsB cl h U hU.1 hU.2.1 hU.2.2
  have hc : Lvm6.Subfield32.Deployed.decDB U ∈ Lvm6.Subfield32.Deployed.IDB.cands h := ht _ hb hcl
  exact Lvm6.Subfield32.Deployed.IDB.pinned_sub h hp (pick6_mem ⟨_, hc⟩) hc

end Lvm6.Subfield32.XB
