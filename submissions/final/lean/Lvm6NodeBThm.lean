-- Step-16 `1-SP` node theorem (`nodeB`): a good `M_32 = 21` `GF(2^32)` stack `q32` satisfies
-- `RecursionFast.Rel acc c (witOfB x q32)` for any `acc` extending `VInner4Acc vk`!
-- Zero legacy 3L imports; uses `tiPure4_eq_of`/`tiLeaf4_eq_of` discipline via `Lvm6Inner4Node`.
import Lvm6NodeBCopy

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast Lvm LeanVM.Parameters Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Asm
open Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node

private theorem tiPure4_eq_of : tiPure4 = tiPure4Of layLeaf4 layPure4 := rfl

/-- `zViewOf4 ti pw (viewB (qOfCol (toColBS q32)))` equals `zViewOf4 ti pw (viewB q32)` under `RegBoundsOkB`. -/
theorem zViewOf4_viewB_col {copy : ℕ} {ti : TInst6} (hB : PhB.RegBoundsOkB copy ti)
    (pw : ℕ → FK) (q32 : Stack) :
    zViewOf4 ti pw (viewB (PhB.qOfCol (PhB.toColBS q32))) = zViewOf4 ti pw (viewB q32) := by
  funext y
  unfold zViewOf4
  cases hsrc : ti.src? y with
  | none => rfl
  | some s =>
    have hreg : ∃ reg ∈ ti.lay.yregs, reg.src = s ∧ reg.base ≤ y ∧ y < reg.base + 2 ^ reg.log := by
      unfold Lvm6.Ty.TInst6.src? at hsrc
      obtain ⟨reg, hfind, hrs⟩ := Option.map_eq_some_iff.mp hsrc
      have hmem := List.mem_of_find?_eq_some hfind
      have hcond := of_decide_eq_true (List.find?_some (p := fun r : Lvm.Typed.YReg => decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)) hfind)
      exact ⟨reg, hmem, hrs, hcond.1, hcond.2⟩
    obtain ⟨reg, hrm, hrs, hlo, hhi⟩ := hreg
    set i := y - reg.base
    have hy : y = reg.base + i := by omega
    have hi : i < 2 ^ reg.log := by omega
    cases s with
    | com =>
      have hmem : reg ∈ ti.lay.yregs.filter (fun r ↦ r.src == .com) := List.mem_filter.mpr ⟨hrm, by simp [hrs]⟩
      rw [hB.comFilter, List.mem_singleton] at hmem
      subst hmem
      have hsp : 75 * 2 ^ 12 ≤ ti.comW y := by
        rw [hB.comW_eq y (by omega)]; split_ifs <;> omega
      dsimp only
      rw [PhB.toColBS, PhB.viewB_qOfCol_nonSP q32 hsp]
    | ks =>
      have hsp : 75 * 2 ^ 12 ≤ ti.ksW y := by
        rw [hy]; exact (hB.ksW_ok reg hrm (by simp [hrs]) i hi).1
      dsimp only
      rw [PhB.toColBS, PhB.viewB_qOfCol_nonSP q32 hsp]
    | sflat =>
      dsimp only
      split_ifs with hlt
      · have hsp : 75 * 2 ^ 12 ≤ ti.sflatW y := by
          rw [hy]; exact (hB.sflatW_ok reg hrm (by simp [hrs]) i hi (by omega)).1
        rw [PhB.toColBS, PhB.viewB_qOfCol_nonSP q32 hsp]
      · rfl
    | sigma =>
      have hsp : 75 * 2 ^ 12 ≤ ti.sigmaW y := by
        rw [hy]; exact (hB.sigmaW_ok reg hrm (by simp [hrs]) i hi).1
      dsimp only
      rw [PhB.toColBS, PhB.viewB_qOfCol_nonSP q32 hsp]
    | pub | qlt | one => rfl

/-- **The Step-16 `1-SP` node theorem (`nodeB`)**:
a good `M_32 = 21` `GF(2^32)` stack `q32` produces `Rel acc c (witOfB x q32)` for every
acceptance predicate `acc` extending `VInner4Acc vk` (Copy 0 = `Pure4`, Copy 1 = `Leaf4`). -/
theorem nodeB
    (hGuard : guardInner4All = true) (hKs : ksRegAffInner4B = true)
    (hB0 : PhB.RegBoundsOkB 0 tiPure4) (hB1 : PhB.RegBoundsOkB 1 tiLeaf4Copy1)
    {acc : Digest → Signed → Bool} {vk c : Digest}
    (hMono : ∀ c' p, VInner4Acc vk c' p = true → acc c' p = true)
    (x : Lvm6.Hdr) (q32 : Stack)
    (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (hvk : x.vk = vk)
    (hx : x.accIn.1.length = phiVarsBoth) (hg : Good_B x q32) :
    Rel acc c (witOfB x q32) := by
  obtain ⟨hS, ⟨hW0, hW1⟩, hPhi⟩ := hg
  have hGateEq : guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
    funext π acc; simp [guardGate4, FInner4Concrete, hKs]
  have hS4 : SGoodInner4 true (viewB q32) := sGoodInner4_viewB hS
  -- Copy 0 (`Pure4`, `c'`)
  have hW0' : WiringRelE tiPure4.Q tiPure4.lay (zViewOf4 tiPure4 (PhB.pwAOf tiPure4 x) (viewB q32)) := by
    have h0 := hW0
    unfold PhB.zzB at h0
    simp only [↓reduceIte] at h0
    rwa [zViewOf4_viewB_col hB0] at h0
  have hpw0_1 : PhB.pwAOf tiPure4 x (Lvm6.QD.pubBase tiPure4 + 1) = 1 := by
    unfold PhB.pwAOf pwCopy0; rw [ite_eq_left rfl]
  have hpw0_C : ∀ l < 4, PhB.pwAOf tiPure4 x (Lvm6.QD.pubBase tiPure4 + 7 + l) = digWordK x.c' l := fun l hl ↦ by
    unfold PhB.pwAOf pwCopy0
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase tiPure4 + 7 + l - (Lvm6.QD.pubBase tiPure4 + 7) = l by omega]
  have hpw0_V : ∀ l < 4, PhB.pwAOf tiPure4 x (Lvm6.QD.pubBase tiPure4 + 11 + l) = digWordK vk l := fun l hl ↦ by
    unfold PhB.pwAOf pwCopy0
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase tiPure4 + 11 + l - (Lvm6.QD.pubBase tiPure4 + 11) = l by omega, hvk]
  have hpw0_Acc : ∀ j < 90, PhB.pwAOf tiPure4 x (Lvm6.QD.pubBase tiPure4 + 15 + j) =
      (((List.range 44).flatMap fun i ↦ Lvm6.Inner4Ary.Whir4Ext.e2WordsFK (x.accIn.1.getD i 0)) ++
        Lvm6.Inner4Ary.Whir4Ext.e2WordsFK x.accIn.2).getD j 0 := fun j hj ↦ by
    unfold PhB.pwAOf pwCopy0
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by simp; omega),
      show Lvm6.QD.pubBase tiPure4 + 15 + j - (Lvm6.QD.pubBase tiPure4 + 15) = j by omega]
    rfl
  have hCh0 := pure4_childOk_of_wiring_explicit hGuard hKs hx hPhi hS4 hpw0_1 hpw0_C hpw0_V hpw0_Acc hW0'
  rw [← hGateEq] at hCh0
  have hAcc0 : VInner4Acc vk x.c' (childB0 q32) = true := by
    unfold childB0
    rw [decode6_wsB0_eq, sigB0_eq_sigOfQ4]
    exact accWith_VInner4Fast_of_childOk4 hCh0
  -- Copy 1 (`Leaf4`, `leafStmt x.h x.n.toNat`)
  have hW1' : WiringRelE tiLeaf4.Q tiLeaf4.lay (zViewOf4 (tiLeaf4At 1 layLeaf4) (PhB.pwBOf tiLeaf4Copy1 x) (viewB q32)) := by
    have h1 := hW1
    unfold PhB.zzB at h1
    simp only [Nat.one_ne_zero, ↓reduceIte] at h1
    rwa [zViewOf4_viewB_col hB1] at h1
  have hpb1 : Lvm6.QD.pubBase tiLeaf4Copy1 = Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) := by
    have hlay : tiLeaf4Copy1.lay = (tiLeaf4At 1 layLeaf4).lay := rfl
    unfold Lvm6.QD.pubBase; rw [hlay]
  have hpw1_1 : PhB.pwBOf tiLeaf4Copy1 x (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 1) = 1 := by
    unfold PhB.pwBOf pwCopy1; rw [hpb1, ite_eq_left rfl]
  have hpw1_C : ∀ l < 4, PhB.pwBOf tiLeaf4Copy1 x (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l) =
      digWordK (leafStmt x.h x.n.toNat) l := fun l hl ↦ by
    unfold PhB.pwBOf pwCopy1
    rw [hpb1, ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7) = l by omega,
      RecursionFast.leafStmtF_eq]
  have hpw1_V : ∀ l < 4, PhB.pwBOf tiLeaf4Copy1 x (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l) =
      digWordK vk l := fun l hl ↦ by
    unfold PhB.pwBOf pwCopy1
    rw [hpb1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11) = l by omega, hvk]
  have hCh1 := leaf4_childOk_of_wiring_explicit (copy := 1) (isB2 := true) (Or.inr rfl) hGuard hS4
    (fun h ↦ by omega) hpw1_1 hpw1_C hpw1_V hW1'
  rw [← hGateEq] at hCh1
  have hAcc1 : VInner4Acc vk (leafStmt x.h x.n.toNat) (childB1 q32) = true := by
    unfold childB1
    rw [decode6_wsB1_eq, sigB1_eq_sigOfQ4]
    exact accWith_VInner4Fast_of_childOk4 hCh1
  exact ⟨hc, hMono _ _ hAcc0, hMono _ _ hAcc1⟩

end Lvm6.NodeB
