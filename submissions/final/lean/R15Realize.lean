-- Machine realization of H19 descent. Derived from #140 and #229 Lvm6XInd18.
import R15Stages
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option autoImplicit false
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
def trD (F : FrontA) : ℕ → XIR
  | 0 => .seq (glueIR (kap 1) 4 7 (cols 1) (pitch 1) (F.hi 0) (cols 0) (pitch 0))
      (tr0IR (htH 0) (wB6 0) (bf 0) (F.ch 0) (tb 0) (ts 0))
  | 3 => trF (kap 3) 4 F.s (cols 3) (pitch 3) (htH 3) (bf 3) (F.ch 3) (tb 3) (ts 3)
  | i => trM (kap (i+1)) 4 4 (cols (i+1)) (pitch (i+1)) (F.hi i) (cols i) (pitch i)
      (htH i) (bf i) (F.ch i) (tb i) (ts i)

def LvD (F : FrontA) (i : ℕ) : LevelX := ⟨trD F i, gs i, scratch i, cols i, pitch i⟩
theorem lvRun_size (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ∀ j, (lvRun I Lv s₀ j).M.size = s₀.M.size
  | 0 => rfl
  | j + 1 => by simp only [lvRun, size_sem]; exact lvRun_size I Lv s₀ j


theorem glueRun (I : Array Word) (F : FrontA) (hF : CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) {h : ℕ}
    (hh : htH i = h) (hh64 : h ≤ 64) (s₀ s : St) (hA : Agree s₀ s bDep) (hI : Inv s.M) (hsz : 2 ^ 30 ≤ s.M.size)
    {Tc' : CT E2 4} (hsrc : ColsRepN (2 ^ kap (i + 1) - 1 + 4) (2 * 2 ^ 4)
      (fun q x ↦ rdK s.M (cols (i + 1) + pitch (i + 1) * q + x)) Tc')
    {hv : List E2} (hhi : SclOK s₀.M (F.hi i) 4 hv) {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + 4)}
    (hW : HoldsW s₀.M (wB6 i) h (0 + 4) Q) (hch : ChOK s₀.M (F.ch i) 4 rs)
    (hL : LvD F i = ⟨(LvD F i).tr, gs i, scratch i, cols i, pitch i⟩)
    (htrE : (LvD F i).tr = .seq (glueIR (kap (i + 1)) 4 (rndH i) (cols (i + 1)) (pitch (i + 1)) (F.hi i)
      (cols i) (pitch i)) (trIR (htH i) 0 4 (bf i) (F.ch i) (tb i) (ts i))) :
    LvRun I i (LvD F i) s h (deg i) (tb i) (ts i) 0 4 (nc i) (2 * 2 ^ 4) bDep (domE h hh64) rs Q
      (candC (kap i) Tc' hv) := by
  obtain ⟨n1, -, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16⟩ := num h1 (by omega)
  have hw0 : wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : bDep = 331350016 := rfl
  have hhi' : SclOK s.M (F.hi i) (rndH i) hv := by
    rw [n1]; have := hF.2.1 i hi; rw [n1] at this
    exact hhi.agree hA this.1 (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := glueD I F hF hi s hI hsz hsrc hhi'
  subst hh
  exact lvRunD I F hF h1 (by omega) (LvD F i) hL rfl hh64 s _ hsz _ htrE rfl g3 g4 g1 g2
    (hW.of_frame fun x hx1 hx2 ↦ hA x (by omega) (by omega))
    (hch.agree hA fun k hk ↦ by have := hF.1 i (by omega) k (by rw [n1]; exact hk); omega)

theorem mach_of (I : Array Word) (F : FrontA) (hF : CellsOK F) (s₀ : St) (hM : Inv s₀.M)
    (hsz : 2 ^ 30 ≤ s₀.M.size) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hH : ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs4 sc,
      RunMid H19.mid0 l rs0 o0 l1 → RunMid H19.mid1 l1 rs1 o1 l2 → RunMid H19.mid2 l2 rs2 o2 l3 →
      RunFin H19.finD l3 rs4 sc → FrontHeap F s₀.M cs rs0 o0 rs1 o1 rs2 o2 rs4 sc) :
    Mach I (LvD F) 256 bDep s₀ cs l := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs4 sc r0 r1 r2 r4
  have H := hH rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs4 sc r0 r1 r2 r4
  have hw0 : wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : bDep = 331350016 := rfl
  have e30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hS : ∀ j, 2 ^ 30 ≤ (lvRun I (LvD F) s₀ j).M.size := fun j ↦ by rw [lvRun_size]; exact hsz
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- level 3 begins with `s`
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16⟩ := num (i := 3) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l12⟩ := layoutD (i := 3) (by norm_num)
    have hc4 : cols 3 = 404066368 := rfl
    have hs4 : pitch 3 = 8192 := by norm_num [pitch, htH]
    obtain ⟨hs1, hs2⟩ := hF.2.2
    obtain ⟨a1, a2, a3, a4⟩ := startIR_cols I s₀ hM (κ := 5) (ℓ := 4) (sA := F.s) (colB := cols 3)
      (str := pitch 3) (by omega) hs1 (by norm_num [hs4]) (by omega) (by omega) (by omega) (Or.inr (by omega))
      H.sc
    refine ⟨tb 3, ts 3, nc 3, fun _ x ↦ sc.getD x 0, rep_start_3 sc, ?_⟩
    exact lvRunD I F hF (i := 3) (by norm_num) (by norm_num) (LvD F 3) rfl rfl (by decide) s₀ _ hsz _ rfl rfl a3 a4
      (fun u i' x hx ↦ a1 u i' x (by have : deg 3 = 2 ^ 5 - 1 + 4 := rfl; omega)) a2 H.w4 H.ch4




  · intro U ⟨Tc', hR', hcols⟩ hA hI
    exact ⟨tb 2, ts 2, nc 2, candC (kap 2) Tc' o2.hi, rep_start_2 hR' o2.hi,
      glueRun I F hF (i := 2) (by norm_num) (by norm_num) rfl (by decide) s₀ _ hA hI (hS 1) hcols H.hi2 H.w2
        H.ch2 rfl rfl⟩
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    exact ⟨tb 1, ts 1, nc 1, candC (kap 1) Tc' o1.hi, rep_start_1 hR' o1.hi,
      glueRun I F hF (i := 1) (by norm_num) (by norm_num) rfl (by decide) s₀ _ hA hI (hS 2) hcols H.hi1 H.w1
        H.ch1 rfl rfl⟩
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    have hhi : SclOK (lvRun I (LvD F) s₀ 3).M (F.hi 0) (rndH 0) o0.hi :=
      H.hi0.agree hA (hF.2.1 0 (by norm_num)).1 (by have := (hF.2.1 0 (by norm_num)).2; omega)
    obtain ⟨g1, g2, g3, g4⟩ := glueD I F hF (i := 0) (by norm_num) _ hI (hS 3) hcols hhi
    obtain ⟨row, c, hc1, hw, hcr, hweq, hrow⟩ := H.rows0
    have e20 : (2 : ℕ) ^ 19 = 524288 := by norm_num
    refine ⟨tb 0, ts 0, nc 0, candC (kap 0) Tc' o0.hi, rep_start_0 hR' o0.hi, ?_⟩
    exact lvRunD_0 I F hF (LvD F 0) rfl _ _ (hS 3) _ rfl rfl g3 g4 g1 g2
      ⟨row, c, hc1, hw, hcr, hweq, fun p hp t ht ↦ by
        rw [← hrow p hp t ht]; simp only [rdK]; rw [hA _ (by omega) (by omega)]⟩
      (H.ch0.agree hA fun k hk ↦ by have := hF.1 0 (by norm_num) k hk; omega)


theorem cells : CellsOK F17 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro i hi k hk
    interval_cases i <;> norm_num [F17, regs, wB6, rndH] at * <;> omega
  · intro i hi
    interval_cases i <;> decide +kernel
theorem actual_eq (i : ℕ) (hi : i < 4) : LvD F17 i = actual i := by
  interval_cases i <;> rfl

#print axioms mach_of
#print axioms cells
#print axioms actual_eq
end Lvm6.X.Wide
