import G3RTreeSound
import G3RNative
import G3RTranscript

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

namespace Lvm6.V.T24

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.K R9T24 RecursionFast Finset

theorem columnLength24 {κ : ℕ} (hκ : 1 ≤ κ) (h : Digest) (v : HeadV24) (hρ : v.2.1.length = κ - 1) :
    ∀ c ∈ treeCols24 κ h v, c.1.length = κ + 6 := by
  intro c hc
  simp only [treeCols24, List.mem_append, List.mem_map, List.mem_range, List.append_assoc] at hc
  rcases hc with ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩ <;> simp [hρ] <;> omega

theorem treeTapeClaims_of_holds {κ : ℕ} (hκ : 1 ≤ κ) (h : Digest) (t : TreeOut24) (q : Stack)
    (hρ : t.v.2.1.length = κ - 1) (hpt : t.en.pt.length = κ + 6) (hs : t.en.s.length = 64)
    (hh : (treeColsOut24 κ h t).Holds (κ + 6) q) : TreeClaims24 κ q h t := by
  have cols : ∀ c ∈ treeCols24 κ h t.v, ColTrue (κ + 6) q c := by
    intro c hc
    have hl := columnLength24 hκ h t.v hρ c hc
    have cw := hh.2 _ (List.mem_map_of_mem (f := fun c : SClaim ↦ (fun x ↦ eqPt c.1 x, c.2)) hc)
    change StackClaim6.Holds (κ + 6) (fun x ↦ eqPt c.1 x, c.2) q at cw
    rw [← hl] at cw ⊢
    exact ⟨rfl, (stepMleK_eq_holds q c).symm.trans cw⟩
  refine ⟨⟨hpt, hs, fun i hi ↦ ?_⟩, ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩, fun m hm ↦ ?_⟩
  · have hi' := hh.1 ⟨i, hi⟩
    change (∑ x : Fin (2 ^ (κ + 6)), eqPt t.en.pt (boolPt (κ + 6) x) * bitE (q x) i) = t.en.s.getD i 0 at hi'
    rw [← hi', Fin.sum_univ_eq_sum_range (fun x ↦ eqPt t.en.pt (boolPt (κ + 6) x) * bitE (q x) i)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hpt, eqPt_boolPt, bitE_eq]
  · have hc : (t.v.2.1 ++ [0] ++ bitsF m 6,
        t.v.2.2.1.getD m 0 + eqAtF t.v.2.1 0 * kF (t.v.1.getD m 0)) ∈ treeCols24 κ h t.v := by
      simp only [treeCols24, List.append_assoc, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨m, hm, rfl⟩
    exact (cols _ hc).2
  · have hc : (t.v.2.1 ++ [0] ++ bitsF (4 + m) 6,
        t.v.2.2.1.getD (4 + m) 0) ∈ treeCols24 κ h t.v := by
      simp only [treeCols24, List.append_assoc, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr (Or.inl ⟨m, hm, rfl⟩)
    exact (cols _ hc).2
  · have hroot : ColTrue (κ + 6) q (bitsF 0 κ ++ bitsF (4 + m) 6, kF (K.ofLane (dLane h m))) := cols _ (by
      simp only [treeCols24, List.append_assoc, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr (Or.inr ⟨m, hm, rfl⟩))
    have he := hroot.2
    rw [stepMle_boolpt q (Nat.two_pow_pos _) (by omega), zero_add] at he
    exact kF_inj he

theorem treeProgS24_follows (sh : Lvm6.Shape) (x : Hdr)
    (hitems : treeItems24 (sh.logN + 1) = treePartT24 sh) :
    Follows (treeProgS24 sh x) (opsOf sh.levs (treePartT24 sh)) := by
  unfold treeProgS24
  split
  · rw [← hitems, ← List.append_nil (opsOf sh.levs (treeItems24 (sh.logN + 1)))]
    have hmin : 2 ≤ sh.logN + 1 := by
      rename_i hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      omega
    exact Follows.bind' (treeProg24_follows _ _ hmin) fun _ ↦ rfl
  · trivial

theorem treeProgS24_noCommit (sh : Lvm6.Shape) (x : Hdr) :
    Stmt.noCommit (treeProgS24 sh x) := by
  have hItems (κ : ℕ) : Lvm6.QK.AllS (treeItems24 κ) := by
    simp only [treeItems24, headItems24, Lvm6.QK.treeEndItems, List.append_assoc]
    exact Lvm6.QK.allS_append (by simp [Lvm6.QK.AllS, Lvm6.QK.simpleB])
      (Lvm6.QK.allS_append (Lvm6.QK.allS_rep (Lvm6.QK.allS_layer _) _)
        (Lvm6.QK.allS_append (Lvm6.QK.allS_rep (Lvm6.QK.allS_rnd _ _) _)
          (by simp [Lvm6.QK.AllS, Lvm6.QK.simpleB])))
  unfold treeProgS24
  split
  · rename_i hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    have hmin : 2 ≤ sh.logN + 1 := by omega
    apply Lvm6.QK.nc_of_follows (os := opsOf [] (treeItems24 (sh.logN + 1)))
    · rw [← List.append_nil (opsOf [] (treeItems24 (sh.logN + 1)))]
      exact Follows.bind' (treeProg24_follows [] _ hmin) fun _ ↦ rfl
    · exact Lvm6.QK.ops_nocap [] _ (hItems _)
  · intro _ _ h
    exact (show (VerifierProgram.fail : VerifierProgram Lvm6.TreeOut).NoCommit from trivial).reach_commits h

/-- The executable tree's logical program fits the existing outer tree phase statement. -/
theorem treeSpecS24 : Stmt.treeSpec treeProgS24 := by
  intro sh x
  by_cases hc : (treeShapeOK24 sh && decide (sh.M = sh.logN + 7) &&
      decide (4 ≤ sh.logN) && decide (sh.logN ≤ 28)) = true
  · simp only [treeProgS24, ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨_, hM⟩, hlo⟩, hhi⟩ := hc
    obtain ⟨P, hP⟩ : ∃ P, sh.logN = P + 4 := ⟨sh.logN - 4, by omega⟩
    have hμ : sh.M = P + 5 + 6 := by omega
    simp only [hP]
    refine doomSpec_of fun {β} _ C hst hcard stk R ↦ ?_
    refine ⟨(treeTapeSpec hst hcard stk x.h R zero_le P (by omega)).bind' fun out ↦ ?_⟩
    refine (Spec.ret (Post := fun o hist ↦ Doomed C (fun q ↦ o.Holds sh.M (stk q) ∧ R q) hist)
      (treeColsOut24 (P + 4 + 1) x.h out)).mono (fun _ hd ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    exact Doomed.mono hd.2.2.2 fun q ⟨hh, hr⟩ ↦
      ⟨treeTapeClaims_of_holds (by omega) x.h out (stk q) hd.1 hd.2.1 hd.2.2.1 (hμ ▸ hh), hr⟩
  · simp only [treeProgS24, ite_eq_right hc]
    intro C R G _ _
    exact ⟨Spec.fail⟩

end Lvm6.V.T24
