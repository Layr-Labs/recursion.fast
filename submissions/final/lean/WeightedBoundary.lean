import WeightedStartingSum

set_option autoImplicit false
namespace WeightedFamily

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.Ride
open scoped ENNReal

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- At a nonsingular transcript, agreement of both children implies the weighted
product checked at the original homogeneous point. -/
theorem split_terminal (leaf : β → ℕ → E2) (k : ℕ) (z s u : List E2) (q : β) {scale : E2}
    (hw : warp z s = some (scale,u)) {t0 t1 m V rest : E2}
    (h0 : t0 = Tree.mle (leaf q) (k + 1) (u ++ [0]))
    (h1 : t0 + t1 = Tree.mle (leaf q) (k + 1) (u ++ [0]) + Tree.mle (leaf q) (k + 1) (u ++ [1]))
    (hV : V + m * (scale * (t0*t1)) = rest) : V = rest + m * treeRound leaf k z q s := by
  have ht1 := add_left_cancel (h0 ▸ h1)
  rw [treeRound_full leaf k z s u scale q hw, ← h0, ← ht1]
  exact split_add hV.symm

def treeEndW (m : E2) (z s : List E2) (V : E2) : VerifierProgram (E2 × List E2 × E2) :=
  match warp z s with
  | none => VerifierProgram.fail
  | some (scale,u) =>
    e2Reads 2 >>= fun t ↦ e2Sample gC1 >>= fun ρ' ↦ e2Sample gC1 >>= fun σ ↦
    pure (V + m * (scale * (t.getD 0 0 * t.getD 1 0)) + σ * ((1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0),
    u ++ [ρ'], σ)

def treeLastW (m : E2) (z s : List E2) (V : E2) : VerifierProgram (E2 × List E2 × E2) :=
  match warp z s with
  | none => VerifierProgram.fail
  | some (scale,u) =>
    e2Reads 2 >>= fun t ↦ e2Sample gC1 >>= fun ρ' ↦
    pure (V + m * (scale * (t.getD 0 0 * t.getD 1 0)), u ++ [ρ'],
    (1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0)

noncomputable def treeEndWSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (m : E2) (z s : List E2)
    (V : E2) (leaf : β → ℕ → E2) (k : ℕ) (hs : s.length = k) (Rest : β → E2) (R : β → Prop)
    (he : (L₀ : ℝ≥0∞) * errG gC1 1 + T ≤ εmax) :
    Spec (treeEndW m z s V)
      (Doomed C (fun q ↦ V = Rest q + m * treeRound leaf k z q s ∧ R q))
      (fun res h ↦ res.2.1.length = k + 1 ∧
        Doomed C (fun q ↦ res.1 = Rest q + res.2.2 * Tree.mle (leaf q) (k + 1) res.2.1 ∧ R q) h) εmax 0 T := by
  have he0 : (L₀ : ℝ≥0∞) * errG gC1 1 + 0 ≤ εmax := (add_le_add le_rfl zero_le).trans he
  unfold treeEndW
  cases hw : warp z s with
  | none => exact Spec.fail
  | some value =>
   rcases value with ⟨scale,u⟩
   have hu : u.length = k := (warp_lengths hw).2.trans ((warp_lengths hw).1.symm.trans hs)

   refine (e2ReadsSpec (T := 0) hst _ zero_le 1).bind' fun t ↦ ?_
   -- the line point `ρ'`: the two end values become one claim; the split value rides in the side predicate
   refine ((joinSpec (T := 0) hst hcard (g := gC1) (by norm_num) (t.getD 0 0) (t.getD 0 0 + t.getD 1 0)
       (fun q ↦ Tree.mle (leaf q) (k + 1) (u ++ [0]))
       (fun q ↦ Tree.mle (leaf q) (k + 1) (u ++ [0]) + Tree.mle (leaf q) (k + 1) (u ++ [1]))
       (fun q ↦ V + m * (scale * (t.getD 0 0 * t.getD 1 0)) = Rest q ∧ R q) he0).mono
     (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨h0, h1, hV, hR⟩ ↦ ⟨split_terminal leaf k z s u q hw h0 h1 hV, hR⟩)
     (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρ' ↦ ?_
   -- the fresh join `σ`
   refine ((joinSpec (T := T) hst hcard (g := gC1) (by norm_num)
       (V + m * (scale * (t.getD 0 0 * t.getD 1 0))) ((1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0)
       Rest (fun q ↦ Tree.mle (leaf q) (k + 1) (u ++ [ρ'])) R he).mono
     (fun _ hd ↦ Doomed.mono hd fun q ⟨ha, hb, hR⟩ ↦ ⟨Tree.line_join (leaf q) (k + 1) u hb, ha, hR⟩)
     (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun σ ↦ ?_
   exact (Spec.ret _).mono (fun _ hd ↦ ⟨by simp [hu], hd⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

noncomputable def treeLastWSpec (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (m : E2) (z s : List E2)
    (V : E2) (leaf : β → ℕ → E2) (k : ℕ) (hs : s.length = k) (Rest : β → E2) (R : β → Prop)
    (he : (L₀ : ℝ≥0∞) * errG gC1 1 + T ≤ εmax) :
    Spec (treeLastW m z s V)
      (Doomed C (fun q ↦ V = Rest q + m * treeRound leaf k z q s ∧ R q))
      (fun res h ↦ res.2.1.length = k + 1 ∧
        Doomed C (fun q ↦ res.1 = Rest q ∧ res.2.2 = Tree.mle (leaf q) (k + 1) res.2.1 ∧ R q) h) εmax 0 T := by
  unfold treeLastW
  cases hw : warp z s with
  | none => exact Spec.fail
  | some value =>
   rcases value with ⟨scale,u⟩
   have hu : u.length = k := (warp_lengths hw).2.trans ((warp_lengths hw).1.symm.trans hs)

   refine (e2ReadsSpec (T := 0) hst _ zero_le 1).bind' fun t ↦ ?_
   refine ((joinSpec (T := T) hst hcard (g := gC1) (by norm_num) (t.getD 0 0) (t.getD 0 0 + t.getD 1 0)
       (fun q ↦ Tree.mle (leaf q) (k + 1) (u ++ [0]))
       (fun q ↦ Tree.mle (leaf q) (k + 1) (u ++ [0]) + Tree.mle (leaf q) (k + 1) (u ++ [1]))
       (fun q ↦ V + m * (scale * (t.getD 0 0 * t.getD 1 0)) = Rest q ∧ R q) he).mono
     (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨h0, h1, hV, hR⟩ ↦ ⟨split_terminal leaf k z s u q hw h0 h1 hV, hR⟩)
     (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρ' ↦ ?_
   exact (Spec.ret _).mono
     (fun _ hd ↦ ⟨by simp [hu], Doomed.mono hd fun q ⟨hV, hl, hR⟩ ↦
       ⟨Tree.line_join (leaf q) (k + 1) u hl, hV, hR⟩⟩)
     (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl

section Follow

open Lvm6 (Item Op opsOf opsOf_append)
open Lvm6.QK (FollowsQ)

variable (L : List Lvm6.V.Lev)

theorem fq_treeEndW (m : E2) (z s : List E2) (V : E2) :
    FollowsQ (fun r : E2 × List E2 × E2 ↦ r.2.1.length = z.length + 1) (treeEndW m z s V)
      (opsOf L treeEndItems) := by
  unfold treeEndW
  cases hw : warp z s with
  | none => trivial
  | some val =>
    obtain ⟨k, u⟩ := val
    unfold treeEndItems
    simp only [opsOf_append]
    exact FollowsQ.bind (Lvm6.QK.fq_e2Reads L 2) fun t _ ↦ FollowsQ.bind (Lvm6.QK.fq_e2Sample L _ 1) fun ρ' _ ↦
      (Lvm6.QK.fq_e2Sample L _ 1).bind_ret fun σ _ ↦ by simp [(warp_lengths hw).2]

theorem fq_treeLastW (m : E2) (z s : List E2) (V : E2) :
    FollowsQ (fun r : E2 × List E2 × E2 ↦ r.2.1.length = z.length + 1) (treeLastW m z s V)
      (opsOf L treeLastItems) := by
  unfold treeLastW
  cases hw : warp z s with
  | none => trivial
  | some val =>
    obtain ⟨k, u⟩ := val
    unfold treeLastItems
    simp only [opsOf_append]
    exact FollowsQ.bind (Lvm6.QK.fq_e2Reads L 2) fun t _ ↦
      (Lvm6.QK.fq_e2Sample L _ 1).bind_ret fun ρ' _ ↦ by simp [(warp_lengths hw).2]

end Follow

end WeightedFamily
