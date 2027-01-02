import FourCheckpointRounds
import SixCheckpointCaller

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Lvm.E2V Lvm6.K Finset
open Lvm.ASM (εS)
open scoped ENNReal

/-- State at the comparison point, from either end of a six-round segment. -/
noncomputable def middle (back : Bool) (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)
    (seg row : ℕ) : KeccakState :=
  let m := seg % 4
  if back then backTwo (6*m) (checkpoint h col Y (m+1) row)
  else roundsFrom (6*m) 4 (checkpoint h col Y m row)

/-- A state table on the 13 row bits and three segment bits. The top selector bit is repeated. -/
def tableState (h : ℕ) (s : ℕ → ℕ → KeccakState) (u : ℕ) :=
  s (u / 2^h) (u % 2^h)

/-- The packed lane coordinate lies above the row and segment coordinates. -/
def headWord (h : ℕ) (s : ℕ → ℕ → KeccakState) (i : ℕ) : E2 :=
  let l := i / 2^(h+3)
  if l < 25 then kF (laneWord (tableState h s (i % 2^(h+3))) l) else 0

def diffTable (h : ℕ) (f b : ℕ → ℕ → KeccakState) (i : ℕ) : E2 :=
  headWord h f i + headWord h b i

theorem word_at (h : ℕ) (s : ℕ → ℕ → KeccakState) {u : ℕ} (hu : u < 2^(h+3)) (l : ℕ) :
    headWord h s (u + 2^(h+3)*l) =
      if l < 25 then kF (laneWord (tableState h s u) l) else 0 := by
  simp only [headWord, Lvm.KG.idx_div _ hu, Lvm.KG.idx_mod _ hu]

theorem meet_of_zero (h : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)
    (hz : ZeroOnF (diffTable h (middle false h col Y) (middle true h col Y)) [] (h+3+5)) :
    MeetValid h col Y := by
  rw [zeroOnF_nil] at hz
  intro m hm x hx
  apply Vector.ext
  intro l hl
  let u := x + 2^h*m
  have hu : u < 2^(h+3) := by
    dsimp [u]; rw [pow_add]; have := Nat.two_pow_pos h; nlinarith
  have hi : u + 2^(h+3)*l < 2^(h+3+5) := by
    rw [Nat.pow_add 2 (h+3) 5]
    have bound := Nat.mul_le_mul_left (2^(h+3)) (show l+1 ≤ 32 by omega)
    rw [Nat.mul_succ] at bound
    omega
  have e := hz _ hi
  simp only [diffTable, word_at h _ hu, hl, ite_true] at e
  have he := (algebraMap K E2).injective (addF_eq_zero_iff.mp e)
  have he' := congrArg K.lane he
  simpa only [u, tableState, Lvm.KG.idx_div h hx, Lvm.KG.idx_mod h hx, middle,
    Nat.mod_eq_of_lt hm, Bool.false_eq_true, ite_false, ite_true, laneWord,
    Lvm.KG.lane_ofLane', lane_eq _ hl] using he'

theorem fold_append (d : ℕ → E2) (a b : List E2) (v : ℕ) :
    foldTF (foldTF d a) b v = foldTF d (a ++ b) v := by
  unfold foldTF
  simp only [List.length_append]
  rw [col_splitF rfl (fun n ↦ d (n + 2^(a.length+b.length)*v))]
  simp only [pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Word folding with a five-bit lane selector equals the layer's weighted bit sum. -/
theorem word_fold (h : ℕ) (s : ℕ → ℕ → KeccakState) (a lane : List E2)
    (ha : a.length = h+3) (hl : lane.length = 5) :
    foldTF (headWord h s) (a ++ lane) 0 =
      Six.claimSumB (fun m x ↦ sbit (s m x)) h a (firstWeightsF lane) := by
  unfold foldTF
  simp only [List.length_append, Nat.mul_zero, Nat.add_zero]
  rw [ha, col_splitF ha, hl]
  simp only [mul_sum]
  rw [sum_comm]
  unfold Six.claimSumB
  apply sum_congr rfl
  intro u hu
  rw [sum_firstWeightsK hl, mul_sum]
  have uw := mem_range.mp hu
  simp only [word_at h s uw]
  rw [show (2:ℕ)^5 = 25+7 by decide, sum_range_add]
  have ztail (v : ℕ) : ¬25+v < 25 := by omega
  simp only [ztail, ite_false, mul_zero, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro l hl'
  simp only [mem_range.mp hl', ite_true, tableState]
  ring

/-- No scalar is sent for the initial sum of the forward and backward states. -/
theorem starter_eq (h : ℕ) (f b : ℕ → ℕ → KeccakState) (row seg lane : List E2)
    (hr : row.length = h) (hs : seg.length = 3) (hl : lane.length = 5) :
    foldTF (foldTF (diffTable h f b) row) (seg ++ lane) 0 =
      Six.claimSumB (fun m x ↦ sbit (f m x)) h (row ++ seg) (firstWeightsF lane) +
      Six.claimSumB (fun m x ↦ sbit (b m x)) h (row ++ seg) (firstWeightsF lane) := by
  rw [fold_append, ← List.append_assoc]
  have split (p : List E2) : foldTF (diffTable h f b) p 0 =
      foldTF (headWord h f) p 0 + foldTF (headWord h b) p 0 := by
    simp [foldTF, diffTable, mul_add, sum_add_distrib]
  rw [split, word_fold h f _ _ (by simp [hr,hs]) hl, word_fold h b _ _ (by simp [hr,hs]) hl]

/-- The two groups sample the same coordinates used by the layer reductions. -/
def head : VerifierProgram (List E2 × List E2) := do
  let r ← e2Samples gC1 13
  let sl ← gPoint Six.gSegB 7
  pure (r, sl)

open Classical in
noncomputable def headSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (R : β → Prop)
    (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) :
    Spec head (Doomed C (fun q ↦ Lvm.KG.OutRel 13 25 (col q) (Y q) ∧ R q))
      (fun p hist ↦ p.1.length = 13 ∧ p.2.length = 8 ∧
        Doomed C (fun q ↦ foldTF (foldTF
          (diffTable 13 (middle false 13 (col q) (Y q)) (middle true 13 (col q) (Y q))) p.1) p.2 0 = 0 ∧ R q) hist)
      εS 0 0 := by
  let d := fun q ↦ diffTable 13 (middle false 13 (col q) (Y q)) (middle true 13 (col q) (Y q))
  unfold head
  refine ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by decide)
    d R (n := 13+3+5) (m := 12) (by decide) errG_c1).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz, hr⟩ ↦
      ⟨meet_out (meet_of_zero 13 (col q) (Y q) hz), hr⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun r ↦ ?_
  by_cases hr : r.length = 13
  swap
  · exact Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl
  let dr := fun q ↦ foldTF (d q) r
  refine ((gPointSpec (T := 0) hst hcard (g := Six.gSegB) (by decide) 7 (ZeroAliveF dr R 8) (errG 0 1)
    (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by decide) dr R 8 acc q hq)
    εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨_, hz, hR⟩ ↦ ⟨by
      intro v hv
      apply (zeroOnF_nil _ _).mp hz
      simpa [hr] using hv, hR⟩)
    (fun _ _ v ↦ v) le_rfl le_rfl le_rfl).bind' fun sl ↦ ?_
  exact (Spec.ret _).mono (fun _ hd ↦
    ⟨hr, hd.1, Doomed.mono hd.2 fun q ⟨hv, hR⟩ ↦ ⟨hd.1.le, by
      intro v hvb
      have : v = 0 := by simpa [hd.1] using hvb
      simpa only [this] using hv, hR⟩⟩) (fun _ _ v ↦ v) le_rfl le_rfl le_rfl

end Lvm6.KBB.Four
