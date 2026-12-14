-- New for P17F (LEAN stream, W): the candidate seam at the final shape `P17H` (twin of `Lvm6WhirOpen` and
-- `Lvm6WhirIface`): the level-0 ball of `ladG` (heights `2^22`, agreement `1,060,192`, `L₀ = 136`), the seam
-- `IDG`, the two-shape seam `I6U`, and `openSpec6_U` for the two-shape opening `whirAtU`.
import Lvm6WhirIface
import Lvm6UnionDefs

/-!
# The seam at `P17H`

* `ballDG h`: the decoded tuples of degree `≤ 2^18 + 5` agreeing with the first commitment's height-22 word on
  `≥ 1,060,192` columns. **`hholdDG`**, **`openSpecDG`**: the opening `whirPG` in S's `stackedSpec` form.
* `candsDG`, `pinnedDG`, `ballDG_card` (`≤ 136`); **`IDG : OpeningIface`**.
* **`I6U sh`**: `ID` on `P17`'s opening constants, `IDG` on `P17H`'s, empty elsewhere; **`openSpec6_U`**.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

/-! ## The ball and the opening -/

/-- **The level-0 ball at `P17H`** of a history. -/
def ballDG (h : List Ev) : Set Stack :=
  {q | q ∈ ball ladG decD (1060198 - 6) h}

/-- The word of commitment `0` at height 22 reads `K` values. -/
theorem wordE_im22 (cs : List (ℕ × ℕ × Word)) (u : Fin (0 + 6) → Bool) (p : Fin (2 ^ 22)) :
    (wordE true 0 (0 + 6) 22 cs u p).im = 0 := by
  unfold wordE
  split
  · simp only [laneVal, ite_true]
    split_ifs <;> simp [QuadraticAlgebra.algebraMap_im]
  · rfl

/-- A `P17H` ball tuple's lanes have `K` coefficients. -/
theorem lane_lifts22 (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 18 - 1 + 6) U)
    (hag : 1060198 - 6 ≤ (agree (domE 22 (by norm_num)) U (wordE true 0 (0 + 6) 22 cs)).card)
    (u : Fin (0 + 6) → Bool) : U u ∈ Polynomial.lifts (algebraMap K E2) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p : Fin (2 ^ 22) ↦ K.ofBits p) (fun p q hpq ↦ ?_)
    (agree (domE 22 (by norm_num)) U (wordE true 0 (0 + 6) 22 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx ↦ ?_) j
  · have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (by norm_num)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (by norm_num)
    exact Fin.ext (ofBits_injOn hp hq hpq)
  · rw [mem_agree] at hx
    have := hx u
    rw [show domE 22 (by norm_num) x = algebraMap K E2 (K.ofBits x) from rfl] at this
    rw [this, wordE_im22]

/-- On the `P17H` ball, the decoding is exact. -/
theorem algebraMap_re_lowMsgF22 (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 18 - 1 + 6) U)
    (hag : 1060198 - 6 ≤ (agree (domE 22 (by norm_num)) U (wordE true 0 (0 + 6) 22 cs)).card)
    (u : Fin (0 + 6) → Bool) (c : Fin 18 → Bool) :
    algebraMap K E2 (lowMsgF 18 (U u) c).re = lowMsgF 18 (U u) c := by
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp (lane_lifts22 cs U hU hag u)
  rw [← hQ, lowMsgF_map (by norm_num)]
  rfl

/-- **On the `P17H` ball the weight `w₀ cl` is the claim.** -/
theorem hholdDG (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 18 - 1 + 6) U)
    (hag : 1060198 - 6 ≤ (agree (domE 22 (by norm_num)) U (wordE true 0 (0 + 6) 22 cs)).card)
    (hW : WtE.den (w₀ cl) U = cl.2) : cl.Holds 24 (decD U) := by
  unfold StackClaim6.Holds
  rw [← hW, den_w₀, ← idxD.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen : (bl u).length = 6 := by simp [bl]
  rw [boolPt_idxD, decD_idxD, algebraMap_re_lowMsgF22 cs U hU hag u c,
    List.drop_left' hlen, List.take_left' hlen]

/-- **The final shape's opening in S's `stackedSpec` form** (`I.ball := ballDG`). -/
theorem openSpecDG (cl : StackClaim6) (hma : MA 24 (w₀ cl).2) :
    Nonempty (Spec (whirPG cl)
      (fun h ↦ (commits h).length = 1 ∧ Doomed ballDG (fun q ↦ cl.Holds 24 q) h)
      (fun b _ ↦ b = false) Lvm6.εI 0 0) :=
  openSpecL ladG (1060198 - 6) ladG_ok decD (fun q ↦ cl.Holds 24 q) (w₀ cl) cl.2 ⟨rfl, hma⟩
    fun cs U hU hag hW ↦ hholdDG cl cs U hU hag hW

/-! ## The seam -/

/-- The `P17H` ball depends only on the first commitment. -/
theorem ballDG_append {h : List Ev} (hc : commits h ≠ []) (l : List Ev) :
    ballDG (h ++ l) = ballDG h := by
  have hw : wordE true 0 (0 + 6) 22 (commits (h ++ l)) = wordE true 0 (0 + 6) 22 (commits h) := by
    funext u p
    rw [commits_app]
    simp only [wordE]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  show ball ladG decD _ (h ++ l) = ball ladG decD _ h
  unfold ball
  simp only [ladG_word, hw]

/-- **The candidates at `P17H`**: ball members satisfying claim 0 of the history. -/
def candsDG (h : List Ev) : Set Stack := {q | q ∈ ballDG h ∧ (claim0 h).Holds 24 q}

/-- **The pin at `P17H`**: the OOD answer is in the history and at most one candidate. -/
def pinnedDG (h : List Ev) : Prop := HasOod h ∧ (candsDG h).Subsingleton

/-- The `P17H` candidates are fixed once the OOD answer is in. -/
theorem candsDG_append {h : List Ev} (hp : HasOod h) (l : List Ev) : candsDG (h ++ l) = candsDG h := by
  unfold candsDG
  rw [ballDG_append hp.1, claim0_append hp]

/-- The `P17H` ball as the decoded Johnson list. -/
theorem ballDG_eq (h : List Ev) : ballDG h = decD '' ↑(tupleList (domE 22 (by norm_num))
    (wordE true 0 (0 + 6) 22 (commits h)) (1060198 - 6) (2 ^ 18 - 1 + 6)) := by
  show ball ladG decD _ h = _
  unfold ball
  congr 1
  ext U
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_tupleList]
  rfl

/-- **The list bound** `L₀ = 136`. -/
theorem ballDG_card (h : List Ev) : (ballDG h).Finite ∧ (ballDG h).ncard ≤ 136 := by
  rw [ballDG_eq]
  refine ⟨Set.Finite.image _ (Finset.finite_toSet _), (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

/-- **The candidate seam at `P17H`.** -/
noncomputable def IDG : OpeningIface where
  cands := candsDG
  pinned := pinnedDG
  pinned_append h l hp := ⟨hp.1.append l, by rw [candsDG_append hp.1]; exact hp.2⟩
  pinned_sub _ hp := hp.2
  ball := ballDG
  L₀ := 136
  ball_card h _ := ballDG_card h
  ball_append h l hp := ballDG_append hp.1.1 l
  cands_append h l hp := candsDG_append hp.1 l
  cands_sub _ _ hq := hq.1

/-- **The two-shape seam**: `ID` on `P17`'s opening constants, `IDG` on `P17H`'s, empty elsewhere. -/
noncomputable def I6U (sh : Shape) : OpeningIface :=
  if openKey sh = true then ID else if openKeyG sh = true then IDG else Itriv

/-- `I6U` on `P17`'s opening constants. -/
theorem I6U_key {sh : Shape} (hk : openKey sh = true) : I6U sh = ID := if_pos hk

/-- `I6U` on `P17H`'s opening constants. -/
theorem I6U_keyG {sh : Shape} (hk : ¬ openKey sh = true) (hg : openKeyG sh = true) : I6U sh = IDG := by
  rw [I6U, if_neg hk, if_pos hg]

/-- `I6U` elsewhere. -/
theorem I6U_triv {sh : Shape} (hk : ¬ openKey sh = true) (hg : ¬ openKeyG sh = true) : I6U sh = Itriv := by
  rw [I6U, if_neg hk, if_neg hg]

/-- A shape with `P17H`'s opening constants has `M = 24`. -/
theorem openKeyG_M {sh : Shape} (hg : openKeyG sh = true) : sh.M = 24 := by
  rw [(openKeyAt_iff.mp hg).1]
  rfl

/-- A shape with `P17H`'s opening constants has `L₀ = 136`. -/
theorem openKeyG_L₀ {sh : Shape} (hg : openKeyG sh = true) : sh.L₀ = 136 := by
  rw [(openKeyAt_iff.mp hg).2.2.2.2.2.2]
  rfl

/-- **The list bound of the two-shape seam** (`PhaseSpecs.listL` for `I6U`). -/
theorem listL_I6U : ∀ sh, (I6U sh).L₀ ≤ sh.L₀ := fun sh => by
  by_cases hk : openKey sh = true
  · rw [I6U_key hk]
    simp only [openKey, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.2.ge
  · by_cases hg : openKeyG sh = true
    · rw [I6U_keyG hk hg, openKeyG_L₀ hg]
      exact le_rfl
    · rw [I6U_triv hk hg]
      exact Nat.zero_le _

/-- **T3 `openSpec6` for the two-shape opening**: `whirAtU` meets `stackedSpec` with the seam `I6U`. -/
theorem openSpec6_U : Stmt.openSpec6 I6U whirAtU := by
  intro sh cl hcl
  by_cases hk : openKey sh = true
  · have h6 := openSpec6_W1 sh
    rw [show I6 sh = ID from if_pos hk] at h6
    rw [I6U_key hk, whirAtU_key hk]
    exact h6 cl hcl
  · by_cases hg : openKeyG sh = true
    · have e : whirAtU sh cl = whirPG cl := by
        simp only [whirAtU, hk, hg, if_true, Bool.false_eq_true, if_false]
      rw [I6U_keyG hk hg, e]
      rw [openKeyG_M hg] at hcl ⊢
      exact openSpecDG cl (MA_w₀ cl hcl)
    · have e : whirAtU sh cl = .fail := by
        simp only [whirAtU, hk, hg, Bool.false_eq_true, if_false]
      rw [e]
      exact ⟨Spec.fail⟩

end Lvm6.Whir
