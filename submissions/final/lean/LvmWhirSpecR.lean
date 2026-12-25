import LvmWhirPathR
import LvmWhirFolds
import LvmWhirSpec
import LvmWhirProgJ
import LvmWhirLevelFinal
import LvmWhirMidJ
import LvmWhirParamsJ

section
-- LvmWhirMidR
section
-- LvmWhirFoldsR
-- New for lvm2 (WP JB-L, J2): the fold rounds, the end of the final level's fold rounds, the root and the batching
-- step with the relativised doom `ViolR` (twins of `LvmWhirFolds`, `LvmWhirLevelFinal.resC_of_afterFold`,
-- `LvmWhirStart.levelPre_zero` and `LvmWhirSpec.card_batch_bad_le`).
/-
  LeanVM.Protocol.Whir.Sound (lvm2: the fold rounds with the relativised doom)
-/


/-!
# The fold rounds, relativised

The twins of `FoldInv`, `FoldMid`, `foldRoundsSpec` (`LvmWhirFolds`) and `LevelPre`, `AfterFold`
(`LvmWhirDefs`, `LvmWhirLevelMid`) with the doom `ViolR P Gd s.folds …` (every member of the list
that is on no path of a good candidate violates the running claim) in place of `Viol`. The fold
step's count is `card_foldStep_bad_le`'s (`card_foldStep_bad_le_R`), so the escape is `eFold P ℓ`
as before.

* `goodRes_or_resC`: after the final level's fold rounds, **every residual of the right length is
  good (`GoodRes`) or in the residual's doom (`ResC`)**: if its encoding is in the folded word's
  list, it is tracked (and violates the claim) or on the path of a good candidate.
* `WhirPreR`, `StackedPreR`: the root's relation, only the candidates that are not good violate
  the claim(s); `levelPre_zeroR`: the starting doom `LevelPreR` for the good root set `gdRoot`
  (a root member is a candidate's encoding, on that candidate's path only).
* `card_batch_bad_le_R`: the batching step counts the non-good candidates only.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd VerifierProgram Finset

section

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (ℓ pre : ℕ) (Gd : Set (Column μ))

/-- **The fold invariant, relativised**, after the challenges `lf` of level `i`. -/
def FoldInvR (s : WhirStateT) (lf : List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  s.folds.length = pre + lf.length ∧ lf.length ≤ ℓ ∧ P.κ + pre + ℓ = μ ∧ GluedOK μ s ∧
    QuadOK s.quad s.target ∧
    ViolR P Gd s.folds (rowsOf (ℓ - lf.length) (foldsN lf (laneO i cs P.n))) (runW w ℓ₀ s) s.target

/-- The relativised doom right after a fold challenge, before the next round polynomial. -/
def FoldMidR (s : WhirStateT) (lf : List E) (c : E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  s.folds.length = pre + lf.length ∧ lf.length < ℓ ∧ P.κ + pre + ℓ = μ ∧ GluedOK μ s ∧
    ViolR P Gd (s.folds ++ [c])
      (rowsOf (ℓ - (lf.length + 1)) (foldsN (lf ++ [c]) (laneO i cs P.n)))
      (fun r ↦ runW w ℓ₀ s (c :: r)) (polyEval s.quad c)

/-- **The relativised doom at the start of level `i`** and the commitments' shape. -/
def LevelPreR (s : WhirStateT) (cs : List (ℕ × ℕ × Word)) : Prop :=
  FoldInvR μ ℓ₀ w i P ℓ pre Gd s [] cs ∧ ShapeOK i P ℓ cs

/-- After the fold rounds: the relativised invariant with all `ℓ` challenges. -/
def AfterFoldR (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  (FoldInvR μ ℓ₀ w i P ℓ pre Gd r.1 r.2 cs ∧ ShapeOK i P ℓ cs) ∧ r.2.length = ℓ

variable {μ ℓ₀ w i P ℓ pre Gd}

open Classical in
/-- One round's escape: at most `2·listMax + 2^(ℓ−1)·mcaMax` challenges break the invariant. -/
theorem card_foldBad_le_eFoldR (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) (s : WhirStateT)
    (lf : List E) (hlf : lf.length < ℓ) (cs : List (ℕ × ℕ × Word))
    (hI : FoldInvR μ ℓ₀ w i P ℓ pre Gd s lf cs) :
    (univ.filter fun c ↦ ¬ FoldMidR μ ℓ₀ w i P ℓ pre Gd s lf c cs).card ≤
      2 * P.listMax + 2 ^ (ℓ - 1) * P.mcaMax := by
  obtain ⟨hlen, -, hκ, hg, ⟨c₀, c₁, c₂, hq, hσ⟩, hviol⟩ := hI
  set m := ℓ - (lf.length + 1) with hm
  have hm1 : ℓ - lf.length = m + 1 := by (clear * - hlf hlen; omega)
  have hma : IsMultiaffine (m + 1 + P.κ) (runW w ℓ₀ s) := by
    have := isMultiaffine_runW hw hℓ₀ s (by (clear * - hlf hlen hκ; omega)) hg
    rwa [show μ - s.folds.length = m + 1 + P.κ by (clear * - hlf hlen hκ hm1; omega)] at this
  rw [hm1] at hviol
  rw [hq] at hσ
  have hstep := card_foldStep_bad_le_R P Gd s.folds (runW w ℓ₀ s) hma
    (foldsN lf (laneO i cs P.n)) s.target c₀ c₁ c₂ hσ hviol
  refine (Finset.card_le_card fun c hc ↦ ?_).trans (hstep.trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, FoldMidR, not_and] at hc ⊢
    intro hv
    refine hc hlen hlf hκ hg ?_
    rw [hq]
    rwa [foldsN, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
      (by (clear * - hlf hlen hm1; omega)))) _

open Classical in
/-- The escape count as the calculus averages it. -/
theorem avg_foldBad_leR (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) (s : WhirStateT)
    (lf : List E) (hlf : lf.length < ℓ) (cs : List (ℕ × ℕ × Word))
    (hI : FoldInvR μ ℓ₀ w i P ℓ pre Gd s lf cs) :
    (Fintype.card E : ENNReal)⁻¹ *
      ((univ.filter fun c ↦ ¬ FoldMidR μ ℓ₀ w i P ℓ pre Gd s lf c cs).card : ENNReal) ≤
        eFold P ℓ := by
  rw [eFold, ENNReal.div_eq_inv_mul]
  gcongr
  exact_mod_cast card_foldBad_le_eFoldR hw hℓ₀ s lf hlf cs hI

/-- After the round polynomial: the relativised invariant with one more challenge. -/
theorem foldInvR_step (s : WhirStateT) (lf : List E) (c : E) (cs : List (ℕ × ℕ × Word))
    (quad : List E) (hmid : FoldMidR μ ℓ₀ w i P ℓ pre Gd s lf c cs)
    (hq : QuadOK quad (polyEval s.quad c)) :
    FoldInvR μ ℓ₀ w i P ℓ pre Gd
      { s with target := polyEval s.quad c, quad := quad, folds := s.folds ++ [c] }
      (lf ++ [c]) cs := by
  obtain ⟨hlen, hlf, hκ, hg, hviol⟩ := hmid
  refine ⟨by simp [hlen]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), by simp; (clear * - hlf; omega), hκ, fun g hgm ↦ ?_, hq, ?_⟩
  · obtain ⟨h1, h2⟩ := hg g hgm
    exact ⟨by simp; (clear * - hlen hκ h1; omega), h2⟩
  · have hfun := funext (runW_fold w ℓ₀ s c (polyEval s.quad c) quad
      fun g hgm ↦ (hg g hgm).1)
    rw [hfun, List.length_append, List.length_singleton]
    exact hviol

variable (μ ℓ₀ w i P ℓ pre Gd)

/-- **The fold rounds' specification, relativised** (`foldRoundsSpec` with `FoldInvR`). -/
noncomputable def foldRoundsSpecR {εmax : ENNReal}
    (V : List (ℕ × ℕ × Word) → List (ℕ × ℕ × Word)) (X : CInv) (hw : IsMultiaffine μ w)
    (hℓ₀ : ℓ₀ ≤ μ) (hε : eFold P ℓ ≤ εmax) :
    (n : ℕ) → (s : WhirStateT) → (lf : List E) →
      Spec (foldRoundsT n s lf)
        (fun h ↦ (FoldInvR μ ℓ₀ w i P ℓ pre Gd s lf (V (commits h)) ∧ X (commits h)) ∧
          lf.length + n = ℓ)
        (fun r h ↦ (FoldInvR μ ℓ₀ w i P ℓ pre Gd r.1 r.2 (V (commits h)) ∧ X (commits h)) ∧
          r.2.length = ℓ)
        εmax (eFold P ℓ) 0
  | 0, s, lf => (Spec.ret (s, lf)).mono (fun _ h ↦ ⟨h.1, by simpa using h.2⟩)
      (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  | n + 1, s, lf =>
    ((Spec.sampleE (Pre := fun h ↦ (FoldInvR μ ℓ₀ w i P ℓ pre Gd s lf (V (commits h)) ∧
          X (commits h)) ∧ lf.length + (n + 1) = ℓ)
        (Post := fun c h ↦ (FoldMidR μ ℓ₀ w i P ℓ pre Gd s lf c (V (commits h)) ∧
          X (commits h)) ∧ lf.length + (n + 1) = ℓ) (εmax := εmax) (T := 0) (eFold P ℓ)
        fun h₀ hp ↦ by
        refine le_trans ?_ (avg_foldBad_leR hw hℓ₀ s lf (by omega) (V (commits h₀)) hp.1.1)
        gcongr with c
        intro hm
        simp only [commits_sample]
        exact ⟨⟨hm, hp.1.2⟩, hp.2⟩).bind' fun c ↦
      (roundPolyInv (fun cs ↦ (FoldMidR μ ℓ₀ w i P ℓ pre Gd s lf c (V cs) ∧ X cs) ∧
          lf.length + (n + 1) = ℓ) (polyEval s.quad c) (T := eFold P ℓ) hε).bind' fun quad ↦
        (foldRoundsSpecR V X hw hℓ₀ hε n
          { s with target := polyEval s.quad c, quad := quad, folds := s.folds ++ [c] }
          (lf ++ [c])).mono
          (fun h hp ↦ ⟨⟨foldInvR_step s lf c (V (commits h)) quad hp.2.1.1 hp.1, hp.2.1.2⟩, by
            simp; omega⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

variable {μ ℓ₀ w i P ℓ pre Gd}

/-- **The end of the final level's fold rounds**: every residual of the right length is good
(its encoding is in the folded word's list and it is the path of a good candidate) or in the
residual's doom `ResC`. -/
theorem goodRes_or_resC {r : WhirStateT × List E} {res : List E} {cs : List (ℕ × ℕ × Word)}
    (h : AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs)
    (hres : res.length = 2 ^ (μ - r.1.folds.length)) :
    GoodRes P i Gd r res cs ∨ ResC μ ℓ₀ w i P ℓ pre r res cs := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, hviol⟩, hsh⟩, hlf⟩ := h
  rw [hlf, Nat.sub_self, rowsOf_zero] at hviol
  by_cases hmem : (fun _ : Fin 0 → Bool ↦ enc P.κ P.R (resMsg res)) ∈
      iList P.code P.thr (fun _ : Fin 0 → Bool ↦ foldedW i P r cs)
  · by_cases htr : Tracked Gd r.1.folds
        (decode P (fun _ : Fin 0 → Bool ↦ enc P.κ P.R (resMsg res)))
    · -- Tracked: it violates the running claim.
      refine Or.inr ⟨⟨hres, ⟨h1, h2, h3, h4, h5⟩, hsh, hlf⟩, Or.inl ?_⟩
      have := hviol _ hmem htr
      rwa [decode_enc P (fun _ ↦ resMsg res), claimSum_zero] at this
    · -- On the path of a good candidate.
      refine Or.inl ⟨hmem, ?_⟩
      simp only [Tracked, not_forall, not_not] at htr
      obtain ⟨q, hq, hp⟩ := htr
      rw [decode_enc P (fun _ ↦ resMsg res)] at hp
      exact ⟨q, hq, fun x ↦ by simpa using hp Fin.elim0 x⟩
  · exact Or.inr ⟨⟨hres, ⟨h1, h2, h3, h4, h5⟩, hsh, hlf⟩, Or.inr hmem⟩

end

/-! ## The root -/

/-- **The root's relation, relativised**: the shape of `WhirPreUd`, and every candidate of the
root's word that is not good violates the claim `(w, t)`. -/
def WhirPreR (cfg : UdConfig) (P₀ : LevelCode) (Good : Column cfg.μ → Prop) (w : List E → E)
    (t : E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  cfg.c₀ < cfg.n₀ ∧ cs.length = cfg.n₀ ∧
    (∃ W, cs[cfg.c₀]? = some (P₀.κ + P₀.R, 2 ^ laneBits, W) ∧ WellShaped (2 ^ laneBits) W) ∧
    ∀ q ∈ Candidates cfg.μ P₀.R P₀.thr (wordOf cs cfg.c₀), ¬ Good q →
      ¬ StackClaim.Holds cfg.μ (w, t) q

/-- **The stacked opening's relation, relativised**: the shape of `StackedPreUd`, and every
candidate of the root's word that is not good violates one of the claims. -/
def StackedPreR (cfg : UdConfig) (P₀ : LevelCode) (Good : Column cfg.μ → Prop)
    (claims : List StackClaim) (cs : List (ℕ × ℕ × Word)) : Prop :=
  cfg.c₀ < cfg.n₀ ∧ cs.length = cfg.n₀ ∧
    (∃ W, cs[cfg.c₀]? = some (P₀.κ + P₀.R, 2 ^ laneBits, W) ∧ WellShaped (2 ^ laneBits) W) ∧
    ∀ q ∈ Candidates cfg.μ P₀.R P₀.thr (wordOf cs cfg.c₀), ¬ Good q →
      ∃ c ∈ claims, ¬ StackClaim.Holds cfg.μ c q

/-- **The starting doom, relativised**: from `WhirPreR` and the first round polynomial,
`LevelPreR` of level `0` on the opening's view for the good root set (a member of the root's list
is the encoding of a candidate, on no path but its own). -/
theorem levelPre_zeroR {cfg : UdConfig} (P₀ : LevelCode) (hκ : P₀.κ = cfg.μ - laneBits)
    (hμ : laneBits ≤ cfg.μ) (Good : Column cfg.μ → Prop) (w : List E → E) (t : E)
    (quad : List E) (cs : List (ℕ × ℕ × Word)) (hpre : WhirPreR cfg P₀ Good w t cs)
    (hq : QuadOK quad t) :
    LevelPreR cfg.μ laneBits w 0 P₀ laneBits 0 (gdRoot P₀ Good (viewC cfg.c₀ cfg.n₀ cs))
      ⟨t, quad, [], []⟩ (viewC cfg.c₀ cfg.n₀ cs) := by
  obtain ⟨hc, hlen, hW, hcand⟩ := hpre
  obtain ⟨hsh, hwo⟩ := shapeOK_viewC_start hc hlen hW
  refine ⟨⟨by simp, by simp, by (clear * - hκ hμ; omega), by simp [GluedOK], hq, ?_⟩, hsh⟩
  rw [← hwo] at hcand
  generalize viewC cfg.c₀ cfg.n₀ cs = cs' at hcand ⊢
  rcases P₀ with ⟨κ, R', h64, hκ1, hR1, thr, lM, mM, facts⟩
  simp only at hκ
  subst hκ
  intro V hV htr
  simp only [List.length_nil, Nat.sub_zero, foldsN, List.foldl_nil] at hV
  have hV' : V ∈ iList (rsCode (domain (cfg.μ - laneBits) R' h64) (2 ^ (cfg.μ - laneBits)))
      (LevelCode.thr ⟨cfg.μ - laneBits, R', h64, hκ1, hR1, thr, lM, mM, facts⟩)
      (rowsOf laneBits (laneO 0 cs' (2 ^ (cfg.μ - laneBits + R')))) := hV
  rw [rowsOf_laneO_zero, mem_iList_comp _ _ (bitsEquiv laneBits)] at hV'
  clear hV
  have hV := hV'
  simp only [Equiv.apply_symm_apply] at hV
  obtain ⟨q, hqc, hVq⟩ := exists_candidate_of_mem_iList hμ h64
    (LevelCode.two_pow_le_thr ⟨cfg.μ - laneBits, R', h64, hκ1, hR1, thr, lM, mM, facts⟩) hV
  have hVe : V = fun u ↦ enc (cfg.μ - laneBits) R' (blockOf q (bitsEquiv laneBits u)) := by
    funext u
    have := congrFun hVq (bitsEquiv laneBits u)
    simpa [encStack] using this
  have hdec : decode ⟨cfg.μ - laneBits, R', h64, hκ1, hR1, thr, lM, mM, facts⟩ V =
      fun u ↦ blockOf q (bitsEquiv laneBits u) := by
    rw [hVe]
    exact decode_enc ⟨cfg.μ - laneBits, R', h64, hκ1, hR1, thr, lM, mM, facts⟩ _
  have hrun : runW w laneBits ⟨t, quad, [], []⟩ = fun r ↦ w (rotL laneBits r) := by
    funext r
    simp [runW]
  -- The member is `q`'s encoding, on `q`'s path only: `q` is not good.
  have hgood : ¬ Good q := fun hg ↦ htr q ⟨hqc, hg⟩ (by
    rw [hdec]
    exact (pathAt_rootMsg_iff hμ q q).mpr rfl)
  rw [hdec, hrun, claimSum_encStack hμ]
  exact hcand q hqc hgood

open Classical in
/-- **The batching step, relativised**: at most `(J − 1)·listMax₀` challenges `ρ` let a candidate
that is not good satisfy the batched claim when every such candidate violates one of the claims. -/
theorem card_batch_bad_le_R {μ R : ℕ} (P₀ : LevelCode) (hκ : P₀.κ = μ - laneBits)
    (hR : P₀.R = R) (hμ : laneBits ≤ μ) (Good : Column μ → Prop) (claims : List StackClaim)
    (W₀ : Word)
    (hviol : ∀ q ∈ Candidates μ R P₀.thr W₀, ¬ Good q → ∃ c ∈ claims, ¬ StackClaim.Holds μ c q) :
    (univ.filter fun ρ : E ↦ ∃ q ∈ Candidates μ R P₀.thr W₀, ¬ Good q ∧
        StackClaim.Holds μ (fun point ↦ dot (powers ρ claims.length)
          (claims.map fun c ↦ c.1 point), dot (powers ρ claims.length) (claims.map (·.2))) q).card ≤
      P₀.listMax * (claims.length - 1) := by
  rcases P₀ with ⟨κ, R', h64, hκ1, hR1, thr, lM, mM, facts⟩
  simp only at hκ hR
  subst hκ hR
  set P₀ : LevelCode := ⟨μ - laneBits, R', h64, hκ1, hR1, thr, lM, mM, facts⟩
  set L := iList (rsCode (domain (μ - laneBits) R' h64) (2 ^ (μ - laneBits))) P₀.thr
    (laneWord μ R' W₀)
  -- The discrepancy of a candidate.
  let d : Column μ → Fin claims.length → E := fun q k ↦
    (∑ j : Fin (2 ^ μ), claims[k].1 (boolPoint μ j) * ofK (q.values.getD j 0)) - claims[k].2
  have hhold : ∀ ρ q, StackClaim.Holds μ (fun point ↦ dot (powers ρ claims.length)
      (claims.map fun c ↦ c.1 point), dot (powers ρ claims.length) (claims.map (·.2))) q ↔
      ∑ k : Fin claims.length, d q k * ρ ^ (k : ℕ) = 0 := by
    intro ρ q
    simp only [StackClaim.Holds, dot_powers_map]
    exact batch_iff (fun k j ↦ claims[k].1 (boolPoint μ j)) (fun j ↦ ofK (q.values.getD j 0))
      (fun k ↦ claims[k].2) ρ
  refine (Finset.card_le_card fun ρ hρ ↦ ?_).trans ((card_filter_exists_le L (fun
      (V : Fin (2 ^ laneBits) → Fin (2 ^ (μ - laneBits + R')) → E) (ρ : E) ↦
      ∃ q ∈ Candidates μ R' P₀.thr W₀, ¬ Good q ∧ encStack μ R' q = V ∧
        ∑ k : Fin claims.length, d q k * ρ ^ (k : ℕ) = 0) (N := claims.length - 1)
      fun V _ ↦ ?_).trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    obtain ⟨q, hq, hng, hh⟩ := hρ
    exact ⟨encStack μ R' q, mem_iList_of_candidate h64 hq, q, hq, hng, rfl, (hhold ρ q).mp hh⟩
  · by_cases hex : ∃ q ∈ Candidates μ R' P₀.thr W₀, ¬ Good q ∧ encStack μ R' q = V
    · obtain ⟨q₀, hq₀, hng₀, rfl⟩ := hex
      obtain ⟨c, hc, hnot⟩ := hviol q₀ hq₀ hng₀
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have hd : ∃ k, d q₀ k ≠ 0 := ⟨⟨k, hk⟩, by
        simp only [d, sub_ne_zero]
        exact hnot⟩
      refine (Finset.card_le_card fun ρ hρ ↦ ?_).trans (card_powerBatch_eq_zero_le (d q₀) hd)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      obtain ⟨q, -, -, hqV, hz⟩ := hρ
      rwa [encStack_injective hμ h64 hqV] at hz
    · refine le_trans (Finset.card_le_card (t := ∅) fun ρ hρ ↦ ?_) (by simp)
      rw [Finset.mem_filter] at hρ
      obtain ⟨q, hq, hng, hqV, -⟩ := hρ.2
      exact absurd ⟨q, hq, hng, hqV⟩ hex
  · exact Nat.mul_le_mul_right _ (P₀.card_iList_le _)

end LeanVM.Protocol.Whir.Sound

end

section
-- LvmWhirPrefixJ
-- New for lvm2 (WP JB-L, J2): `whirLevelsJ` (LvmWhirProgJ) split at the final level's residual, as `LvmCertSRes`
-- splits `C_rec`'s unique-decoding opening there. No upstream template.
/-
  LeanVM.Protocol.Whir.Sound (lvm2: the WHIR opening with OOD samples, cut at the residual)
-/


/-!
# The opening up to the residual

The relativised doom (`LvmWhirPathR`) ends at the final level's residual: an accepting run either
ends in a fold of a good candidate (`GoodRes`) or is in the residual's doom (`ResC`), from which the
final level's queries reject. This module cuts the program there.

* `whirPrefixJ logN per c₀ n₀ g i levels s`: `whirLevelsJ` up to and including the final level's
  residual read, returning the final level's fold state `r` and the residual `res`. A level with a
  next one is `whirLevelsJ`'s, recursing into `whirPrefixJ`; the final level is its fold rounds and
  the residual. It depends neither on the evaluation basis nor on `laneFolds` and `direct`.
* `finSuffixJ … i level (r, res)`: the rest of the final level (`finTail` after the residual).
* `whirLevelsJ_eq_prefix`: **`whirLevelsJ = whirPrefixJ >>= finSuffixJ`** (final index from
  `finInfo`, final level `levels.getLast`).
* `stackPrefixJ cfg claims`: the batching challenge `ρ`, the first round polynomial, `whirPrefixJ`;
  it returns `ρ` with the prefix's result (the suffix's evaluation basis is the batch under `ρ`).
  `verifyStackedJ_eq_prefix`: **`verifyStackedJ cfg claims = stackPrefixJ >>= suffix`** with OOD.
* `foldRoundsT_folds_prefix`: the fold rounds extend the fold challenges (a fact of every return).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram

section

/-! ## The program -/

/-- **The opening up to the residual**: `whirLevelsJ` cut after the final level's residual read,
returning the final level's fold state and the residual. -/
def whirPrefixJ (logN per c₀ n₀ g : ℕ) :
    ℕ → List Whir.Level → WhirStateT → VerifierProgram ((WhirStateT × List E) × List E)
  | _, [], _ => VerifierProgram.fail
  | _, [level], s =>
    (foldRoundsT level.fold s []).bind fun r ↦
      (readScalars (2 ^ (logN - r.1.folds.length))).bind fun res ↦ VerifierProgram.ret (r, res)
  | index, level :: next :: rest, s => do
    let (s, levelFolds) ← foldRoundsT level.fold s []
    let messageLog := logN - s.folds.length
    VerifierProgram.readCommitment (messageLog - next.fold + next.logInvRate) (3 * 2 ^ next.fold)
    let oodPoint ← VerifierProgram.sampleChallenges messageLog
    let oodValue ← VerifierProgram.readScalar
    let oodIntro ← sumcheckRoundPoly 3 oodValue none
    grindPre g
    powCheck g
    let queries ← samplePositions per (messageLog + level.logInvRate) level.queries
    let lam ← VerifierProgram.sampleChallenge
    let queryWeights := powers lam queries.length
    let words ← VerifierProgram.queryOpenings (cidx c₀ n₀ index) queries
    let rows : List (List E) :=
      if index = 0 then words.map fun row ↦ row.reverse.map ofK else words.map extRow
    let enforced := enforcedSum rows levelFolds queryWeights
    let intro ← sumcheckRoundPoly 3 enforced none
    whirPrefixJ logN per c₀ n₀ g (index + 1) (next :: rest)
      (glueT lam s [(oodValue, oodIntro, fun x ↦ eqEval oodPoint x),
        (enforced, intro, fun x ↦ Verifier.inducedWeight messageLog queries queryWeights x)])

section Program

variable (μ ℓ₀ per c₀ n₀ g : ℕ) (dir : Bool) (w : List E → E) (i : ℕ) (level next : Whir.Level)
  (rest : List Whir.Level)

/-- **The rest of the final level** after the residual: `finTail` after `readScalars`. -/
def finSuffixJ (a : (WhirStateT × List E) × List E) : VerifierProgram Unit :=
  (grindPre g).bind fun _ ↦ (powCheck g).bind fun _ ↦
  (samplePositions per (μ - a.1.1.folds.length + level.logInvRate) level.queries).bind fun qs ↦
  sampleChallenge.bind fun lam ↦ (queryOpenings (cidx c₀ n₀ i) qs).bind fun words ↦
    finFinish μ ℓ₀ dir w i level a.1 a.2 qs lam words

/-- After the query group of a level with a next level (prefix): the query intro polynomial,
then the next levels' prefix. -/
def midFinishPJ (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E) (qs : List ℕ)
    (lam : E) (words : List (List K)) : VerifierProgram ((WhirStateT × List E) × List E) :=
  (sumcheckRoundPoly 3 (enfOf i r.2 qs lam words) none).bind fun hq ↦
    whirPrefixJ μ per c₀ n₀ g (i + 1) (next :: rest) (glueMid μ i r z y hy qs lam words hq)

/-- After the fold rounds of a level with a next level (prefix). -/
def midTailPJ (r : WhirStateT × List E) : VerifierProgram ((WhirStateT × List E) × List E) :=
  (readCommitment (μ - r.1.folds.length - next.fold + next.logInvRate) (3 * 2 ^ next.fold)).bind
    fun _ ↦
  (sampleChallenges (μ - r.1.folds.length)).bind fun z ↦ readScalar.bind fun y ↦
  (sumcheckRoundPoly 3 y none).bind fun hy ↦
  (grindPre g).bind fun _ ↦ (powCheck g).bind fun _ ↦
  (samplePositions per (μ - r.1.folds.length + level.logInvRate) level.queries).bind fun qs ↦
  sampleChallenge.bind fun lam ↦ (queryOpenings (cidx c₀ n₀ i) qs).bind fun words ↦
    midFinishPJ μ per c₀ n₀ g i next rest r z y hy qs lam words

/-- **`whirPrefixJ` on a level with a next level, unfolded.** -/
theorem whirPrefixJ_mid (s : WhirStateT) :
    whirPrefixJ μ per c₀ n₀ g i (level :: next :: rest) s =
      (foldRoundsT level.fold s []).bind fun r ↦ midTailPJ μ per c₀ n₀ g i level next rest r :=
  rfl

/-- **`whirPrefixJ` on the final level, unfolded.** -/
theorem whirPrefixJ_one (s : WhirStateT) :
    whirPrefixJ μ per c₀ n₀ g i [level] s =
      (foldRoundsT level.fold s []).bind fun r ↦
        (readScalars (2 ^ (μ - r.1.folds.length))).bind fun res ↦ VerifierProgram.ret (r, res) :=
  rfl

/-- The prefix of a level with a next level followed by the suffix is the level. -/
theorem midTailPJ_bind (r : WhirStateT × List E)
    (hK : ∀ s', (whirPrefixJ μ per c₀ n₀ g (i + 1) (next :: rest) s').bind
        (finSuffixJ μ ℓ₀ per c₀ n₀ g dir w (finInfo (i + 1) 0 (next :: rest)).1
          ((next :: rest).getLast (List.cons_ne_nil _ _))) =
      whirLevelsJ μ ℓ₀ per c₀ n₀ g dir w (i + 1) (next :: rest) s') :
    (midTailPJ μ per c₀ n₀ g i level next rest r).bind
        (finSuffixJ μ ℓ₀ per c₀ n₀ g dir w (finInfo (i + 1) 0 (next :: rest)).1
          ((next :: rest).getLast (List.cons_ne_nil _ _))) =
      midTailJ μ ℓ₀ per c₀ n₀ g dir w i level next rest r := by
  simp only [midTailPJ, midFinishPJ, midTailJ, midFinishJ, VerifierProgram.bind_assoc, hK]

end Program

/-- The final level's index does not depend on the fold challenges before it. -/
theorem finInfo_fst (i : ℕ) : ∀ (pre pre' : ℕ) (levels : List Whir.Level),
    (finInfo i pre levels).1 = (finInfo i pre' levels).1 := by
  intro pre pre' levels
  induction levels generalizing i pre pre' with
  | nil => rfl
  | cons level rest ih =>
    cases rest with
    | nil => rfl
    | cons next rest => exact ih (i + 1) (pre + level.fold) (pre' + level.fold)

/-- **The opening is its prefix up to the residual, then the final level's suffix.** -/
theorem whirLevelsJ_eq_prefix (μ ℓ₀ per c₀ n₀ g : ℕ) (dir : Bool) (w : List E → E) :
    ∀ (index pre : ℕ) (levels : List Whir.Level) (hne : levels ≠ []) (s : WhirStateT),
      whirLevelsJ μ ℓ₀ per c₀ n₀ g dir w index levels s =
        (whirPrefixJ μ per c₀ n₀ g index levels s).bind
          (finSuffixJ μ ℓ₀ per c₀ n₀ g dir w (finInfo index pre levels).1 (levels.getLast hne))
  | _, _, [], hne, _ => (hne rfl).elim
  | index, pre, [level], _, s => by
    rw [whirLevelsJ_one, whirLevels_fin, whirPrefixJ_one]
    simp only [finProg, finTail, finInfo, List.getLast_singleton, VerifierProgram.bind_assoc,
      VerifierProgram.ret_bind]
    rfl
  | index, pre, level :: next :: rest, _, s => by
    rw [whirLevelsJ_mid, whirPrefixJ_mid, midProgJ, VerifierProgram.bind_assoc]
    have hfin : (finInfo index pre (level :: next :: rest)).1 = (finInfo (index + 1) 0 (next :: rest)).1 :=
      finInfo_fst (index + 1) (pre + level.fold) 0 (next :: rest)
    rw [hfin]
    congr 1
    funext r
    exact (midTailPJ_bind μ ℓ₀ per c₀ n₀ g dir w index level next rest r fun s' ↦
      (whirLevelsJ_eq_prefix μ ℓ₀ per c₀ n₀ g dir w (index + 1) 0 (next :: rest) _ s').symm).symm

/-! ## The stacked opening -/

/-- **The stacked opening up to the residual** (OOD): the batching challenge `ρ`, the first round
polynomial, the levels' prefix; returns `ρ` and the prefix's result. -/
def stackPrefixJ (cfg : WhirConfig) (claims : List StackClaim) :
    VerifierProgram (E × ((WhirStateT × List E) × List E)) :=
  sampleChallenge.bind fun ρ ↦
    (sumcheckRoundPoly 3 (dot (powers ρ claims.length) (claims.map (·.2))) none).bind fun quad ↦
      (whirPrefixJ cfg.μ cfg.per cfg.c₀ cfg.n₀ cfg.grind 0 cfg.levels
        ⟨dot (powers ρ claims.length) (claims.map (·.2)), quad, [], []⟩).bind fun a ↦
        VerifierProgram.ret (ρ, a)

/-- The suffix of the stacked opening: the final level after the residual, with the batch under
`ρ` as the evaluation basis. -/
def stackSuffixJ (cfg : WhirConfig) (claims : List StackClaim) (hne : cfg.levels ≠ [])
    (x : E × ((WhirStateT × List E) × List E)) : VerifierProgram Unit :=
  finSuffixJ cfg.μ ((cfg.levels.head?.map (·.fold)).getD 0) cfg.per cfg.c₀ cfg.n₀ cfg.grind
    cfg.direct (fun point ↦ dot (powers x.1 claims.length) (claims.map fun c ↦ c.1 point))
    (finInfo 0 0 cfg.levels).1 (cfg.levels.getLast hne) x.2

/-- **The stacked opening with OOD is its prefix up to the residual, then the suffix.** -/
theorem verifyStackedJ_eq_prefix (cfg : WhirConfig) (hood : cfg.ood = true) (hne : cfg.levels ≠ [])
    (claims : List StackClaim) :
    verifyStackedJ cfg claims = (stackPrefixJ cfg claims).bind (stackSuffixJ cfg claims hne) := by
  simp only [verifyStackedJ, verifyWhirJ, hood, ↓reduceIte, stackPrefixJ, stackSuffixJ, bind_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  congr 1
  funext ρ
  congr 1
  funext quad
  exact whirLevelsJ_eq_prefix _ _ _ _ _ _ _ _ 0 0 cfg.levels hne _

/-- The query group with the proof of work, for any continuation (`query_bindG` at any result
type). -/
theorem query_bindG' {β : Type} (per g c d t : ℕ)
    (k : List ℕ → E → List (List K) → VerifierProgram β) :
    ((powCheck g).bind fun _ ↦ (samplePositions per d t).bind fun qs ↦
      sampleChallenge.bind fun lam ↦ (queryOpenings c qs).bind fun words ↦ k qs lam words) =
      (queryFragG g per d t c).bind fun gg ↦ k gg.1 gg.2.1 gg.2.2 := by
  simp only [queryFragG, queryFrag, bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-! ## The fold rounds extend the fold challenges -/

variable {α β : Type}

/-- A return of a sequence splits into a return of its first part and one of its second
(`LvmCertSRes.after_bind_ret`, restated here to keep the import light). -/
theorem after_bind_ret' {p : VerifierProgram α} {f : α → VerifierProgram β} {l : List Ev} {b : β}
    (h : (p.bind f).after l = some (.ret b)) :
    ∃ a l₁ l₂, l = l₁ ++ l₂ ∧ p.after l₁ = some (.ret a) ∧ (f a).after l₂ = some (.ret b) := by
  rcases after_bind_cases f h with ⟨q, hq, he⟩ | ⟨a, l₁, l₂, rfl, h1, -, h2⟩
  · cases q with
    | ret a => exact ⟨a, l, [], by simp, hq, by simpa [after] using he.symm⟩
    | _ => simp [VerifierProgram.bind] at he
  · exact ⟨a, l₁, l₂, rfl, h1, h2⟩

/-- **Every return of the fold rounds extends the fold challenges.** -/
theorem foldRoundsT_folds_prefix : ∀ (n : ℕ) (s : WhirStateT) (lf : List E) {l : List Ev}
    {r : WhirStateT × List E}, (foldRoundsT n s lf).after l = some (.ret r) →
      s.folds <+: r.1.folds
  | 0, s, lf, l, r, h => by
    cases l with
    | nil => simp [foldRoundsT, VerifierProgram.after] at h; subst h; exact List.prefix_refl _
    | cons e es => cases e <;> simp [foldRoundsT, VerifierProgram.after] at h
  | n + 1, s, lf, l, r, h => by
    unfold foldRoundsT at h
    obtain ⟨c, l₁, l₂, -, -, h2⟩ := after_bind_ret' (p := sampleChallenge) h
    obtain ⟨quad, m₁, m₂, -, -, h4⟩ := after_bind_ret' h2
    exact (List.prefix_append _ _).trans (foldRoundsT_folds_prefix n _ _ h4)

end
end LeanVM.Protocol.Whir.Sound

end

-- New for lvm2 (WP JB-L, J2): a WHIR level with a next commitment under the relativised doom, the twin of
-- `LvmWhirMidJ` (itself ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/{LevelMid,LevelMidSpec}.lean`,
-- formal rev 0b850750) on the program cut at the residual (`LvmWhirPrefixJ`). Changed against `LvmWhirMidJ`: the
-- doom is `ViolR` for a good set `Gd`, the next level starts from `gdNext`, and the post is `PostR`.
/-
  LeanVM.Protocol.Whir.Sound.MidR
-/

-- ===== merged from `LvmWhirEscapeR` (GOLF module merge: `LvmWhirEscapeR.lean` is now a stub importing `LvmWhirMidR`) =====
section
-- New for lvm2 (WP JB-L, J2): the escapes at the level interface with an out-of-domain step for the relativised doom
-- (`ViolR`, `LvmWhirPathR`). Twins of `QueryGood`, `exists_agreeSet`, `card_lambda_bad_le`, `escRet_queryFrag_le`
-- (`LvmWhirEscapeJ`, ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Escape.lean`, formal rev 0b850750)
-- and `escRet_queryFragG_le` (`LvmWhirMidJ`): only the tracked members of the lists are counted; same bounds.
/-
  LeanVM.Protocol.Whir.Sound.EscapeR

  The escapes of a WHIR level interface with an out-of-domain step, relativised to the members
  that are on no path of the good set `Gd`.
-/

/-!
# Escapes at the level interface, relativised

The doom on the folded word `C` is `ViolR P Gd fs (fun _ ↦ C) Φ σ`: every **tracked** member of
`C`'s list (on no path of `Gd` after the fold challenges `fs`) violates the running claim.

* `QueryGoodR`: after positions `qs`, every tracked member `V` of the next list violates the running
  claim, or the out-of-domain claim, or the consistency claim at some queried column.
* `exists_agreeSet_R`: under the relativised doom and `OodSep`, the positions breaking `QueryGoodR`
  lie in a set of at most `thr − 1` columns. The one tracked member `V*` consistent with the running
  claim and the out-of-domain answer has a joined message whose encoding agrees with `C` on fewer
  than `thr` columns: otherwise that encoding is a member of `C`'s list, tracked
  (`pathAt_joinMsg_iff`), so it violates the running claim by the doom.
* `card_lambda_bad_le_R`: under `QueryGoodR`, at most `(t + 1)·listMax'` values `λ` break `ViolR`
  for the glued claim.
* `escRet_queryFrag_le_R`, `escRet_queryFragG_le_R`: the query group escapes the glued claim's
  relativised doom with probability at most `eQuery P P' t` (`2^-g · eQuery P P' t` with the proof
  of work).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

section

/-- After positions `qs`, every tracked member of the list of `Q'` violates the running claim
`(Φ, σ)`, the out-of-domain claim `(eq_eval(z, ·), y)`, or the consistency claim at a queried
column of the folded word `C`. -/
def QueryGoodR (P P' : LevelCode) {m : ℕ} (hκ : P.κ = m + P'.κ) {μ : ℕ} (Gd : Set (Column μ))
    (fs : List E) (Q' : (Fin m → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (z : List E) (y : E) (qs : List ℕ) : Prop :=
  ∀ V ∈ iList P'.code P'.thr Q', Tracked Gd fs (decode P' V) →
    claimSum Φ (decode P' V) ≠ σ ∨ oodVal z (decode P' V) ≠ y ∨
      ∃ q ∈ qs, encAt P.κ P.R (joinMsg hκ (decode P' V)) q ≠ wordAt C q

/-- **The query step, relativised.** Under the relativised doom before the positions (every tracked
member of the list of the folded word `C` violates `(Φ, σ)`, and the out-of-domain values separate
the list of `Q'`), the positions breaking `QueryGoodR` all lie in a set of at most `thr − 1`
columns. -/
theorem exists_agreeSet_R (P P' : LevelCode) {m : ℕ} (hκ : P.κ = m + P'.κ) {μ : ℕ}
    (Gd : Set (Column μ)) (fs : List E)
    (Q' : (Fin m → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (z : List E) (y : E) (hviol : ViolR P Gd fs (fun _ : Fin 0 → Bool ↦ C) Φ σ)
    (hsep : OodSep P' Q' z) :
    ∃ A : Finset (Fin P.n), A.card + 1 ≤ P.thr ∧ ∀ qs : List ℕ,
      ¬ QueryGoodR P P' hκ Gd fs Q' C Φ σ z y qs → ∀ q ∈ qs, ∀ h : q < P.n,
        (⟨q, h⟩ : Fin P.n) ∈ A := by
  classical
  by_cases hex : ∃ V ∈ iList P'.code P'.thr Q', Tracked Gd fs (decode P' V) ∧
      claimSum Φ (decode P' V) = σ ∧ oodVal z (decode P' V) = y
  · obtain ⟨V₀, hV₀, htr, hclaim, hood⟩ := hex
    set G := joinMsg hκ (decode P' V₀)
    refine ⟨univ.filter fun x ↦ enc P.κ P.R G x = C x, ?_, fun qs hqs q hq ↦ ?_⟩
    · by_contra hlt
      have hclose : P.thr ≤ (univ.filter fun x ↦ enc P.κ P.R G x = C x).card :=
        Nat.lt_succ_iff.mp (not_le.mp hlt)
      have htrG : Tracked Gd fs (decode P (fun _ : Fin 0 → Bool ↦ enc P.κ P.R G)) := by
        rw [decode_enc P (fun _ ↦ G)]
        exact fun q hq hp ↦ htr q hq ((pathAt_joinMsg_iff hκ q fs _).mp hp)
      have h := hviol _ (mem_iList_of_close P C G hclose) htrG
      rw [decode_enc P (fun _ ↦ G), claimSum_zero] at h
      exact h (by rw [sum_joinMsg]; exact hclaim)
    · intro hlt
      simp only [QueryGoodR, not_forall, not_or, not_not, exists_prop, not_exists, not_and] at hqs
      obtain ⟨V, hV, -, hc, ho, hall⟩ := hqs
      have hVV : V = V₀ := by
        by_contra hne
        exact hsep V hV V₀ hV₀ hne (ho.trans hood.symm)
      subst hVV
      have h := hall q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [encAt, wordAt, LevelCode.n, hlt] using h⟩
  · refine ⟨∅, by simpa using Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _)
      P.two_pow_le_thr), fun qs hqs ↦ absurd ?_ hqs⟩
    intro V hV htr
    by_contra h
    simp only [not_or, not_not] at h
    exact hex ⟨V, hV, htr, h.1, h.2.1⟩

open Classical in
/-- **The batching step of a level with a next commitment, relativised.** -/
theorem card_lambda_bad_le_R (P P' : LevelCode) {ℓ' : ℕ} (hκ : P.κ = ℓ' + P'.κ) {μ : ℕ}
    (Gd : Set (Column μ)) (fs : List E)
    (Q' : (Fin ℓ' → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (z : List E) (y : E) (qs : List ℕ) (hqs : ∀ q ∈ qs, q < P.n)
    (hgood : QueryGoodR P P' hκ Gd fs Q' C Φ σ z y qs) :
    (univ.filter fun lam : E ↦ ¬ ViolR P' Gd fs Q'
        (fun r ↦ Φ r + 1 * lam * eqEval z r +
          1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
        (σ + 1 * lam * y + 1 * lam * lam *
          ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k])).card ≤
      (qs.length + 1) * P'.listMax := by
  set L := iList P'.code P'.thr Q'
  refine (Finset.card_le_card fun lam hlam ↦ ?_).trans
    ((card_filter_exists_le L (fun V lam ↦ Tracked Gd fs (decode P' V) ∧
        claimSum Φ (decode P' V) + lam * oodVal z (decode P' V) + lam * lam *
          ∑ k : Fin qs.length, lam ^ (k : ℕ) * encAt P.κ P.R (joinMsg hκ (decode P' V)) qs[k] =
        σ + lam * y + lam * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k])
      (N := qs.length + 1) fun V hV ↦ ?_).trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ViolR, not_forall, not_not,
      exists_prop] at hlam ⊢
    obtain ⟨V, hV, htr, heq⟩ := hlam
    refine ⟨V, hV, htr, ?_⟩
    rw [claimSum_glue2, claimSum_inducedWeight P hκ qs hqs lam] at heq
    rw [oodVal]
    simpa only [one_mul] using heq
  · by_cases htr : Tracked Gd fs (decode P' V)
    · refine (Finset.card_le_card fun lam hlam ↦ ?_).trans (card_glue_bad_le
        (claimSum Φ (decode P' V)) σ (oodVal z (decode P' V)) y
        (fun k : Fin qs.length ↦ encAt P.κ P.R (joinMsg hκ (decode P' V)) qs[k])
        (fun k : Fin qs.length ↦ wordAt C qs[k]) ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
        exact hlam.2
      · rcases hgood V hV htr with h | h | ⟨q, hq, hne⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
          exact Or.inr (Or.inr ⟨⟨k, hk⟩, hne⟩)
    · simp [htr]
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ (P'.card_iList_le Q')

open Classical in
/-- **The query group of a level with a next commitment, relativised.** -/
theorem escRet_queryFrag_le_R (P P' : LevelCode) {ℓ' : ℕ} (hκ : P.κ = ℓ' + P'.κ) (per t c : ℕ)
    (hper : 1 ≤ per) (hpd : per * (P.κ + P.R) ≤ 192)
    (h₀ : List Ev) {wd : ℕ} {W : Word} (hW : (commits h₀)[c]? = some (P.κ + P.R, wd, W))
    {μ : ℕ} (Gd : Set (Column μ)) (fs : List E)
    (Q' : (Fin ℓ' → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (z : List E) (y : E) (hviol : ViolR P Gd fs (fun _ : Fin 0 → Bool ↦ C) Φ σ)
    (hsep : OodSep P' Q' z) (J : List ℕ × E × List (List K) → List (ℕ × ℕ × Word) → Prop)
    (hJ : ∀ (qs : List ℕ) (lam : E), (∀ q ∈ qs, q < P.n) → qs.length = t →
      ViolR P' Gd fs Q' (fun r ↦ Φ r + 1 * lam * eqEval z r +
          1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
        (σ + 1 * lam * y + 1 * lam * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k]) →
      J (qs, lam, qs.map W) (commits h₀)) :
    escRet (fun g h ↦ J g (commits h)) h₀ [] (queryFrag per (P.κ + P.R) t c) ≤
      eQuery P P' t := by
  unfold escRet
  rw [retExp_commits (fun g cs ↦ if J g cs then 0 else 1), List.append_nil]
  obtain ⟨A, hA, hcatch⟩ := exists_agreeSet_R P P' hκ Gd fs Q' C Φ σ z y hviol hsep
  refine (retExp_queryFrag_le per (P.κ + P.R) t c hper hpd h₀ hW _
    (fun q ↦ ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A)
    ((((t + 1) * P'.listMax : ℕ) : ENNReal) / Fintype.card E) ?_).trans ?_
  · intro qs hr hlen
    by_cases hall : ∀ q ∈ qs, ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A
    · have : allIn (fun q ↦ ∀ h : q < P.n, (⟨q, h⟩ : Fin P.n) ∈ A) qs = 1 := by
        unfold allIn
        split_ifs with h
        · rfl
        · exact absurd hall h
      rw [this]
      exact (avg_le_one _ fun _ ↦ by split_ifs <;> simp).trans le_self_add
    · have hgood : QueryGoodR P P' hκ Gd fs Q' C Φ σ z y qs := by
        by_contra hng; exact hall (hcatch qs hng)
      have hcard := card_lambda_bad_le_R P P' hκ Gd fs Q' C Φ σ z y qs hr hgood
      refine le_trans ?_ le_add_self
      rw [avg_ite_le, ENNReal.div_eq_inv_mul]
      gcongr
      have hsub := Finset.card_le_card (s := univ.filter fun lam ↦ ¬ J (qs, lam, qs.map W)
          (commits h₀)) (t := univ.filter fun lam : E ↦ ¬ ViolR P' Gd fs Q'
          (fun r ↦ Φ r + 1 * lam * eqEval z r +
            1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
          (σ + 1 * lam * y + 1 * lam * lam *
            ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k])) fun lam hlam ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
        exact fun hv ↦ hlam (hJ qs lam hr hlen hv)
      rw [← hlen]
      exact_mod_cast hsub.trans hcard
  · rw [card_filter_mem, eQuery]
    exact add_le_add (pow_frac_le P A hA t) le_rfl

open Classical in
/-- **The query group of a level with a next commitment and an OOD sample, with the proof of
work, relativised.** -/
theorem escRet_queryFragG_le_R (g : ℕ) (hg : g ≤ 192) (P P' : LevelCode) {ℓ' : ℕ}
    (hκ : P.κ = ℓ' + P'.κ) (per t c : ℕ) (hper : 1 ≤ per) (hpd : per * (P.κ + P.R) ≤ 192)
    (h₀ : List Ev) {wd : ℕ} {W : Word} (hW : (commits h₀)[c]? = some (P.κ + P.R, wd, W))
    {μ : ℕ} (Gd : Set (Column μ)) (fs : List E)
    (Q' : (Fin ℓ' → Bool) → Fin P'.n → E) (C : Fin P.n → E) (Φ : List E → E) (σ : E)
    (z : List E) (y : E) (hviol : ViolR P Gd fs (fun _ : Fin 0 → Bool ↦ C) Φ σ)
    (hsep : OodSep P' Q' z) (J : List ℕ × E × List (List K) → List (ℕ × ℕ × Word) → Prop)
    (hJ : ∀ (qs : List ℕ) (lam : E), (∀ q ∈ qs, q < P.n) → qs.length = t →
      ViolR P' Gd fs Q' (fun r ↦ Φ r + 1 * lam * eqEval z r +
          1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
        (σ + 1 * lam * y + 1 * lam * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) * wordAt C qs[k]) →
      J (qs, lam, qs.map W) (commits h₀)) :
    escRet (fun g h ↦ J g (commits h)) h₀ [] (queryFragG g per (P.κ + P.R) t c) ≤
      (2 : ENNReal)⁻¹ ^ g * eQuery P P' t := by
  refine escRet_powCheck_le g hg _ h₀ _ _ fun h hh ↦ ?_
  rw [← hh] at hW
  refine escRet_queryFrag_le_R P P' hκ per t c hper hpd h hW Gd fs Q' C Φ σ z y hviol hsep
    (fun g cs ↦ J g cs) fun qs lam hr hlen hv ↦ ?_
  rw [hh]
  exact hJ qs lam hr hlen hv

end
end LeanVM.Protocol.Whir.Sound
end
-- ===== end of `LvmWhirEscapeR` =====

/-!
# A level with a next commitment, relativised

`whirPrefixJ μ per c₀ n₀ g i (level :: next :: rest) s` is the fold rounds, then `midTailPJ`
(commitment, OOD point `z`, OOD answer `y` and its intro polynomial, `grindPre g`, the query group
with the proof of work, the query intro polynomial, the glue, the next levels' prefix).

* Combinators: `specRetFact` (a fact of every return of the program joins the post),
  `specCases` (a case split on a proposition of the parameters), `specAnchor` (the post may name
  the start history `h₁`, a prefix of the end history).
* Doom along the level: `AfterFoldR`, `MidCR` (the next oracle committed), `OodCR` (the next list
  is separated at `z`), `GlueCR` (every tracked member of the next list violates the glued claim);
  `levelPre_nextR` gives `LevelPreR` of the next level for `gdNext` (`tracked_gdNext_iff`).
* `midSpecR`: from `LevelPreR` of level `i` for `Gd`, the level's groups escape with probability
  at most `eFold`, `eOod`, `2^-g·eQuery` (R2's `escRet_queryFragG_le_R`), and the level hands
  `LevelPreR` of level `i + 1` for `gdNext … (view) s'.folds Gd` to the next levels' spec `K`;
  the post is `s.folds <+: a.folds ∧ PostR … i pre (level :: next :: rest) Gd a h`
  (`postR_mid`: `PostR` of the next levels for `gdNext` is `PostR` of this level).
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset

section

/-! ## Combinators -/

section Combinators

variable {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
  {εmax L T : ENNReal}

/-- **A fact of every return** of the program joins the post. -/
def specRetFact {R : α → Prop} (S : Spec p Pre Post εmax L T)
    (hR : ∀ {l : List Ev} {a : α}, p.after l = some (.ret a) → R a) :
    Spec p Pre (fun a h ↦ R a ∧ Post a h) εmax L T :=
  { S with post := fun hl ha hD ↦ ⟨hR ha, S.post hl ha hD⟩ }

open Classical in
/-- **A case split** on a proposition (of the parameters, not of the history). -/
noncomputable def specCases (c : Prop) (S₁ : c → Spec p Pre Post εmax L T)
    (S₂ : ¬ c → Spec p Pre Post εmax L T) : Spec p Pre Post εmax L T :=
  if hc : c then S₁ hc else S₂ hc

/-- **The start history in the post**: a family of specifications, one per start history `h₁`,
gives a specification whose post holds for some prefix `h₁` of the end history. -/
def specAnchor {Q : List Ev → α → List Ev → Prop}
    (S : ∀ h₁, Spec p (fun h ↦ h = h₁ ∧ Pre h) (Q h₁) εmax L T) :
    Spec p Pre (fun a h ↦ ∃ h₁, h₁ <+: h ∧ Q h₁ a h) εmax L T where
  D h₀ l := (S h₀).D h₀ l
  V h₀ l := (S h₀).V h₀ l
  le_one h₀ l := (S h₀).le_one h₀ l
  start_D h₀ hp := (S h₀).start_D h₀ ⟨rfl, hp⟩
  start_V h₀ hp := (S h₀).start_V h₀ ⟨rfl, hp⟩
  read {h₀ _ _} x hl ha hD := (S h₀).read x hl ha hD
  grind {h₀ _ _ _} hl ha hD := (S h₀).grind hl ha hD
  commit {h₀ _ _ _ _} word hl ha hw hD := (S h₀).commit word hl ha hw hD
  sample {h₀ _ _} hl ha := (S h₀).sample hl ha
  query {h₀ _ _ _ _ _} hl ha hq := (S h₀).query hl ha hq
  moveEnd {h₀ _ _} hl ha hm hD := (S h₀).moveEnd hl ha hm hD
  retEnd {h₀ _ _} hl ha hD := (S h₀).retEnd hl ha hD
  retDoom {h₀ _ _} hl ha hD := (S h₀).retDoom hl ha hD
  post {h₀ _ _} hl ha hD := ⟨h₀, List.prefix_append _ _, (S h₀).post hl ha hD⟩
  bound {h₀ _} hl hne hm hD := (S h₀).bound hl hne hm hD

end Combinators

/-! ## Doom along the level -/

section Doom

variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P P' : LevelCode) (ℓ ℓ' pre : ℕ)
  (Gd : Set (Column μ))

/-- After the commitment of the next oracle (`MidC` relativised). -/
def MidCR (r : WhirStateT × List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∃ cs₀ W', cs = cs₀ ++ [(P'.κ + P'.R, 3 * 2 ^ ℓ', W')] ∧ WellShaped (3 * 2 ^ ℓ') W' ∧
    AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs₀

/-- After the out-of-domain point: the next list is separated at `z`. -/
def OodCR (r : WhirStateT × List E) (z : List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  MidCR μ ℓ₀ w i P P' ℓ ℓ' pre Gd r cs ∧ z.length = P.κ ∧
    OodSep P' (rowsOf ℓ' (laneO (i + 1) cs P'.n)) z

/-- After the query group: every tracked member of the next list violates the glued claim. -/
def GlueCR (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E)
    (g : List ℕ × E × List (List K)) (cs : List (ℕ × ℕ × Word)) : Prop :=
  (QuadOK hy y ∧ OodCR μ ℓ₀ w i P P' ℓ ℓ' pre Gd r z cs) ∧
    ViolR P' Gd r.1.folds (rowsOf ℓ' (laneO (i + 1) cs P'.n))
      (runW w ℓ₀ (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []))
      (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []).target

end Doom

/-! ## Bookkeeping lemmas -/

section Lemmas

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {ℓ ℓ' pre : ℕ}
  {Gd : Set (Column μ)}

theorem afterFoldR_len {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)}
    (h : AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs) : r.1.folds.length = pre + ℓ := by
  obtain ⟨⟨⟨hl, -⟩, -⟩, hr⟩ := h
  (clear * - r pre ℓ hr hl; omega)

theorem afterFoldR_κ {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)}
    (h : AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs) : μ - r.1.folds.length = P.κ := by
  have := afterFoldR_len h
  obtain ⟨⟨⟨-, -, hκ, -⟩, -⟩, -⟩ := h
  (clear * - μ r P ℓ pre this hκ; omega)

/-- The glue keeps the fold challenges. -/
theorem glueMid_folds (r : WhirStateT × List E) (z : List E) (y : E) (hy : List E) (qs : List ℕ)
    (lam : E) (words : List (List K)) (hq : List E) :
    (glueMid μ i r z y hy qs lam words hq).folds = r.1.folds := by
  rw [glueMid, glue_twoJ]

/-- After the commitment: the next oracle's word is appended. -/
theorem midCR_of_commit {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)} {W : Word}
    (next : Whir.Level) (hℓ' : next.fold = ℓ') (hP' : P'.κ + (pre + ℓ) + ℓ' = μ)
    (hR' : P'.R = next.logInvRate) (h : AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs)
    (hW : WellShaped (3 * 2 ^ next.fold) W) :
    MidCR μ ℓ₀ w i P P' ℓ ℓ' pre Gd r
      (cs ++ [(μ - r.1.folds.length - next.fold + next.logInvRate, 3 * 2 ^ next.fold, W)]) := by
  have hlen := afterFoldR_len h
  subst hℓ'
  refine ⟨cs, W, ?_, hW, h⟩
  congr 3
  (clear * - μ r next P' ℓ pre hR' hlen hP'; omega)

/-- The commitments after the next commitment, at index `i`. -/
theorem midCR_word {r : WhirStateT × List E} {cs : List (ℕ × ℕ × Word)}
    (h : MidCR μ ℓ₀ w i P P' ℓ ℓ' pre Gd r cs) :
    ∃ cs₀, cs[i]? = some (P.κ + P.R, wdOf i ℓ, wordOf cs₀ i) ∧ wordOf cs i = wordOf cs₀ i ∧
      laneO i cs P.n = laneO i cs₀ P.n ∧ AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs₀ := by
  obtain ⟨cs₀, W', rfl, -, haf⟩ := h
  have hsh := haf.1.2
  have hi : i < cs₀.length := by rw [hsh.1]; (clear * - i; omega)
  exact ⟨cs₀, shapeOK_append hsh _, wordOf_append _ _ hi, laneO_append _ _ hi _, haf⟩

/-- **The next level's relativised doom** from the glued doom and the query intro polynomial,
for the next good set `gdNext`. -/
theorem levelPre_nextR (hP' : P'.κ + (pre + ℓ) + ℓ' = μ) (r : WhirStateT × List E) (z : List E)
    (y : E) (hy : List E) (g : List ℕ × E × List (List K)) (hq : List E)
    (cs : List (ℕ × ℕ × Word)) (hglue : GlueCR μ ℓ₀ w i P P' ℓ ℓ' pre Gd r z y hy g cs)
    (hhq : QuadOK hq (enfOf i r.2 g.1 g.2.1 g.2.2)) :
    LevelPreR μ ℓ₀ w (i + 1) P' ℓ' (pre + ℓ)
      (gdNext P' ℓ' (i + 1) cs (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq).folds Gd)
      (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq) cs := by
  obtain ⟨⟨hhy, ⟨cs₀, W', rfl, hW', haf⟩, hz, -⟩, hviol⟩ := hglue
  have hlen := afterFoldR_len haf
  have hκm := afterFoldR_κ haf
  obtain ⟨⟨⟨-, -, -, hg, hquad, -⟩, hshape⟩, -⟩ := haf
  refine ⟨⟨?_, by simp, hP', ?_, ?_, ?_⟩, ?_⟩
  · rw [glueMid, glue_twoJ]; simp [hlen]
  · intro c hc
    rw [glueMid, glue_twoJ] at hc
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rw [glueMid, glue_twoJ]
    rcases hc with hc | rfl | rfl
    · exact hg c hc
    · refine ⟨le_rfl, ?_⟩
      rw [hκm, ← hz]
      exact isMultiaffine_eqEval z
    · exact ⟨le_rfl, isMultiaffine_inducedWeight _ _ _ (length_powers _ _)⟩
  · rw [glueMid, glue_twoJ]
    exact quadOK_zipWith (quadOK_zipWith hquad hhy _) hhq _
  · have hr : runW w ℓ₀ (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq) =
        runW w ℓ₀ (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []) := by
      rw [glueMid_runW, glueMid_runW]
    have ht : (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq).target =
        (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []).target := by
      rw [glueMid_target, glueMid_target]
    simp only [List.length_nil, Nat.sub_zero, foldsN, List.foldl_nil, hr, ht, glueMid_folds]
    intro V hV htr
    exact hviol V hV ((tracked_gdNext_iff P' ℓ' (i + 1) _ r.1.folds Gd hV).mp htr)
  · refine ⟨by simp [hshape.1], W', ?_, ?_⟩
    · rw [List.getElem?_append_right (by rw [hshape.1]), hshape.1, Nat.sub_self]
      simp [wdOf]
    · simpa [wdOf] using hW'

/-- **The post of the next levels is the post of this level**: `PostR` from level `i + 1` for
`gdNext` at the fold challenges `fs` of the level's end, `fs` a prefix of the run's. -/
theorem postR_mid {ℓ₀ c₀ n₀ : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {pre : ℕ}
    {level next : Whir.Level} {rest : List Whir.Level} {fs : List E}
    (hfs : fs.length = pre + level.fold) {a : (WhirStateT × List E) × List E} {h : List Ev}
    (hpre : fs <+: a.1.1.folds)
    (hp : PostR μ ℓ₀ w codes c₀ n₀ (i + 1) (pre + level.fold) (next :: rest)
      (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) fs Gd) a h) :
    PostR μ ℓ₀ w codes c₀ n₀ i pre (level :: next :: rest) Gd a h := by
  have ht : a.1.1.folds.take (pre + level.fold) = fs := by
    rw [← hfs]; exact (List.prefix_iff_eq_take.mp hpre).symm
  simp only [PostR, finInfo, gdFinal, ht]
  exact hp

end Lemmas

/-! ## The specification -/

variable {μ ℓ₀ per c₀ n₀ g : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {i : ℕ}
  {level next : Whir.Level} {rest : List Whir.Level} {pre : ℕ} {Gd : Set (Column μ)}
  {εmax T : ENNReal}

/-- The query group of a level with a next level, the query intro polynomial and the next
levels' prefix. -/
noncomputable def midQuerySpecR
    (H : MidHypJ μ ℓ₀ per c₀ n₀ w (codes i) (codes (i + 1)) level next pre) (hg : g ≤ 192)
    (hQlt : eQuery (codes i) (codes (i + 1)) level.queries < 1)
    (K : ∀ s', Spec (whirPrefixJ μ per c₀ n₀ g (i + 1) (next :: rest) s')
      (fun h ↦ LevelPreR μ ℓ₀ w (i + 1) (codes (i + 1)) next.fold (pre + level.fold)
        (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) s'
        (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s'.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ (i + 1) (pre + level.fold) (next :: rest)
          (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) a h)
      εmax εmax T)
    (r : WhirStateT × List E) (hr : r.1.folds.length = pre + level.fold) (z : List E) (y : E)
    (hy : List E) :
    Spec ((queryFragG g per (μ - r.1.folds.length + level.logInvRate) level.queries
        (cidx c₀ n₀ i)).bind fun gg ↦
          midFinishPJ μ per c₀ n₀ g i next rest r z y hy gg.1 gg.2.1 gg.2.2)
      (fun h ↦ QuadOK hy y ∧ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd
        r z (viewC c₀ n₀ (commits h)))
      (fun a h ↦ r.1.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ i pre (level :: next :: rest) Gd a h)
      εmax ((2 : ENNReal)⁻¹ ^ g * eQuery (codes i) (codes (i + 1)) level.queries) T :=
  ((Spec.ofNoMove (p := queryFragG g per (μ - r.1.folds.length + level.logInvRate) level.queries
        (cidx c₀ n₀ i))
      (Pre := fun h ↦ QuadOK hy y ∧ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold
        pre Gd r z (viewC c₀ n₀ (commits h)))
      (Post := fun gg h ↦ GlueCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd
        r z y hy gg (viewC c₀ n₀ (commits h)))
      (εmax := εmax) (T := 0) (noMoves_queryFragG _ _ _ _ _).noMove
      ((grind_disc_le g _).trans_lt hQlt) fun h₀ hp ↦ by
        obtain ⟨cs₀, hW, -, -, haf⟩ := midCR_word hp.2.1
        have hκm := afterFoldR_κ haf
        have hd : μ - r.1.folds.length + level.logInvRate = (codes i).κ + (codes i).R := by
          rw [hκm, H.hR]
        have hκ' : (codes i).κ = next.fold + (codes (i + 1)).κ := by
          have := H.hP; have := H.hP'; omega
        have hlf : r.2.length = level.fold := haf.2
        have hviol : ViolR (codes i) Gd r.1.folds
            (fun _ : Fin 0 → Bool ↦ fun v ↦ foldsN r.2 (laneO i cs₀ (codes i).n) 0 v)
            (runW w ℓ₀ r.1) r.1.target := by
          have := haf.1.1.2.2.2.2.2
          rwa [hlf, Nat.sub_self, rowsOf_zero] at this
        have hW' := commits_cidx H.hc hW
        rw [hd]
        refine escRet_queryFragG_le_R g hg (codes i) (codes (i + 1)) hκ' per level.queries
          (cidx c₀ n₀ i) H.hper H.hpd h₀ hW' Gd r.1.folds
          (rowsOf next.fold (laneO (i + 1) (viewC c₀ n₀ (commits h₀)) (codes (i + 1)).n)) _
          (runW w ℓ₀ r.1) r.1.target z y hviol hp.2.2.2
          (fun gg cs ↦ GlueCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r z y
            hy gg (viewC c₀ n₀ cs))
          fun qs lam hr' hlen hv ↦ ⟨hp, ?_⟩
        rw [glueMid_runW, glueMid_target, enfOf_eq haf.1.2 r.2 hlf qs hr' lam, hκm]
        exact hv).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun gg ↦
    (roundPolyInv (fun cs ↦ GlueCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd
        r z y hy gg (viewC c₀ n₀ cs)) (enfOf i r.2 gg.1 gg.2.1 gg.2.2) (T := εmax) le_rfl).bind'
      fun hq ↦
      (K (glueMid μ i r z y hy gg.1 gg.2.1 gg.2.2 hq)).mono
        (fun h hp ↦ levelPre_nextR H.hP' r z y hy gg hq _ hp.2 hp.1)
        (fun a h hp ↦ by
          rw [glueMid_folds] at hp
          exact ⟨hp.1, postR_mid hr hp.1 hp.2⟩)
        le_rfl le_rfl le_rfl

/-- After the fold rounds of a level with a next level: the commitment, the out-of-domain group,
the OOD answer and intro polynomial, the moves before the proof of work, the query group. -/
noncomputable def midTailSpecR
    (H : MidHypJ μ ℓ₀ per c₀ n₀ w (codes i) (codes (i + 1)) level next pre) (hg : g ≤ 192)
    (hεO : eOod (codes (i + 1)) (codes i).κ ≤ εmax) (hOlt : eOod (codes (i + 1)) (codes i).κ < 1)
    (hQlt : eQuery (codes i) (codes (i + 1)) level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ g * eQuery (codes i) (codes (i + 1)) level.queries ≤ εmax)
    (K : ∀ s', Spec (whirPrefixJ μ per c₀ n₀ g (i + 1) (next :: rest) s')
      (fun h ↦ LevelPreR μ ℓ₀ w (i + 1) (codes (i + 1)) next.fold (pre + level.fold)
        (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) s'
        (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s'.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ (i + 1) (pre + level.fold) (next :: rest)
          (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) a h)
      εmax εmax T)
    (r : WhirStateT × List E) (hr : r.1.folds.length = pre + level.fold) :
    Spec (midTailPJ μ per c₀ n₀ g i level next rest r)
      (fun h ↦ AfterFoldR μ ℓ₀ w i (codes i) level.fold pre Gd r (viewC c₀ n₀ (commits h)))
      (fun a h ↦ r.1.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ i pre (level :: next :: rest) Gd a h) εmax 0 T :=
  (commitInv (fun cs ↦ AfterFoldR μ ℓ₀ w i (codes i) level.fold pre Gd r (viewC c₀ n₀ cs))
      (fun cs ↦ MidCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r
        (viewC c₀ n₀ cs))
      (μ - r.1.folds.length - next.fold + next.logInvRate) (3 * 2 ^ next.fold)
      (fun cs W h hW ↦ by
        rw [viewC_append (le_length_of_viewC (ne_nil_of_shapeOK h.1.2))]
        exact midCR_of_commit next rfl H.hP' H.hR' h hW)
      (T := eOod (codes (i + 1)) (codes i).κ) hεO).bind' fun _ ↦
  ((Spec.ofNoMove (p := sampleChallenges (μ - r.1.folds.length))
      (Pre := fun h ↦ MidCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r
        (viewC c₀ n₀ (commits h)))
      (Post := fun z h ↦ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r z
        (viewC c₀ n₀ (commits h)))
      (εmax := εmax) (T := 0) (noMoves_sampleN _).noMove hOlt fun h₀ hp ↦ by
        obtain ⟨cs₀, -, -, -, haf⟩ := midCR_word hp
        have hκm := afterFoldR_κ haf
        have hκ : μ - r.1.folds.length = next.fold + (codes (i + 1)).κ := by
          rw [hκm]; have := H.hP; have := H.hP'; omega
        have hκ1 : 1 ≤ μ - r.1.folds.length := by rw [hκm]; exact (codes i).hκ
        refine (escRet_sampleN_le (codes (i + 1)) hκ hκ1
          (rowsOf next.fold (laneO (i + 1) (viewC c₀ n₀ (commits h₀)) (codes (i + 1)).n))
          (fun z cs ↦ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r z
            (viewC c₀ n₀ cs)) h₀
          fun z hz hsep ↦ ⟨hp, hz.trans hκm, hsep⟩).trans (by rw [hκm])).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun z ↦
  (readInv (fun cs ↦ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r z
      (viewC c₀ n₀ cs)) (T := 0) zero_le).bind' fun y ↦
  (roundPolyInv (fun cs ↦ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r z
      (viewC c₀ n₀ cs)) y
      (T := (2 : ENNReal)⁻¹ ^ g * eQuery (codes i) (codes (i + 1)) level.queries) hεQ).bind'
    fun hy ↦
  (grindPreInv (fun cs ↦ QuadOK hy y ∧ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold
      next.fold pre Gd r z (viewC c₀ n₀ cs)) g hεQ).bind' fun _ ↦
  (midQuerySpecR H hg hQlt K r hr z y hy).congr
    (query_bindG' per g (cidx c₀ n₀ i) (μ - r.1.folds.length + level.logInvRate) level.queries
      fun qs lam words ↦ midFinishPJ μ per c₀ n₀ g i next rest r z y hy qs lam words).symm

/-- **The specification of a level with a next level, relativised**, on the program cut at the
residual: from `LevelPreR` for `Gd`, the post is `PostR` for `Gd` and the fold challenges extend
`s.folds`. -/
noncomputable def midSpecR
    (H : MidHypJ μ ℓ₀ per c₀ n₀ w (codes i) (codes (i + 1)) level next pre) (hg : g ≤ 192)
    (hεF : eFold (codes i) level.fold ≤ εmax) (hεO : eOod (codes (i + 1)) (codes i).κ ≤ εmax)
    (hOlt : eOod (codes (i + 1)) (codes i).κ < 1)
    (hQlt : eQuery (codes i) (codes (i + 1)) level.queries < 1)
    (hεQ : (2 : ENNReal)⁻¹ ^ g * eQuery (codes i) (codes (i + 1)) level.queries ≤ εmax)
    (K : ∀ s', Spec (whirPrefixJ μ per c₀ n₀ g (i + 1) (next :: rest) s')
      (fun h ↦ LevelPreR μ ℓ₀ w (i + 1) (codes (i + 1)) next.fold (pre + level.fold)
        (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) s'
        (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s'.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ (i + 1) (pre + level.fold) (next :: rest)
          (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) a h)
      εmax εmax T)
    (s : WhirStateT) :
    Spec (whirPrefixJ μ per c₀ n₀ g i (level :: next :: rest) s)
      (fun h ↦ LevelPreR μ ℓ₀ w i (codes i) level.fold pre Gd s (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ i pre (level :: next :: rest) Gd a h) εmax εmax T :=
  (((specRetFact (R := fun r ↦ s.folds <+: r.1.folds)
      (foldRoundsSpecR μ ℓ₀ w i (codes i) level.fold pre Gd (viewC c₀ n₀)
        (fun cs ↦ ShapeOK i (codes i) level.fold (viewC c₀ n₀ cs)) H.hw H.hℓ₀ hεF level.fold s [])
      fun ha ↦ foldRoundsT_folds_prefix _ _ _ ha).bind' fun r ↦
    specCases (s.folds <+: r.1.folds ∧ r.1.folds.length = pre + level.fold)
      (fun hr ↦ (midTailSpecR H hg hεO hOlt hQlt hεQ K r hr.2).mono (fun _ hp ↦ hp.2)
        (fun _ _ hp ↦ ⟨hr.1.trans hp.1, hp.2⟩) le_rfl le_rfl le_rfl)
      (fun hr ↦ Spec.dead.mono (fun _ hp ↦ hr ⟨hp.1, afterFoldR_len hp.2⟩) (fun _ _ h ↦ h)
        le_rfl le_rfl le_rfl)).mono
    (fun _ hp ↦ ⟨⟨hp.1, hp.2⟩, by simp⟩) (fun _ _ h ↦ h) le_rfl hεF le_rfl).congr
    (whirPrefixJ_mid μ per c₀ n₀ g i level next rest s).symm

end
end LeanVM.Protocol.Whir.Sound

end

-- New for lvm2 (WP JB-L, J2): the specification of the WHIR opening with OOD samples, cut at the final residual,
-- under the relativised doom: the twin of `LvmWhirSpecJ` (itself ported from leanVM
-- `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Spec.lean`, formal rev 0b850750) on `LvmWhirPrefixJ`'s prefix, with
-- `LvmWhirLevelFinal.finTailSpec`'s residual read at the end. Changed against `LvmWhirSpecJ`: the doom is `ViolR`
-- for the good root set (`gdRoot`), the precondition is `StackedPreR`, and the post is `PostR`.
/-
  LeanVM.Protocol.Whir.Sound.SpecR
-/


/-!
# The opening up to the residual, relativised

For an opening `cfg : WhirConfig` and a code `codes i` per level, with `Good` the statement's good
candidates of the root:

* `finPrefixSpecR`: the final level's fold rounds (`foldRoundsSpecR`), then the residual read
  (`readNInvSucc`) with `GoodRes ∨ ResC` (`goodRes_or_resC`) at its return.
* `levelsSpecR`: the levels from `LevelPreR` of the first for a good set `Gd`, post
  `s.folds <+: a.folds ∧ PostR … Gd`; a level with a next one by `midSpecR`, the next levels for
  `gdNext` at the next level's start (`nextSpecR`: the start view's good set is the end view's,
  `gdNext_stable`).
* `stackedPrefixSpecR`: **`stackPrefixJ cfg claims` from `StackedPreR`** (every candidate of the
  root that is not good violates one of the claims): the batching challenge escapes with
  probability at most `eBatch J P₀` (`card_batch_bad_le_R`), the groups after it at most
  `εmax ≥ whirEpsJ`, and a return in doom has `PostR` for the good root set **on the end
  history's view** (`gdRoot … (viewC c₀ n₀ (commits h))`, the same set as at the start:
  `gdRoot_stable`); the follower's allowance is the final query group's escape
  `finLeadJ = 2^-g·eQueryFinal(P_final, t_final)`, which `finTailSpec`'s residual read leads with.
* `stackedPrefixRec20JSpec`: the instance at J2's `C_rec` (`cfgRec20J`, `codesRec20J`),
  `εmax = 2^-128`.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd VerifierProgram Finset

section

/-! ## Definitions -/

/-- The relativised doom at the start of the levels from `i`. -/
def LevelPreRL (μ : ℕ) (codes : ℕ → LevelCode) (ℓ₀ : ℕ) (w : List E → E) :
    ℕ → ℕ → List Whir.Level → Set (Column μ) → WhirStateT → List (ℕ × ℕ × Word) → Prop
  | _, _, [], _, _, _ => True
  | i, pre, level :: _, Gd, s, cs => LevelPreR μ ℓ₀ w i (codes i) level.fold pre Gd s cs

/-- **The final level's query escape** `2^-g·eQueryFinal(P_final, t_final)`: the follower's lead
of the prefix (the suffix's first group). -/
noncomputable def finLeadJ (codes : ℕ → LevelCode) (g : ℕ) : ℕ → List Whir.Level → ENNReal
  | _, [] => 0
  | i, [level] => (2 : ENNReal)⁻¹ ^ g * eQueryFinal (codes i) level.queries
  | i, _ :: next :: rest => finLeadJ codes g (i + 1) (next :: rest)

theorem finLeadJ_le {codes : ℕ → LevelCode} {g : ℕ} {εmax : ENNReal} :
    ∀ (i : ℕ) (levels : List Whir.Level), levelEpsJ codes g i levels ≤ εmax →
      finLeadJ codes g i levels ≤ εmax
  | _, [], _ => zero_le
  | _, [_], h => (le_max_left _ _).trans ((le_max_right _ _).trans h)
  | i, _ :: next :: rest, h =>
    finLeadJ_le (i + 1) (next :: rest) ((le_max_right _ _).trans ((le_max_right _ _).trans h))

/-! ## The good sets do not change along the run -/

theorem wordOf_append_of_lt (cs l : List (ℕ × ℕ × Word)) {j : ℕ} (hj : j < cs.length) :
    wordOf (cs ++ l) j = wordOf cs j := by
  simp [wordOf, List.getElem?_append_left hj]

theorem viewC_ne_nil {c₀ n₀ : ℕ} {cs : List (ℕ × ℕ × Word)} (h : n₀ ≤ cs.length) :
    viewC c₀ n₀ cs ≠ [] := by
  simp [viewC, h]

/-- A later history's view extends the earlier's, once the latter is not empty. -/
theorem viewC_prefix {c₀ n₀ : ℕ} {h₁ h : List Ev} (hp : h₁ <+: h)
    (hne : viewC c₀ n₀ (commits h₁) ≠ []) :
    ∃ l, viewC c₀ n₀ (commits h) = viewC c₀ n₀ (commits h₁) ++ l := by
  obtain ⟨l, rfl⟩ := hp
  rw [commits_append, viewC_append (le_length_of_viewC hne)]
  exact ⟨_, rfl⟩

/-- **The next good set is read once its oracle is committed.** -/
theorem gdNext_stable {c₀ n₀ : ℕ} (P : LevelCode) (ℓ j : ℕ) (fs : List E) {μ : ℕ}
    (Gd : Set (Column μ)) {h₁ h : List Ev} (hp : h₁ <+: h)
    (hl : (viewC c₀ n₀ (commits h₁)).length = j + 1) :
    gdNext P ℓ j (viewC c₀ n₀ (commits h₁)) fs Gd = gdNext P ℓ j (viewC c₀ n₀ (commits h)) fs Gd := by
  obtain ⟨l, hl'⟩ := viewC_prefix hp (by intro he; rw [he] at hl; simp at hl)
  rw [hl']
  have hlane : laneO j (viewC c₀ n₀ (commits h₁) ++ l) P.n = laneO j (viewC c₀ n₀ (commits h₁)) P.n := by
    funext a v
    simp only [laneO, wordOf_append_of_lt _ l (by omega : j < (viewC c₀ n₀ (commits h₁)).length)]
  simp only [gdNext, ConsAt, hlane]

/-- **The good root set is read once the root is present.** -/
theorem gdRoot_stable {c₀ n₀ μ : ℕ} (P₀ : LevelCode) (Good : Column μ → Prop) {h₁ h : List Ev}
    (hp : h₁ <+: h) (hne : viewC c₀ n₀ (commits h₁) ≠ []) :
    gdRoot P₀ Good (viewC c₀ n₀ (commits h₁)) = gdRoot P₀ Good (viewC c₀ n₀ (commits h)) := by
  obtain ⟨l, hl'⟩ := viewC_prefix hp hne
  rw [hl']
  simp only [gdRoot, wordOf_append_of_lt _ l (List.length_pos_of_ne_nil hne)]

/-! ## The levels -/

variable {μ ℓ₀ per c₀ n₀ g : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {εmax T : ENNReal}

/-- **The next levels from the good set at their start**: a specification for every good set
gives one for `gdNext` read on the start history's view, with `PostR` for `gdNext` read on the
end history's view (the same set: `gdNext_stable`). -/
noncomputable def nextSpecR {j pre' : ℕ} {next : Whir.Level} {rest : List Whir.Level}
    {Gd : Set (Column μ)} {s' : WhirStateT} {L : ENNReal}
    (S : ∀ Gd' : Set (Column μ), Spec (whirPrefixJ μ per c₀ n₀ g j (next :: rest) s')
      (fun h ↦ LevelPreR μ ℓ₀ w j (codes j) next.fold pre' Gd' s' (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s'.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ j pre' (next :: rest) Gd' a h) εmax L T) :
    Spec (whirPrefixJ μ per c₀ n₀ g j (next :: rest) s')
      (fun h ↦ LevelPreR μ ℓ₀ w j (codes j) next.fold pre'
        (gdNext (codes j) next.fold j (viewC c₀ n₀ (commits h)) s'.folds Gd) s'
        (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s'.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ j pre' (next :: rest)
          (gdNext (codes j) next.fold j (viewC c₀ n₀ (commits h)) s'.folds Gd) a h) εmax L T :=
  (specAnchor (Q := fun h₁ a h ↦ (viewC c₀ n₀ (commits h₁)).length = j + 1 ∧
      s'.folds <+: a.1.1.folds ∧ PostR μ ℓ₀ w codes c₀ n₀ j pre' (next :: rest)
        (gdNext (codes j) next.fold j (viewC c₀ n₀ (commits h₁)) s'.folds Gd) a h) fun h₁ ↦
    specCases ((viewC c₀ n₀ (commits h₁)).length = j + 1)
      (fun hl ↦ (S (gdNext (codes j) next.fold j (viewC c₀ n₀ (commits h₁)) s'.folds Gd)).mono
        (fun h hp ↦ by obtain ⟨rfl, hp⟩ := hp; exact hp) (fun _ _ hp ↦ ⟨hl, hp⟩)
        le_rfl le_rfl le_rfl)
      (fun hl ↦ Spec.dead.mono (fun h hp ↦ by obtain ⟨rfl, hp⟩ := hp; exact hl hp.2.1)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).mono
    (fun _ h ↦ h)
    (fun a h hp ↦ by
      obtain ⟨h₁, hpre, hl, hp⟩ := hp
      rwa [gdNext_stable _ _ _ _ _ hpre hl] at hp) le_rfl le_rfl le_rfl

/-- **The final level up to the residual**: the fold rounds (`foldRoundsSpecR`), then the
residual, after which every run is good (`GoodRes`) or in the residual's doom (`ResC`). -/
noncomputable def finPrefixSpecR {i pre : ℕ} {level : Whir.Level} (hw : IsMultiaffine μ w)
    (hℓ₀ : ℓ₀ ≤ μ) (hεF : eFold (codes i) level.fold ≤ εmax) (hT : T ≤ εmax)
    (Gd : Set (Column μ)) (s : WhirStateT) :
    Spec (whirPrefixJ μ per c₀ n₀ g i [level] s)
      (fun h ↦ LevelPreR μ ℓ₀ w i (codes i) level.fold pre Gd s (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s.folds <+: a.1.1.folds ∧ PostR μ ℓ₀ w codes c₀ n₀ i pre [level] Gd a h)
      εmax εmax T :=
  (((specRetFact (R := fun r ↦ s.folds <+: r.1.folds)
      (foldRoundsSpecR μ ℓ₀ w i (codes i) level.fold pre Gd (viewC c₀ n₀)
        (fun cs ↦ ShapeOK i (codes i) level.fold (viewC c₀ n₀ cs)) hw hℓ₀ hεF level.fold s [])
      fun ha ↦ foldRoundsT_folds_prefix _ _ _ ha).bind' fun r ↦
    specCases (s.folds <+: r.1.folds)
      (fun hr ↦ Spec.congr (p := (readScalars (2 ^ (μ - r.1.folds.length) - 1 + 1)).bind
          fun res ↦ VerifierProgram.ret (r, res))
        (by rw [Nat.sub_add_cancel Nat.one_le_two_pow])
        (((readNInvSucc (fun cs ↦ AfterFoldR μ ℓ₀ w i (codes i) level.fold pre Gd r
            (viewC c₀ n₀ cs)) (T := T) hT (2 ^ (μ - r.1.folds.length) - 1)).bind fun res ↦
          (Spec.ret (Post := fun a h ↦ s.folds <+: a.1.1.folds ∧
              PostR μ ℓ₀ w codes c₀ n₀ i pre [level] Gd a h) (εmax := εmax) (T := T)
              (r, res)).mono
            (fun _ hp ↦ ⟨hr, goodRes_or_resC hp.2
              (by rw [hp.1, Nat.sub_add_cancel Nat.one_le_two_pow])⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
          (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl))
      (fun hr ↦ Spec.dead.mono (fun _ hp ↦ hr hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).mono
    (fun _ hp ↦ ⟨⟨hp.1, hp.2⟩, by simp⟩) (fun _ _ h ↦ h) le_rfl hεF le_rfl).congr
    (whirPrefixJ_one μ per c₀ n₀ g i level s).symm

/-- **The levels' specification up to the residual, relativised.** -/
noncomputable def levelsSpecR (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) (hc : c₀ < n₀)
    (hper : 1 ≤ per) (hg : g ≤ 192) (hT : T ≤ εmax) :
    (levels : List Whir.Level) → (i pre : ℕ) → LadderArithJ μ per codes i pre levels →
      levelEpsJ codes g i levels ≤ εmax → (Gd : Set (Column μ)) → (s : WhirStateT) →
      Spec (whirPrefixJ μ per c₀ n₀ g i levels s)
        (fun h ↦ LevelPreRL μ codes ℓ₀ w i pre levels Gd s (viewC c₀ n₀ (commits h)))
        (fun a h ↦ s.folds <+: a.1.1.folds ∧ PostR μ ℓ₀ w codes c₀ n₀ i pre levels Gd a h)
        εmax εmax T
  | [], i, pre, _, _, Gd, s => (Spec.fail (Pre := fun h ↦ LevelPreRL μ codes ℓ₀ w i pre [] Gd s
        (viewC c₀ n₀ (commits h)))
      (Post := fun a h ↦ s.folds <+: a.1.1.folds ∧ PostR μ ℓ₀ w codes c₀ n₀ i pre [] Gd a h)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  | [_], _, _, _, hε, Gd, s => finPrefixSpecR hw hℓ₀ ((le_max_left _ _).trans hε) hT Gd s
  | level :: next :: rest, i, pre, hA, hε, Gd, s =>
    midSpecR ⟨hw, hℓ₀, hA.1, by
        have := hA.2.2.2.2.2
        cases rest <;> exact this.1, hA.2.1, by
        have := hA.2.2.2.2.2
        cases rest <;> exact this.2.1, hc, hper, hA.2.2.2.2.1⟩ hg
      ((le_max_left _ _).trans ((le_max_left _ _).trans hε))
      ((le_max_right _ _).trans ((le_max_left _ _).trans hε)) hA.2.2.1 hA.2.2.2.1
      ((le_max_left _ _).trans ((le_max_right _ _).trans hε))
      (fun s' ↦ nextSpecR fun Gd' ↦ levelsSpecR hw hℓ₀ hc hper hg hT (next :: rest) (i + 1)
        (pre + level.fold) hA.2.2.2.2.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hε))
        Gd' s') s

/-! ## The stacked opening -/

open Classical in
/-- **The stacked opening up to the residual, relativised.** From `StackedPreR` (every candidate
of the root that is not good violates one of the `J` claims), the batching challenge escapes with
probability at most `eBatch J P₀ = (J − 1)·L₀/|E|`, every later group at most
`εmax ≥ whirEpsJ codes g levels`, and a return in doom (the batching challenge `ρ`, the final
level's fold state and the residual) has `PostR` for the good root set: the residual is good or in
its doom `ResC`. The follower's allowance is the final query group's escape `finLeadJ`. -/
noncomputable def stackedPrefixSpecR {cfg : WhirConfig} {level : Whir.Level}
    {rest : List Whir.Level} (Good : Column cfg.μ → Prop) (claims : List StackClaim)
    (hcl : ∀ c ∈ claims, IsMultiaffine cfg.μ c.1) (hc : cfg.levels = level :: rest)
    (hℓ : level.fold = laneBits) (hμ : laneBits ≤ cfg.μ) (hκ₀ : (codes 0).κ = cfg.μ - laneBits)
    (hcn : cfg.c₀ < cfg.n₀) (hper : 1 ≤ cfg.per) (hg : cfg.grind ≤ 192)
    (hA : LadderArithJ cfg.μ cfg.per codes 0 0 cfg.levels)
    (hε : whirEpsJ codes cfg.grind cfg.levels ≤ εmax) :
    Spec (stackPrefixJ cfg claims)
      (fun h ↦ StackedPreR cfg.toUdConfig (codes 0) Good claims (commits h))
      (fun x h ↦ PostR cfg.μ laneBits
        (fun point ↦ dot (powers x.1 claims.length) (claims.map fun c ↦ c.1 point)) codes
        cfg.c₀ cfg.n₀ 0 0 cfg.levels (gdRoot (codes 0) Good (viewC cfg.c₀ cfg.n₀ (commits h)))
        x.2 h)
      εmax (eBatch claims.length (codes 0)) (finLeadJ codes cfg.grind 0 cfg.levels) := by
  have S0 : Spec VerifierProgram.sampleChallenge
      (fun h ↦ StackedPreR cfg.toUdConfig (codes 0) Good claims (commits h))
      (fun ρ h ↦ WhirPreR cfg.toUdConfig (codes 0) Good
        (fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point))
        (dot (powers ρ claims.length) (claims.map (·.2))) (commits h)) εmax
      (eBatch claims.length (codes 0) + 0) 0 :=
    Spec.sampleE (eBatch claims.length (codes 0)) fun h₀ hp ↦ by
      have hb := card_batch_bad_le_R (codes 0) hκ₀ rfl hμ Good claims _ hp.2.2.2
      rw [eBatch, ENNReal.div_eq_inv_mul]
      refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((Finset.card_le_card fun ρ hρ ↦ ?_).trans
        (hb.trans (le_of_eq (mul_comm _ _)))))
      rw [Finset.mem_filter] at hρ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hρ2 := hρ.2
      simp only [commits_sample] at hρ2
      by_contra hno
      exact hρ2 ⟨hp.1, hp.2.1, hp.2.2.1, fun q hq hng hh ↦ hno ⟨q, hq, hng, hh⟩⟩
  have hT : finLeadJ codes cfg.grind 0 cfg.levels ≤ εmax := finLeadJ_le 0 cfg.levels hε
  have F0 := fun ρ : E ↦
    (roundPolyInv (WhirPreR cfg.toUdConfig (codes 0) Good
        (fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point))
        (dot (powers ρ claims.length) (claims.map (·.2))))
        (dot (powers ρ claims.length) (claims.map (·.2))) (T := εmax) le_rfl).bind' fun quad ↦
      (specAnchor (Q := fun h₁ a h ↦ viewC cfg.c₀ cfg.n₀ (commits h₁) ≠ [] ∧
          (([] : List E) <+: a.1.1.folds ∧ PostR cfg.μ laneBits
            (fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point)) codes
            cfg.c₀ cfg.n₀ 0 0 cfg.levels
            (gdRoot (codes 0) Good (viewC cfg.c₀ cfg.n₀ (commits h₁))) a h)) fun h₁ ↦
        specCases (viewC cfg.c₀ cfg.n₀ (commits h₁) ≠ [])
          (fun hne ↦ (levelsSpecR (ℓ₀ := laneBits)
              (w := fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point))
              (isMultiaffine_batched claims hcl ρ) hμ hcn hper hg hT cfg.levels 0 0 hA hε
              (gdRoot (codes 0) Good (viewC cfg.c₀ cfg.n₀ (commits h₁)))
              ⟨dot (powers ρ claims.length) (claims.map (·.2)), quad, [], []⟩).mono
            (fun h hp ↦ by
              obtain ⟨rfl, hq, hpre⟩ := hp
              rw [hc]
              show LevelPreR cfg.μ laneBits _ 0 (codes 0) level.fold 0 _ _ _
              rw [hℓ]
              exact levelPre_zeroR (codes 0) hκ₀ hμ Good _ _ quad _ hpre hq)
            (fun _ _ hp ↦ ⟨hne, hp⟩) le_rfl le_rfl le_rfl)
          (fun hne ↦ Spec.dead.mono (fun h hp ↦ by
              obtain ⟨rfl, -, hpre⟩ := hp
              exact hne (viewC_ne_nil (le_of_eq hpre.2.1.symm)))
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun a ↦
        (Spec.ret (Post := fun x h ↦ PostR cfg.μ laneBits
          (fun point ↦ dot (powers x.1 claims.length) (claims.map fun c ↦ c.1 point)) codes
          cfg.c₀ cfg.n₀ 0 0 cfg.levels (gdRoot (codes 0) Good (viewC cfg.c₀ cfg.n₀ (commits h)))
          x.2 h) (εmax := εmax) (T := finLeadJ codes cfg.grind 0 cfg.levels) (ρ, a)).mono
          (fun h hp ↦ by
            obtain ⟨h₁, hpre, hne, -, hp⟩ := hp
            rwa [gdRoot_stable _ _ hpre hne] at hp)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  exact (Spec.bind S0 F0).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

/-! ## The instance at J2's `C_rec` -/

/-- **J2's `C_rec` opening up to the residual, relativised** (`cfgRec20J`: `μ = 19`, levels
`(6, 3, 77)`, `(3, 3, 77)`, `g = 14`, root `1` of `2`), `εmax = 2^-128`; the follower's allowance is
the final level's query escape `2^-14·eQueryFinal(codesRec20J 1, 77)`. -/
noncomputable def stackedPrefixRec20JSpec (Good : Column cfgRec20J.μ → Prop)
    (claims : List StackClaim) (hcl : ∀ c ∈ claims, IsMultiaffine cfgRec20J.μ c.1) :
    Spec (stackPrefixJ cfgRec20J claims)
      (fun h ↦ StackedPreR cfgRec20J.toUdConfig (codesRec20J 0) Good claims (commits h))
      (fun x h ↦ PostR cfgRec20J.μ laneBits
        (fun point ↦ dot (powers x.1 claims.length) (claims.map fun c ↦ c.1 point)) codesRec20J
        cfgRec20J.c₀ cfgRec20J.n₀ 0 0 cfgRec20J.levels
        (gdRoot (codesRec20J 0) Good (viewC cfgRec20J.c₀ cfgRec20J.n₀ (commits h))) x.2 h)
      ((2 : ENNReal)⁻¹ ^ 128) (eBatch claims.length (codesRec20J 0))
      ((2 : ENNReal)⁻¹ ^ 14 * eQueryFinal (codesRec20J 1) 77) :=
  stackedPrefixSpecR Good claims hcl rfl rfl (by norm_num [cfgRec20J]) rfl
    (by norm_num [cfgRec20J]) (by norm_num [cfgRec20J]) (by norm_num [cfgRec20J])
    ladderArith_rec20J (le_of_add_margin whirEps_rec20J)

end
end LeanVM.Protocol.Whir.Sound
