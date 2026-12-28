-- New for L14 (the slack package on shape B, B_OOD2 and B_FRAC): a WHIR level's interface with two OOD points from
-- one ground group of `2(ko + 1)` draws (`z` the first `ko + 1`, `z'` the rest, `Lvm6WhirOod2.ood2Split`), both
-- answers `y, y'` read, the glue `λ¹, λ²` for the OOD claims and `λ^(k+3)` for the queries (`glued2`, `gluedC2`),
-- the OOD and query groups at thresholds. `Lvm6WhirLevel.tailP`/`tailSpecJ` and `Lvm6WhirGW.tailSpecU` with the pair
-- group's escape `eOod2T` and the query group's `eQry2T` (`Lvm6WhirNumT`).
import Lvm6WhirSR

/-!
# A level's interface with two OOD points (B_OOD2)

* `TailOut2`: the interface's output (high part, `z, z'`, `y, y'`, positions, `λ`, the queried values).
* `tailP2 L I ht wd i TO TQ vals`: the high part, the next commitment, a bind, the pair group (threshold `TO`,
  `2(ko + 1)` values), `y`, `y'`, the query group (threshold `TQ`), the openings.
* `tailPost2`; **`tailSpecJ2`** (doom: from `TViol` for the folded word at `A` to `TViol` for the next word at `A'`
  with `glued2`/`gluedC2` and `nextB`; escapes `eOod2T L TO L'`, `eQry2T L TQ L' A`).
* `TailBack2`, **`card_tbad2_le`** (no doom: `card_qryBad2_le`'s count), `qry2b_escape_le`; `TailBackP2`,
  `TailFacts2`, **`tailSpecU2`** (unconditional: from `i + 1` commitments, `i + 2` and `TailFacts2`).
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The interface's output with two OOD points. -/
structure TailOut2 (F : Type) (ko t n : ℕ) where
  hi : List F
  z : Fin (ko + 1) → F
  z' : Fin (ko + 1) → F
  y : F
  y' : F
  ps : Fin t → Fin n
  lam : F
  cSum : F

/-- Glued claim with committed scalar query combination `cSum = ∑ k, lam^(k+3) * c k`. -/
def gluedCSum (σ y y' lam cSum : F) : F :=
  σ + lam * y + lam ^ 2 * y' + cSum

omit [Fintype F] [DecidableEq F] in
theorem gluedCSum_eq {t : ℕ} (σ y y' lam : F) (c : Fin t → F) :
    gluedCSum σ y y' lam (∑ k : Fin t, lam ^ ((k : ℕ) + 3) * c k) = gluedC2 σ y y' lam c := rfl

section Trans

variable {n n' m' : ℕ} (L : TailIface F n n' m')

/-- **The transition fact** at a level's query group `(v, λ)` (F-X6b-3): every member `U` of the next level's
list (degree `≤ d'`, agreement `≥ A'` with the next word `g`) satisfying the glued claim has a zero discrepancy
(`W (φ U) = σ`, `ood z U = y`, `φ U` = `f − hp` at the positions) and its candidate `cand hi U` agrees with the
folded word `f` on `≥ A` columns. -/
def TailBack2 (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (A A' : ℕ) (hi : List F)
    (z z' : Fin (L.ko + 1) → F) (v : Fin (L.kq + 1) → F) (lam : F) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d',
    glued2 L W z z' lam (L.pos v) U = gluedC2 σ y y' lam (qVals L f hi (L.pos v)) →
    coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U = 0 ∧
      A ≤ (agree L.dom (L.cand hi U) f).card

open Classical in
/-- **The transition's bad values** (no doom; the OOD group's `OodOK` only): at most `card_qryBad_le`'s count. A
member with a nonzero discrepancy has at most `t + 2` roots `λ`; members with zero discrepancy share the OOD
value, hence (`OodOK`) the message and the candidate, so the positions of a bad pair all fall in one agreement
set of size `< A`. -/
theorem card_tbad2_le (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (A A' : ℕ) (hi : List F)
    (z z' : Fin (L.ko + 1) → F) (hood : OodOK2 L z z' g A') (hgap : n' * L.d' < A' * A') :
    ((univ.filter fun u : Fin (L.kq + 2) → F ↦
        ¬ TailBack2 L f g W σ y y' A A' hi z z' (Fin.init u) (u (Fin.last _))).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
        Fintype.card F * ((Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) *
          (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t) := by
  set Ls := tupleList L.dom' g A' L.d'
  set co := fun (v : Fin (L.kq + 1) → F) (U : Tup F m') ↦
    coefQ2 L W σ y y' z z' (L.pos v) (qVals L f hi (L.pos v)) U
  let PosBad : (Fin (L.kq + 1) → F) → Prop := fun v ↦
    ∃ U ∈ Ls, co v U = 0 ∧ (agree L.dom (L.cand hi U) f).card < A
  have hwit : ∀ v lam, ¬ TailBack2 L f g W σ y y' A A' hi z z' v lam →
      ∃ U ∈ Ls, ∑ j : Fin (L.t + 3), co v U j * lam ^ (j : ℕ) = 0 ∧
        ¬ (co v U = 0 ∧ A ≤ (agree L.dom (L.cand hi U) f).card) := by
    intro v lam hb
    simp only [TailBack2, not_forall, exists_prop] at hb
    obtain ⟨U, hU, he, hn⟩ := hb
    exact ⟨U, hU, by rw [← glued2_sub, he, sub_self], hn⟩
  have hlam : ∀ v, ((univ.filter fun lam ↦ ¬ TailBack2 L f g W σ y y' A A' hi z z' v lam).card : ℝ≥0∞) ≤
      (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) + (if PosBad v then (Fintype.card F : ℝ≥0∞) else 0) := by
    intro v
    let R : Tup F m' → Finset F := fun U ↦
      univ.filter fun lam ↦ ∑ j : Fin (L.t + 3), co v U j * lam ^ (j : ℕ) = 0
    have hsub : (univ.filter fun lam ↦ ¬ TailBack2 L f g W σ y y' A A' hi z z' v lam) ⊆
        ((Ls.filter fun U ↦ co v U ≠ 0).biUnion R) ∪ (if PosBad v then univ else ∅) := by
      intro lam hl
      obtain ⟨U, hU, hz, hn⟩ := hwit v lam (Finset.mem_filter.mp hl).2
      by_cases hc : co v U = 0
      · have hp : PosBad v := ⟨U, hU, hc, by
          by_contra hlt
          exact hn ⟨hc, by omega⟩⟩
        simp [hp]
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hc⟩, ?_⟩)
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hz
    have hR : ∀ U ∈ Ls.filter fun U ↦ co v U ≠ 0, (R U).card ≤ L.t + 2 := by
      intro U hU
      have hne : ∃ j, co v U j ≠ 0 := by
        by_contra hall
        simp only [not_exists, ne_eq, not_not] at hall
        exact (Finset.mem_filter.mp hU).2 (funext hall)
      exact LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le (co v U) hne
    have h1 : ((Ls.filter fun U ↦ co v U ≠ 0).biUnion R).card ≤ (L.t + 2) * jl n' A' L.d' :=
      calc _ ≤ ∑ U ∈ Ls.filter fun U ↦ co v U ≠ 0, (R U).card := Finset.card_biUnion_le
        _ ≤ ∑ _U ∈ Ls.filter fun U ↦ co v U ≠ 0, (L.t + 2) := Finset.sum_le_sum hR
        _ = (Ls.filter fun U ↦ co v U ≠ 0).card * (L.t + 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ jl n' A' L.d' * (L.t + 2) := Nat.mul_le_mul_right _
            ((Finset.card_filter_le _ _).trans (card_tupleList_le_jl L.dom' g A' L.d' hgap))
        _ = _ := by ring
    calc ((univ.filter fun lam ↦ ¬ TailBack2 L f g W σ y y' A A' hi z z' v lam).card : ℝ≥0∞)
        ≤ (((Ls.filter fun U ↦ co v U ≠ 0).biUnion R ∪ (if PosBad v then univ else ∅)).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (((Ls.filter fun U ↦ co v U ≠ 0).biUnion R).card : ℝ≥0∞) +
            ((if PosBad v then univ else ∅ : Finset F).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ _ := add_le_add (by exact_mod_cast h1) (by split_ifs <;> simp)
  have hpos : ((univ.filter PosBad).card : ℝ≥0∞) ≤
      (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t := by
    by_cases h0 : ∃ U₀ ∈ Ls, L.ood z U₀ = y ∧ L.ood z' U₀ = y' ∧ (agree L.dom (L.cand hi U₀) f).card < A
    · obtain ⟨U₀, hU₀, hy₀, hy₀', hlt₀⟩ := h0
      set S := agree L.dom (L.cand hi U₀) f
      have hS : S.card ≤ A - 1 := by omega
      have hsub : univ.filter PosBad ⊆ univ.filter fun v ↦ ∀ k, L.pos v k ∈ S := by
        intro v hv'
        obtain ⟨U, hU, hc, -⟩ := (Finset.mem_filter.mp hv').2
        have hkey : L.key U = L.key U₀ := by
          by_contra hk
          have h1 := congrFun hc (Fin.succ 0)
          have h2 := congrFun hc (Fin.succ (Fin.succ 0))
          simp only [co, coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at h1 h2
          rcases hood U hU U₀ hU₀ hk with h | h
          · exact h (h1.trans hy₀.symm)
          · exact h (h2.trans hy₀'.symm)
        have hφ := L.φ_key U U₀ hkey
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro k
        have := congrFun hc k.succ.succ.succ
        simp only [co, coefQ2, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, qVals, evx,
          LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [mem_agree0]
        simp only [TailIface.cand, Pi.add_apply, Polynomial.eval_add, ← hφ, this]
        ring
      calc ((univ.filter PosBad).card : ℝ≥0∞)
          ≤ ((univ.filter fun v ↦ ∀ k, L.pos v k ∈ S).card : ℝ≥0∞) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * ((S.card : ℝ≥0∞) / n) ^ L.t := L.card_pos S
        _ ≤ _ := by gcongr
    · have : univ.filter PosBad = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun v _ ⟨U, hU, hc, hlt⟩ ↦ h0 ⟨U, hU, ?_, ?_, hlt⟩
        · have := congrFun hc (Fin.succ 0)
          simpa [co, coefQ2, sub_eq_zero] using this
        · have := congrFun hc (Fin.succ (Fin.succ 0))
          simp only [co, coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at this
          exact this
      rw [this]
      simp
  have hsplit : (univ.filter fun u : Fin (L.kq + 2) → F ↦
        ¬ TailBack2 L f g W σ y y' A A' hi z z' (Fin.init u) (u (Fin.last _))).card =
      ∑ v : Fin (L.kq + 1) → F, (univ.filter fun lam ↦ ¬ TailBack2 L f g W σ y y' A A' hi z z' v lam).card := by
    rw [Finset.card_filter, ← (Fin.snocEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp [Fin.snocEquiv, Fin.init_snoc, Fin.snoc_last]
  rw [hsplit, Nat.cast_sum]
  calc ∑ v : Fin (L.kq + 1) → F,
        ((univ.filter fun lam ↦ ¬ TailBack2 L f g W σ y y' A A' hi z z' v lam).card : ℝ≥0∞)
      ≤ ∑ v : Fin (L.kq + 1) → F, ((((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
          (if PosBad v then (Fintype.card F : ℝ≥0∞) else 0)) := Finset.sum_le_sum fun v _ ↦ hlam v
    _ = (Fintype.card F : ℝ≥0∞) ^ (L.kq + 1) * (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞) +
          Fintype.card F * ((univ.filter PosBad).card : ℝ≥0∞) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_comm (Fintype.card F : ℝ≥0∞)]
        push_cast
        ring
    _ ≤ _ := by gcongr

open Classical in
/-- **The transition's escape at threshold `T`** (`card_tbad2_le` as a probability): at most `eQry2T`. -/
theorem qry2b_escape_le (T : ℕ) (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (A A' : ℕ)
    (hi : List F) (z z' : Fin (L.ko + 1) → F) (hood : OodOK2 L z z' g A') (hgap : n' * L.d' < A' * A') :
    thrP T * (((univ.filter fun u : Fin (L.kq + 2) → F ↦
        ¬ TailBack2 L f g W σ y y' A A' hi z z' (Fin.init u) (u (Fin.last _))).card : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) ^ (L.kq + 2)) ≤ eQry2T L T (jl n' A' L.d') A := by
  rw [eQry2T]
  refine mul_le_mul' le_rfl ?_
  have hq := card_pos_ne F
  have hq' : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc := card_tbad2_le L f g W σ y y' A A' hi z z' hood hgap
  set q := (Fintype.card F : ℝ≥0∞)
  set X := (((L.t + 2) * jl n' A' L.d' : ℕ) : ℝ≥0∞)
  set Y := (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ L.t
  have hP : q ^ (L.kq + 2) = q ^ (L.kq + 1) * q := pow_succ _ _
  have hP0 : q ^ (L.kq + 1) ≠ 0 := pow_ne_zero _ hq
  have hPt : q ^ (L.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top hq'
  calc _ ≤ (q ^ (L.kq + 1) * X + q * (q ^ (L.kq + 1) * Y)) / q ^ (L.kq + 2) := by gcongr
    _ = q ^ (L.kq + 1) * X / (q ^ (L.kq + 1) * q) + (q ^ (L.kq + 1) * q) * Y / (q ^ (L.kq + 1) * q) := by
      rw [ENNReal.add_div, hP]; ring_nf
    _ = X / q + Y := by
      rw [ENNReal.mul_div_mul_left _ _ hP0 hPt, mul_comm (q ^ (L.kq + 1) * q) Y,
        ENNReal.mul_div_cancel_right (mul_ne_zero hP0 hq) (ENNReal.mul_ne_top hPt hq')]

/-- `TailBack2` at the positions `ps`, `λ`, and committed query combination `cSum`. -/
def TailBackP2 (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (A A' : ℕ) (hi : List F)
    (z z' : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n) (lam cSum : F) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d', glued2 L W z z' lam ps U = gluedCSum σ y y' lam cSum →
    W (L.φ U) = σ ∧ A ≤ (agree L.dom (L.cand hi U) f).card

/-- **A two-point transition's facts** on the tail's output: two-point OOD separation of the next list and
`TailBackP2` at the verifier's committed query combination `o.cSum`. -/
def TailFacts2 (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ)
    (o : TailOut2 F L.ko L.t n) : Prop :=
  OodOK2 L o.z o.z' g A' ∧ TailBackP2 L f g W σ o.y o.y' A A' o.hi o.z o.z' o.ps o.lam o.cSum

end Trans

section Prog

variable {n n' m' : ℕ} (L : TailIface F n n' m') (I : ChalIfaceT F)

/-- **A level's interface with two OOD points** (the prover's `opening_level_b` under B_OOD2 + MCHG `cSum` binding):
the high part, the next commitment `(ht, wd)`, a bind, the pair group at threshold `TO` (`2(ko + 1)` values: `z`, then
`z'`), both values, the query message at threshold `TQ` (positions, then `λ`), the openings of commitment `i`, then
the committed scalar combination `cSum` (`readF` + `require`) binding the next level's claim into Fiat-Shamir. -/
def tailP2 (ht wd i TO TQ : ℕ) (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F) :
    VerifierProgram (TailOut2 F L.ko L.t n) :=
  readFs I.toChalIface L.nh >>= fun hi ↦ VerifierProgram.readCommitment ht wd >>= fun _ ↦ I.sep >>= fun _ ↦
  I.grpT TO ((L.ko + 1) + L.ko) >>= fun zv ↦ readF I.toChalIface >>= fun y ↦ readF I.toChalIface >>= fun y' ↦
  (I.grpT TQ (L.kq + 1) >>= fun qv ↦
    queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)) >>= fun rows ↦
    pure (qv, rows)) >>= fun qr ↦
  readF I.toChalIface >>= fun cSum ↦
  VerifierProgram.require (cSum = ∑ k : Fin L.t, (qLam L qr.1) ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k) >>= fun _ ↦
  pure ⟨hi, (ood2Split L (gv zv)).1, (ood2Split L (gv zv)).2, y, y', qPos L qr.1, qLam L qr.1, cSum⟩

/-- The doom at the end of the interface: the next level's, with the two-point glue. -/
def tailPost2 (cur : List (ℕ × ℕ × Word) → Wd F n 0) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ) (B : List (ℕ × ℕ × Word) → Tup F 0 → Prop)
    (o : TailOut2 F L.ko L.t n) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol L.dom' (nxt cs) (glued2 L W o.z o.z' o.lam o.ps) (gluedCSum σ o.y o.y' o.lam o.cSum) A' L.d'
    (nextB L A (cur cs) (B cs) o.hi)

variable {εmax : ℝ≥0∞}

/-- **A WHIR level's interface with two OOD points, keeping its frame** (`tailSpecJ` with the pair group): from the
descent invariant for the folded word `cur` at `(A, d)`, the program returns with the descent invariant for the
next word `nxt` at `(A', d')`, `glued2`/`gluedC2` and `nextB`; the pair group escapes within `eOod2T L TO L'`, the
query message within `eQry2T L TQ L' A`, `L' = jl n' A' d'`. Lead `0`. -/
noncomputable def tailSpecJ2 (ht wd i TO TQ : ℕ) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F)
    (Rd : List (ℕ × ℕ × Word) → Prop) (cur : List (ℕ × ℕ × Word) → Wd F n 0)
    (nxt : List (ℕ × ℕ × Word) → Wd F n' m') (W : Tup F 0 →ₗ[F] F)
    (hWH : ∀ hi, W (L.hp hi) = 0) (σ : F) (A A' : ℕ)
    (B : List (ℕ × ℕ × Word) → Tup F 0 → Prop)
    (hstab : ∀ cs c, cs.length = i + 1 → Rd cs →
      cur (cs ++ [c]) = cur cs ∧ B (cs ++ [c]) = B cs ∧ Rd (cs ++ [c]))
    (hread : ∀ h, (commits h).length = i + 2 → Rd (commits h) → ∀ ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
        vals hi ps rows = fun k ↦ cur (commits h) lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOod2T L TO (jl n' A' L.d') < 1) (heOT : eOod2T L TO (jl n' A' L.d') ≤ εmax)
    (heQ : eQry2T L TQ (jl n' A' L.d') A < 1) (heQT : eQry2T L TQ (jl n' A' L.d') A ≤ εmax) :
    Spec (tailP2 L I ht wd i TO TQ vals) (fun h ↦ tailPre L i Rd cur W σ A B (commits h))
      (fun o h ↦ ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
        tailPost2 L cur nxt W σ A A' B o (commits h)) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    cs.length = i + 2 ∧ Rd cs ∧ TViol L.dom (cur cs) W σ A L.d (B cs)
  unfold tailP2
  refine ((readFsSpec I.toChalIface (Inv := fun cs ↦ tailPre L i Rd cur W σ A B cs) (T := 0) h0 h0 L.nh).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun hi ↦ ?_
  refine (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) ht wd
    (fun h₀ word hP _ ↦ ?_) h0).bind' fun _ ↦ ?_
  · rw [commits_append_commit]
    obtain ⟨hl, hR, hT⟩ := hP
    obtain ⟨hc, hb, hr⟩ := hstab _ (ht, wd, word) hl hR
    exact ⟨by simp [hl], hr, by rw [hc, hb]; exact hT⟩
  refine (I.sepSpec D1 εmax 0).bind' fun _ ↦ ?_
  -- the pair OOD group
  refine ((I.grpSpecT TO ((L.ko + 1) + L.ko) hTO D1
    (fun u cs ↦ D1 cs ∧ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
    (eOod2T L TO (jl n' A' L.d')) heO fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heOT le_rfl
    le_rfl).bind' fun zv ↦ ?_
  · refine le_trans (grpTE_mono F (Q := fun u ↦ ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
      fun u hu h ↦ hu ⟨hI, h⟩) ?_
    rw [grpTE_eq]
    exact ood2_escape_le L TO (nxt cs) A' hgap
  set zz := ood2Split L (gv (k := (L.ko + 1) + (L.ko + 1)) zv)
  -- its two values
  refine ((readFSpec I.toChalIface (Inv := fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun y ↦ ?_
  refine ((readFSpec I.toChalIface (Inv := fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun y' ↦ ?_
  -- the query message and openings
  let PostQR : List F × List (List K) → List Ev → Prop := fun qr h ↦
    ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
      TViol L.dom' (nxt (commits h)) (glued2 L W zz.1 zz.2 (qLam L qr.1) (qPos L qr.1))
        (gluedC2 σ y y' (qLam L qr.1) (vals hi (qPos L qr.1) qr.2)) A' L.d'
        (nextB L A (cur (commits h)) (B (commits h)) hi)
  let Sqr : Spec (I.grpT TQ (L.kq + 1) >>= fun qv ↦
      queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)) >>= fun rows ↦ pure (qv, rows))
      (fun h ↦ D1 (commits h) ∧ OodOK2 L zz.1 zz.2 (nxt (commits h)) A') PostQR εmax 0 0 := by
    refine ((I.grpSpecT TQ (L.kq + 1) hTQ (fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A')
      (fun u cs ↦ D1 cs ∧ ¬ QBad2 L (cur cs) (nxt cs) W σ y y' A A' (B cs) hi zz.1 zz.2 (Fin.init u)
        (u (Fin.last (L.kq + 1)))) (eQry2T L TQ (jl n' A' L.d') A) heQ fun cs hI ↦ ?_).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) heQT le_rfl le_rfl).bind' fun qv ↦ ?_
    · refine le_trans (grpTE_mono F (Q := fun u ↦ QBad2 L (cur cs) (nxt cs) W σ y y' A A' (B cs) hi zz.1 zz.2
        (Fin.init u) (u (Fin.last (L.kq + 1)))) fun u hu ↦ ?_) ?_
      · by_contra hn
        exact hu ⟨hI.1, hn⟩
      · exact qry2_escape_le L TQ (cur cs) (nxt cs) W hWH σ y y' A A' (B cs) hi zz.1 zz.2 hI.1.2.2 hI.2 hgap
    · refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)))
        (Pre := fun h ↦ D1 (commits h) ∧ ¬ QBad2 L (cur (commits h)) (nxt (commits h)) W σ y y' A A'
          (B (commits h)) hi zz.1 zz.2 (Fin.init (gv (k := L.kq + 2) qv)) (gv (k := L.kq + 2) qv (Fin.last (L.kq + 1))))
        (Post := fun rows h ↦ PostQR (qv, rows) h) (T := 0)
        (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h)
        (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ Spec.ret (Post := PostQR) (qv, rows)
      unfold escRet
      rw [retExp_queryP]
      split
      · rename_i rows hans
        rw [List.append_nil] at hans
        have hv := hread h₀ hP.1.1 hP.1.2.1 (qPos L qv) rows hans hi
        have hpost : PostQR (qv, rows) (h₀ ++ [] ++ [Ev.query rows]) := by
          rw [List.append_nil]
          simp only [PostQR, commits_append_query]
          refine ⟨⟨hP.1.1, hP.1.2.1⟩, ?_⟩
          have hq := hP.2
          simp only [QBad2, not_not] at hq
          rw [hv]; exact hq
        simp only [List.append_nil] at hpost
        simp [hpost]
      · exact le_rfl
  refine Sqr.bind' fun qr ↦ ?_
  refine ((readFSpec I.toChalIface (Inv := fun cs ↦ (cs.length = i + 2 ∧ Rd cs) ∧
      TViol L.dom' (nxt cs) (glued2 L W zz.1 zz.2 (qLam L qr.1) (qPos L qr.1))
        (gluedC2 σ y y' (qLam L qr.1) (vals hi (qPos L qr.1) qr.2)) A' L.d'
        (nextB L A (cur cs) (B cs) hi)) h0).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cSum ↦ ?_
  refine (Spec.require (c := cSum = ∑ k : Fin L.t, (qLam L qr.1) ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k)
    (Post := fun _ h ↦ ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
      tailPost2 L cur nxt W σ A A' B ⟨hi, zz.1, zz.2, y, y', qPos L qr.1, qLam L qr.1, cSum⟩ (commits h))
    (fun _ hP hEq ↦ ⟨hP.1, by
      simp only [tailPost2]
      rw [hEq, gluedCSum_eq]
      exact hP.2⟩)).bind' fun _ ↦ ?_
  exact Spec.ret (Post := fun o h ↦ ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
    tailPost2 L cur nxt W σ A A' B o (commits h)) ⟨hi, zz.1, zz.2, y, y', qPos L qr.1, qLam L qr.1, cSum⟩

/-- **A two-point level's interface, unconditionally** (`tailSpecU` with the pair group): from `i + 1` commitments,
the tail returns with `i + 2` and `TailFacts2` for the folded word `cur` and the next word `nxt`; escapes
`eOod2T L TO L'`, `eQry2T L TQ L' A` (no doom). -/
noncomputable def tailSpecU2 (ht wd i TO TQ : ℕ) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F)
    (cur : List (ℕ × ℕ × Word) → Wd F n 0) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ)
    (hread : ∀ h, (commits h).length = i + 2 → ∀ ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
        vals hi ps rows = fun k ↦ cur (commits h) lane0 (ps k) - (L.hp hi lane0).eval (L.dom (ps k)))
    (hgap : n' * L.d' < A' * A')
    (heO : eOod2T L TO (jl n' A' L.d') < 1) (heOT : eOod2T L TO (jl n' A' L.d') ≤ εmax)
    (heQ : eQry2T L TQ (jl n' A' L.d') A < 1) (heQT : eQry2T L TQ (jl n' A' L.d') A ≤ εmax) :
    Spec (tailP2 L I ht wd i TO TQ vals) (fun h ↦ (commits h).length = i + 1)
      (fun o h ↦ (commits h).length = i + 2 ∧
        TailFacts2 L (cur (commits h)) (nxt (commits h)) W σ A A' o) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦ cs.length = i + 2
  unfold tailP2
  refine ((readFsSpec I.toChalIface (Inv := fun cs ↦ cs.length = i + 1) (T := 0) h0 h0 L.nh).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).bind' fun hi ↦ ?_
  refine (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) ht wd
    (fun h₀ word hP _ ↦ ?_) h0).bind' fun _ ↦ ?_
  · rw [commits_append_commit]
    simp [D1, hP]
  refine (I.sepSpec D1 εmax 0).bind' fun _ ↦ ?_
  refine ((I.grpSpecT TO ((L.ko + 1) + L.ko) hTO D1
    (fun u cs ↦ D1 cs ∧ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
    (eOod2T L TO (jl n' A' L.d')) heO fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heOT le_rfl
    le_rfl).bind' fun zv ↦ ?_
  · refine le_trans (grpTE_mono F (Q := fun u ↦ ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
      fun u hu h ↦ hu ⟨hI, h⟩) ?_
    rw [grpTE_eq]
    exact ood2_escape_le L TO (nxt cs) A' hgap
  set zz := ood2Split L (gv (k := (L.ko + 1) + (L.ko + 1)) zv)
  refine ((readFSpec I.toChalIface (Inv := fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun y ↦ ?_
  refine ((readFSpec I.toChalIface (Inv := fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun y' ↦ ?_
  let PostQR : List F × List (List K) → List Ev → Prop := fun qr h ↦
    (commits h).length = i + 2 ∧ OodOK2 L zz.1 zz.2 (nxt (commits h)) A' ∧
      TailBackP2 L (cur (commits h)) (nxt (commits h)) W σ y y' A A' hi zz.1 zz.2 (qPos L qr.1) (qLam L qr.1)
        (∑ k : Fin L.t, (qLam L qr.1) ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k)
  let Sqr : Spec (I.grpT TQ (L.kq + 1) >>= fun qv ↦
      queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)) >>= fun rows ↦ pure (qv, rows))
      (fun h ↦ D1 (commits h) ∧ OodOK2 L zz.1 zz.2 (nxt (commits h)) A') PostQR εmax 0 0 := by
    refine ((I.grpSpecT TQ (L.kq + 1) hTQ (fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A')
      (fun u cs ↦ (D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') ∧ TailBack2 L (cur cs) (nxt cs) W σ y y' A A' hi
        zz.1 zz.2 (Fin.init u) (u (Fin.last (L.kq + 1)))) (eQry2T L TQ (jl n' A' L.d') A) heQ fun cs hI ↦ ?_).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) heQT le_rfl le_rfl).bind' fun qv ↦ ?_
    · refine le_trans (grpTE_mono F (Q := fun u ↦ ¬ TailBack2 L (cur cs) (nxt cs) W σ y y' A A' hi zz.1 zz.2
        (Fin.init u) (u (Fin.last (L.kq + 1)))) fun u hu h ↦ hu ⟨hI, h⟩) ?_
      rw [grpTE_eq]
      exact qry2b_escape_le L TQ (cur cs) (nxt cs) W σ y y' A A' hi zz.1 zz.2 hI.2 hgap
    · refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)))
        (Pre := fun h ↦ (D1 (commits h) ∧ OodOK2 L zz.1 zz.2 (nxt (commits h)) A') ∧
          TailBack2 L (cur (commits h)) (nxt (commits h)) W σ y y' A A' hi zz.1 zz.2
            (Fin.init (gv (k := L.kq + 2) qv)) (gv (k := L.kq + 2) qv (Fin.last (L.kq + 1))))
        (Post := fun rows h ↦ PostQR (qv, rows) h) (T := 0)
        (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h)
        (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ Spec.ret (Post := PostQR) (qv, rows)
      unfold escRet
      rw [retExp_queryP]
      split
      · rename_i rows hans
        rw [List.append_nil] at hans
        have hv := hread h₀ hP.1.1 (qPos L qv) rows hans hi
        have hpost : PostQR (qv, rows) (h₀ ++ [] ++ [Ev.query rows]) := by
          rw [List.append_nil]
          simp only [PostQR, commits_append_query]
          refine ⟨hP.1.1, hP.1.2, fun U hU hgl ↦ ?_⟩
          rw [gluedCSum_eq, hv] at hgl
          obtain ⟨hq, hA⟩ := hP.2 U hU hgl
          have hq0 := congrFun hq 0
          simp only [coefQ2, Fin.cons_zero, Pi.zero_apply] at hq0
          exact ⟨sub_eq_zero.mp hq0, hA⟩
        simp only [List.append_nil] at hpost
        simp [hpost]
      · exact le_rfl
  refine Sqr.bind' fun qr ↦ ?_
  refine ((readFSpec I.toChalIface (Inv := fun cs ↦ cs.length = i + 2 ∧ OodOK2 L zz.1 zz.2 (nxt cs) A' ∧
      TailBackP2 L (cur cs) (nxt cs) W σ y y' A A' hi zz.1 zz.2 (qPos L qr.1) (qLam L qr.1)
        (∑ k : Fin L.t, (qLam L qr.1) ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k)) h0).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cSum ↦ ?_
  refine (Spec.require (c := cSum = ∑ k : Fin L.t, (qLam L qr.1) ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k)
    (Post := fun _ h ↦ (commits h).length = i + 2 ∧
      TailFacts2 L (cur (commits h)) (nxt (commits h)) W σ A A'
        ⟨hi, zz.1, zz.2, y, y', qPos L qr.1, qLam L qr.1, cSum⟩)
    (fun _ hP hEq ↦ ⟨hP.1, hP.2.1, by simp only [hEq]; exact hP.2.2⟩)).bind' fun _ ↦ ?_
  exact Spec.ret (Post := fun o h ↦ (commits h).length = i + 2 ∧
    TailFacts2 L (cur (commits h)) (nxt (commits h)) W σ A A' o)
    ⟨hi, zz.1, zz.2, y, y', qPos L qr.1, qLam L qr.1, cSum⟩

end Prog

/-! ## Adaptive Multi-Valued Opening Specifications (`AReachθ`, `ASpecAt`, `ASpecFam`) -/

section Adaptive

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound VerifierProgram Finset Lvm.E2V Lvm6 Lvm6.Params17BS
open scoped ENNReal

/-- Multi-valued row snapshot: per commitment `i` and leaf position `p`, the finite set of rows reachable
at the sample time. -/
abbrev Snap := ℕ → ℕ → Finset (List K)

/-- **Ambiguity budget**: per commitment index `i`, (positions with a non-canonical row, excess rows over
`2^ht`). Ordered pointwise (product order on `ℕ × ℕ`). -/
abbrev Amb := ℕ → ℕ × ℕ

/-- Validity of a snapshot `σ` relative to canonical commitments in `h` at ambiguity budget `θ`: every
reachable row has the committed width, at most `(θ i).1` positions of commitment `i` have any non-canonical
row, and total reachable rows across all `2^ht` positions is at most `2^ht + (θ i).2`. -/
def SnapOKθ (θ : Amb) (h : List Ev) (σ : Snap) : Prop :=
  ∀ (i ht wd : ℕ) (W : Word), (commits h)[i]? = some (ht, wd, W) →
    (∀ p r, r ∈ σ i p → r.length = wd) ∧
    ((Finset.range (2 ^ ht)).filter fun p => ∃ r ∈ σ i p, r ≠ W p).card ≤ (θ i).1 ∧
    (∑ p ∈ Finset.range (2 ^ ht), (σ i p).card) ≤ 2 ^ ht + (θ i).2

/-- Raising the budget keeps a snapshot valid. -/
theorem SnapOKθ.mono {θ θ' : Amb} (hθ : θ ≤ θ') {h : List Ev} {σ : Snap} (hσ : SnapOKθ θ h σ) :
    SnapOKθ θ' h σ := fun i ht wd W hc =>
  let ⟨h1, h2, h3⟩ := hσ i ht wd W hc
  ⟨h1, h2.trans (hθ i).1, h3.trans (Nat.add_le_add_left (hθ i).2 _)⟩

/-- Multi-valued opening consistency: opening `r < ps.length` of commitment `i` belongs to the snapshot
captured at draw `r / mchgDrawC i` of the current challenge group (or equals `W` if no snapshot exists). -/
def AnsOK (h : List Ev) (σs : List Snap) (i : ℕ) (ps : List ℕ) (rows : List (List K)) : Prop :=
  ∃ ht wd W, (commits h)[i]? = some (ht, wd, W) ∧
    rows.length = ps.length ∧
    ∀ (r : ℕ) (hr : r < ps.length),
      match σs[r / mchgDrawC i]? with
      | some σ => rows.getD r [] ∈ σ i (ps[r] % 2 ^ ht)
      | none => rows.getD r [] = W (ps[r] % 2 ^ ht)

/-- Adaptive multi-valued reachability of `p` from history `h₀` and open-group snapshots `σs₀`, with snapshots
valid at ambiguity budget `θ`. -/
inductive AReachθ (θ : Amb) {α : Type} (p : VerifierProgram α) (h₀ : List Ev) (σs₀ : List Snap) :
    List Ev → List Snap → Prop where
  | nil : AReachθ θ p h₀ σs₀ [] σs₀
  | read {l σs k} (x : E) : AReachθ θ p h₀ σs₀ l σs → p.after l = some (.read k) →
      AReachθ θ p h₀ σs₀ (l ++ [Ev.read x]) []
  | grind {l σs b k} : AReachθ θ p h₀ σs₀ l σs → p.after l = some (.grind b k) →
      AReachθ θ p h₀ σs₀ (l ++ [Ev.grind b]) []
  | commit {l σs ht w k} (word : Word) : AReachθ θ p h₀ σs₀ l σs → p.after l = some (.commit ht w k) →
      WellShaped w word → AReachθ θ p h₀ σs₀ (l ++ [Ev.commit ht w word]) []
  | sample {l σs k} (σ : Snap) (c : E) : AReachθ θ p h₀ σs₀ l σs → p.after l = some (.sample k) →
      SnapOKθ θ (h₀ ++ l) σ → AReachθ θ p h₀ σs₀ (l ++ [Ev.sample c]) (σs ++ [σ])
  | query {l σs i ps k rows} : AReachθ θ p h₀ σs₀ l σs → p.after l = some (.query i ps k) →
      AnsOK (h₀ ++ l) σs i ps rows → AReachθ θ p h₀ σs₀ (l ++ [Ev.query rows]) σs

/-- Raising the budget keeps a trace reachable. -/
theorem AReachθ.mono {θ θ' : Amb} (hθ : θ ≤ θ') {α : Type} {p : VerifierProgram α} {h₀ : List Ev}
    {σs₀ : List Snap} {l : List Ev} {σs : List Snap} (hr : AReachθ θ p h₀ σs₀ l σs) : AReachθ θ' p h₀ σs₀ l σs := by
  induction hr with
  | nil => exact .nil
  | read x _ ha ih => exact ih.read x ha
  | grind _ ha ih => exact ih.grind ha
  | commit word _ ha hw ih => exact ih.commit word ha hw
  | sample σ c _ ha hσ ih => exact ih.sample σ c ha (hσ.mono hθ)
  | query _ ha hans ih => exact ih.query ha hans

/-- Program contains no `.query` steps along any trace. -/
def NoQuery {α : Type} (p : VerifierProgram α) : Prop :=
  ∀ l i ps k, p.after l ≠ some (.query i ps k)

theorem AReachθ.toReach_of_noQuery {θ : Amb} {α : Type} {p : VerifierProgram α} (hno : NoQuery p)
    {h₀ : List Ev} {σs₀ l σs} (hr : AReachθ θ p h₀ σs₀ l σs) : p.Reach h₀ l := by
  induction hr with
  | nil => exact .nil
  | read x _ ha ih => exact .read x ih ha
  | grind _ ha ih => exact .grind ih ha
  | commit word _ ha hw ih => exact .commit word ih ha hw
  | sample _ c _ ha _ ih => exact .sample c ih ha
  | query _ ha _ _ => exact absurd ha (hno _ _ _ _)

theorem AReachθ.endsMove_snaps {θ : Amb} {α : Type} {p : VerifierProgram α} {h₀ : List Ev} {σs₀ l σs}
    (hr : AReachθ θ p h₀ σs₀ l σs) (hne : l ≠ []) (hm : EndsMove l) : σs = [] := by
  cases hr with
  | nil => exact absurd rfl hne
  | read _ _ _ => rfl
  | grind _ _ => rfl
  | commit _ _ _ _ => rfl
  | sample _ c _ _ _ =>
    simp [EndsMove] at hm
  | query _ _ _ =>
    simp [EndsMove] at hm

theorem AReachθ.bind_cases {θ : Amb} {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {h₀ : List Ev} {σs₀ l σs} (hr : AReachθ θ (p.bind f) h₀ σs₀ l σs) :
    (AReachθ θ p h₀ σs₀ l σs ∧ p.retSplit l = none) ∨
      ∃ a l₁ l₂ σs₁, l = l₁ ++ l₂ ∧ p.retSplit l = some (a, l₁, l₂) ∧
        AReachθ θ p h₀ σs₀ l₁ σs₁ ∧ p.after l₁ = some (.ret a) ∧ AReachθ θ (f a) (h₀ ++ l₁) σs₁ l₂ σs := by
  induction hr with
  | nil =>
    cases hp : p with
    | ret a =>
      right
      exact ⟨a, [], [], σs₀, rfl, by simp [VerifierProgram.retSplit], .nil, by simp [after], .nil⟩
    | _ =>
      left
      exact ⟨.nil, by simp [VerifierProgram.retSplit]⟩
  | @read l σs k x hr ha ih =>
    rcases ih with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp
      rw [ha'] at ha
      cases hpa : p.after l with
      | none => rw [hpa] at ha; simp at ha
      | some q =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q with
        | read k' =>
          have hrl : AReachθ θ p h₀ σs₀ (l ++ [Ev.read x]) [] := hrp.read x hpa
          cases hsp' : p.retSplit (l ++ [Ev.read x]) with
          | none => exact Or.inl ⟨hrl, rfl⟩
          | some res =>
            rcases res with ⟨a, l₁, l₂⟩
            obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p _ hsp'
            have hl₂ : l₂ = [] := by
              by_contra hne
              have hlt : l₁.length < (l ++ [Ev.read x]).length := by
                have hlen1 := congrArg List.length heq
                have hpos := List.length_pos_of_ne_nil hne
                simp only [List.length_append, List.length_singleton] at hlen1 ⊢; omega
              have hpre : l₁ <+: l := by
                have : l₁ = (l ++ [Ev.read x]).take l₁.length := by rw [heq, List.take_left]
                rw [this, List.take_append_of_le_length (by simp at hlt; omega)]
                exact List.take_prefix _ _
              obtain ⟨suf, hsuf⟩ := hpre
              have hsp_l := VerifierProgram.retSplit_eq_some_iff.mpr ⟨hsuf.symm, ha1⟩
              rw [hsp] at hsp_l; cases hsp_l
            subst hl₂; simp only [List.append_nil] at heq; subst heq
            exact Or.inr ⟨a, l ++ [Ev.read x], [], [], by simp, rfl, hrl, ha1, .nil⟩
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      have hsp' : p.retSplit (l₁ ++ (l₂ ++ [Ev.read x])) = some (a, l₁, l₂ ++ [Ev.read x]) :=
        VerifierProgram.retSplit_eq_some_iff.mpr ⟨rfl, ha1⟩
      rw [← List.append_assoc] at hsp'
      exact Or.inr ⟨a, l₁, l₂ ++ [Ev.read x], σs₁, by rw [List.append_assoc], hsp', hr1, ha1, hr2.read x ha⟩
  | @grind l σs b k hr ha ih =>
    rcases ih with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp
      rw [ha'] at ha
      cases hpa : p.after l with
      | none => rw [hpa] at ha; simp at ha
      | some q =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q with
        | grind b' k' =>
          simp only [VerifierProgram.bind, VerifierProgram.grind.injEq] at ha
          obtain ⟨rfl, -⟩ := ha
          have hrl : AReachθ θ p h₀ σs₀ (l ++ [Ev.grind b']) [] := hrp.grind hpa
          cases hsp' : p.retSplit (l ++ [Ev.grind b']) with
          | none => exact Or.inl ⟨hrl, rfl⟩
          | some res =>
            rcases res with ⟨a, l₁, l₂⟩
            obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p _ hsp'
            have hl₂ : l₂ = [] := by
              by_contra hne
              have hlt : l₁.length < (l ++ [Ev.grind b']).length := by
                have hlen1 := congrArg List.length heq
                have hpos := List.length_pos_of_ne_nil hne
                simp only [List.length_append, List.length_singleton] at hlen1 ⊢; omega
              have hpre : l₁ <+: l := by
                have : l₁ = (l ++ [Ev.grind b']).take l₁.length := by rw [heq, List.take_left]
                rw [this, List.take_append_of_le_length (by simp at hlt; omega)]
                exact List.take_prefix _ _
              obtain ⟨suf, hsuf⟩ := hpre
              have hsp_l := VerifierProgram.retSplit_eq_some_iff.mpr ⟨hsuf.symm, ha1⟩
              rw [hsp] at hsp_l; cases hsp_l
            subst hl₂; simp only [List.append_nil] at heq; subst heq
            exact Or.inr ⟨a, l ++ [Ev.grind b'], [], [], by simp, rfl, hrl, ha1, .nil⟩
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      have hsp' : p.retSplit (l₁ ++ (l₂ ++ [Ev.grind b])) = some (a, l₁, l₂ ++ [Ev.grind b]) :=
        VerifierProgram.retSplit_eq_some_iff.mpr ⟨rfl, ha1⟩
      rw [← List.append_assoc] at hsp'
      exact Or.inr ⟨a, l₁, l₂ ++ [Ev.grind b], σs₁, by rw [List.append_assoc], hsp', hr1, ha1, hr2.grind ha⟩
  | @commit l σs ht w k word hr ha hw ih =>
    rcases ih with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp
      rw [ha'] at ha
      cases hpa : p.after l with
      | none => rw [hpa] at ha; simp at ha
      | some q =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q with
        | commit ht' w' k' =>
          simp only [VerifierProgram.bind, VerifierProgram.commit.injEq] at ha
          obtain ⟨rfl, rfl, -⟩ := ha
          have hrl : AReachθ θ p h₀ σs₀ (l ++ [Ev.commit ht' w' word]) [] := hrp.commit word hpa hw
          cases hsp' : p.retSplit (l ++ [Ev.commit ht' w' word]) with
          | none => exact Or.inl ⟨hrl, rfl⟩
          | some res =>
            rcases res with ⟨a, l₁, l₂⟩
            obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p _ hsp'
            have hl₂ : l₂ = [] := by
              by_contra hne
              have hlt : l₁.length < (l ++ [Ev.commit ht' w' word]).length := by
                have hlen1 := congrArg List.length heq
                have hpos := List.length_pos_of_ne_nil hne
                simp only [List.length_append, List.length_singleton] at hlen1 ⊢; omega
              have hpre : l₁ <+: l := by
                have : l₁ = (l ++ [Ev.commit ht' w' word]).take l₁.length := by rw [heq, List.take_left]
                rw [this, List.take_append_of_le_length (by simp at hlt; omega)]
                exact List.take_prefix _ _
              obtain ⟨suf, hsuf⟩ := hpre
              have hsp_l := VerifierProgram.retSplit_eq_some_iff.mpr ⟨hsuf.symm, ha1⟩
              rw [hsp] at hsp_l; cases hsp_l
            subst hl₂; simp only [List.append_nil] at heq; subst heq
            exact Or.inr ⟨a, l ++ [Ev.commit ht' w' word], [], [], by simp, rfl, hrl, ha1, .nil⟩
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      have hsp' : p.retSplit (l₁ ++ (l₂ ++ [Ev.commit ht w word])) = some (a, l₁, l₂ ++ [Ev.commit ht w word]) :=
        VerifierProgram.retSplit_eq_some_iff.mpr ⟨rfl, ha1⟩
      rw [← List.append_assoc] at hsp'
      exact Or.inr ⟨a, l₁, l₂ ++ [Ev.commit ht w word], σs₁, by rw [List.append_assoc], hsp', hr1, ha1,
        hr2.commit word ha hw⟩
  | @sample l σs k σ c hr ha hσ ih =>
    rcases ih with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp
      rw [ha'] at ha
      cases hpa : p.after l with
      | none => rw [hpa] at ha; simp at ha
      | some q =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q with
        | sample k' =>
          have hrl : AReachθ θ p h₀ σs₀ (l ++ [Ev.sample c]) (σs ++ [σ]) := hrp.sample σ c hpa hσ
          cases hsp' : p.retSplit (l ++ [Ev.sample c]) with
          | none => exact Or.inl ⟨hrl, rfl⟩
          | some res =>
            rcases res with ⟨a, l₁, l₂⟩
            obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p _ hsp'
            have hl₂ : l₂ = [] := by
              by_contra hne
              have hlt : l₁.length < (l ++ [Ev.sample c]).length := by
                have hlen1 := congrArg List.length heq
                have hpos := List.length_pos_of_ne_nil hne
                simp only [List.length_append, List.length_singleton] at hlen1 ⊢; omega
              have hpre : l₁ <+: l := by
                have : l₁ = (l ++ [Ev.sample c]).take l₁.length := by rw [heq, List.take_left]
                rw [this, List.take_append_of_le_length (by simp at hlt; omega)]
                exact List.take_prefix _ _
              obtain ⟨suf, hsuf⟩ := hpre
              have hsp_l := VerifierProgram.retSplit_eq_some_iff.mpr ⟨hsuf.symm, ha1⟩
              rw [hsp] at hsp_l; cases hsp_l
            subst hl₂; simp only [List.append_nil] at heq; subst heq
            exact Or.inr ⟨a, l ++ [Ev.sample c], [], σs ++ [σ], by simp, rfl, hrl, ha1, .nil⟩
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      have hsp' : p.retSplit (l₁ ++ (l₂ ++ [Ev.sample c])) = some (a, l₁, l₂ ++ [Ev.sample c]) :=
        VerifierProgram.retSplit_eq_some_iff.mpr ⟨rfl, ha1⟩
      rw [← List.append_assoc] at hsp'
      rw [← List.append_assoc] at hσ
      exact Or.inr ⟨a, l₁, l₂ ++ [Ev.sample c], σs₁, by rw [List.append_assoc], hsp', hr1, ha1,
        hr2.sample σ c ha hσ⟩
  | @query l σs i ps k rows hr ha hans ih =>
    rcases ih with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp
      rw [ha'] at ha
      cases hpa : p.after l with
      | none => rw [hpa] at ha; simp at ha
      | some q =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q with
        | query i' ps' k' =>
          simp only [VerifierProgram.bind, VerifierProgram.query.injEq] at ha
          obtain ⟨rfl, rfl, -⟩ := ha
          have hrl : AReachθ θ p h₀ σs₀ (l ++ [Ev.query rows]) σs := hrp.query hpa hans
          cases hsp' : p.retSplit (l ++ [Ev.query rows]) with
          | none => exact Or.inl ⟨hrl, rfl⟩
          | some res =>
            rcases res with ⟨a, l₁, l₂⟩
            obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p _ hsp'
            have hl₂ : l₂ = [] := by
              by_contra hne
              have hlt : l₁.length < (l ++ [Ev.query rows]).length := by
                have hlen1 := congrArg List.length heq
                have hpos := List.length_pos_of_ne_nil hne
                simp only [List.length_append, List.length_singleton] at hlen1 ⊢; omega
              have hpre : l₁ <+: l := by
                have : l₁ = (l ++ [Ev.query rows]).take l₁.length := by rw [heq, List.take_left]
                rw [this, List.take_append_of_le_length (by simp at hlt; omega)]
                exact List.take_prefix _ _
              obtain ⟨suf, hsuf⟩ := hpre
              have hsp_l := VerifierProgram.retSplit_eq_some_iff.mpr ⟨hsuf.symm, ha1⟩
              rw [hsp] at hsp_l; cases hsp_l
            subst hl₂; simp only [List.append_nil] at heq; subst heq
            exact Or.inr ⟨a, l ++ [Ev.query rows], [], σs, by simp, rfl, hrl, ha1, .nil⟩
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      have hsp' : p.retSplit (l₁ ++ (l₂ ++ [Ev.query rows])) = some (a, l₁, l₂ ++ [Ev.query rows]) :=
        VerifierProgram.retSplit_eq_some_iff.mpr ⟨rfl, ha1⟩
      rw [← List.append_assoc] at hsp'
      rw [← List.append_assoc] at hans
      exact Or.inr ⟨a, l₁, l₂ ++ [Ev.query rows], σs₁, by rw [List.append_assoc], hsp', hr1, ha1,
        hr2.query ha hans⟩



/-- **Adaptive multi-valued specification** at budget `θ` (`ASpecAt θ`), lead `0` and tail `0` (for MCHG-Merkle).
The adversary chooses a valid snapshot `σ` (`SnapOKθ θ`) immediately before each `.sample`, and at each
`.query` may open any row list satisfying `AnsOK` against the snapshots of the current challenge group. -/
structure ASpecAt (θ : Amb) {α : Type} (p : VerifierProgram α) (Pre : List Ev → Prop)
    (Post : α → List Ev → Prop) (εmax : ENNReal) where
  D : List Ev → List Ev → List Snap → Prop
  V : List Ev → List Ev → List Snap → ENNReal
  le_one : ∀ h₀ l σs, V h₀ l σs ≤ 1
  start_D : ∀ h₀ σs₀, Pre h₀ → D h₀ [] σs₀
  start_V : ∀ h₀ σs₀, Pre h₀ → V h₀ [] σs₀ = 0
  read : ∀ {h₀ σs₀ l σs k} (x : E), AReachθ θ p h₀ σs₀ l σs → p.after l = some (.read k) →
    D h₀ l σs → D h₀ (l ++ [Ev.read x]) []
  grind : ∀ {h₀ σs₀ l σs b k}, AReachθ θ p h₀ σs₀ l σs → p.after l = some (.grind b k) →
    D h₀ l σs → D h₀ (l ++ [Ev.grind b]) []
  commit : ∀ {h₀ σs₀ l σs ht w k} (word : Word), AReachθ θ p h₀ σs₀ l σs → p.after l = some (.commit ht w k) →
    WellShaped w word → D h₀ l σs → D h₀ (l ++ [Ev.commit ht w word]) []
  sample : ∀ {h₀ σs₀ l σs k} (σ : Snap), AReachθ θ p h₀ σs₀ l σs → p.after l = some (.sample k) →
    SnapOKθ θ (h₀ ++ l) σ →
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, V h₀ (l ++ [Ev.sample c]) (σs ++ [σ]) ≤ V h₀ l σs
  query : ∀ {h₀ σs₀ l σs i ps k rows}, AReachθ θ p h₀ σs₀ l σs → p.after l = some (.query i ps k) →
    AnsOK (h₀ ++ l) σs i ps rows → V h₀ (l ++ [Ev.query rows]) σs ≤ V h₀ l σs
  moveEnd : ∀ {h₀ σs₀ l σs q}, AReachθ θ p h₀ σs₀ l σs → p.after l = some q → q.IsMove →
    ¬ D h₀ l σs → 1 ≤ V h₀ l σs
  retEnd : ∀ {h₀ σs₀ l σs a}, AReachθ θ p h₀ σs₀ l σs → p.after l = some (.ret a) →
    ¬ D h₀ l σs → 1 ≤ V h₀ l σs
  post : ∀ {h₀ σs₀ l σs a}, AReachθ θ p h₀ σs₀ l σs → p.after l = some (.ret a) →
    D h₀ l σs → Post a (h₀ ++ l)
  bound : ∀ {h₀ σs₀ l}, AReachθ θ p h₀ σs₀ l [] → l ≠ [] → EndsMove l → D h₀ l [] →
    V h₀ l [] ≤ εmax

/-! ### Single-draw digit expectation & generic `grp6T >>= queryOpenings` adaptive rule -/

/-- Digit `u` (base `2^h`) of an `E2` draw `y`. -/
def drawDig (h : ℕ) (y : E2) (u : ℕ) : Fin (2 ^ h) :=
  ⟨e2Nat y / (2 ^ h) ^ u % 2 ^ h, Nat.mod_lt _ (by positivity)⟩

/-- **Exact single-draw expectation of a product over `dm ≤ c` digits of `y : E2`.** -/
theorem avg_e2_prod_drawDig {h c dm : ℕ} (hc : 0 < c) (hch : c * h ≤ 128) (hdm : dm ≤ c)
    (f : Fin (2 ^ h) → ENNReal) :
    (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, ∏ u : Fin dm, f (drawDig h y u) =
      ((∑ p : Fin (2 ^ h), f p) / ((2 ^ h : ℕ) : ENNReal)) ^ dm := by
  classical
  have hB : 0 < 2 ^ h := by positivity
  set R := 2 ^ (128 - c * h)
  have hRB : (2 ^ 64) ^ 2 = R * (2 ^ h) ^ c := by
    rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm h c]; congr 1; omega
  let e1 : E2 ≃ (Fin 1 → Fin (R * (2 ^ h) ^ c)) :=
    (e2NatEquiv.trans (finCongr hRB)).trans
      ⟨fun x _ => x, fun f => f 0, fun _ => rfl, fun f => funext fun i => by rw [Subsingleton.elim i 0]⟩
  let eAll : E2 ≃ (Fin (1 * c) → Fin (2 ^ h)) × (Fin 1 → Fin R) := e1.trans (digEquiv (2 ^ h) c R 1)
  have hslot : ∀ (y : E2) (u : Fin dm), (eAll y).1 ⟨u.val, by omega⟩ = drawDig h y u := by
    intro y u
    change (digEquiv (2 ^ h) c R 1 (e1 y)).1 ⟨u.val, by omega⟩ = _
    rw [digEquiv_fst hB]
    ext
    simp only [digF, drawDig, finProdFinEquiv_symm_apply, Fin.modNat]
    have hum : u.val % c = u.val := Nat.mod_eq_of_lt (by omega)
    have he1y : (e1 y (⟨u.val, by omega⟩ : Fin (1 * c)).divNat : ℕ) = e2Nat y := by
      change ((finCongr hRB (e2NatEquiv y)) : ℕ) = e2Nat y
      rw [finCongr_apply, Fin.val_cast, e2NatEquiv_val]
    rw [hum, he1y]
  have hprod_eq : ∀ v : Fin (1 * c) → Fin (2 ^ h),
      (∏ u : Fin dm, f (v ⟨u.val, by omega⟩)) =
        ∏ k : Fin (1 * c), if (k : ℕ) < dm then f (v k) else 1 := by
    intro v
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine (Finset.prod_bij (fun u _ => (⟨u.val, by omega⟩ : Fin (1 * c)))
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩)
      (fun u1 _ u2 _ h => Fin.ext (by have := congrArg (fun x : Fin (1 * c) => x.val) h; exact this))
      (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl))
  have hsum : ∑ y : E2, ∏ u : Fin dm, f (drawDig h y u) =
      (R : ENNReal) * (∑ p : Fin (2 ^ h), f p) ^ dm * ((2 ^ h : ℕ) : ENNReal) ^ (c - dm) := by
    have h1 : ∑ y : E2, ∏ u : Fin dm, f (drawDig h y u) =
        ∑ p : (Fin (1 * c) → Fin (2 ^ h)) × (Fin 1 → Fin R),
          ∏ k : Fin (1 * c), if (k : ℕ) < dm then f (p.1 k) else 1 := by
      rw [← eAll.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hprod_eq (eAll y).1]
      exact Finset.prod_congr rfl fun u _ => by rw [hslot y u]
    rw [h1, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one, nsmul_eq_mul]
    rw [← Finset.mul_sum,
      ← Fintype.prod_sum (fun (k : Fin (1 * c)) (p : Fin (2 ^ h)) => if (k : ℕ) < dm then f p else 1)]
    have hinner : ∀ k : Fin (1 * c),
        (∑ p : Fin (2 ^ h), if (k : ℕ) < dm then f p else 1) =
          if (k : ℕ) < dm then ∑ p : Fin (2 ^ h), f p else ((2 ^ h : ℕ) : ENNReal) := by
      intro k; split_ifs <;> simp
    simp_rw [hinner, Finset.prod_ite, Finset.prod_const]
    have hc1 : (Finset.univ.filter fun k : Fin (1 * c) => (k : ℕ) < dm).card = dm := by
      rw [Fin.card_filter_val_lt]; omega
    have hc2 : (Finset.univ.filter fun k : Fin (1 * c) => ¬ (k : ℕ) < dm).card = c - dm := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (1 * c))))
        (fun k : Fin (1 * c) => (k : ℕ) < dm)
      have hcard : (Finset.univ : Finset (Fin (1 * c))).card = c := by
        rw [Finset.card_univ, Fintype.card_fin, one_mul]
      rw [hcard] at htot
      have h12 : (Finset.univ.filter fun k : Fin (1 * c) => (k : ℕ) < dm).card +
          (Finset.univ.filter fun k : Fin (1 * c) => ¬ (k : ℕ) < dm).card = c := by
        convert htot
      omega
    rw [hc1, hc2, mul_assoc]
  rw [hsum, card_E2]
  have hE2 : ((2 ^ 128 : ℕ) : ENNReal) = (R : ENNReal) * ((2 ^ h : ℕ) : ENNReal) ^ (c - dm) *
      ((2 ^ h : ℕ) : ENNReal) ^ dm := by
    have hnat : 2 ^ 128 = R * (2 ^ h) ^ (c - dm) * (2 ^ h) ^ dm := by
      have : (2 ^ h) ^ (c - dm) * (2 ^ h) ^ dm = (2 ^ h) ^ c := by rw [← pow_add, Nat.sub_add_cancel hdm]
      rw [mul_assoc, this]; simpa [pow_mul] using hRB
    exact_mod_cast hnat
  have hR0 : (R : ENNReal) ≠ 0 := by simp [R]
  have hRt : (R : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hB0 : ((2 ^ h : ℕ) : ENNReal) ≠ 0 := by simp
  have hBt : ((2 ^ h : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hC0 : (R : ENNReal) * ((2 ^ h : ℕ) : ENNReal) ^ (c - dm) ≠ 0 :=
    mul_ne_zero hR0 (pow_ne_zero _ hB0)
  have hCt : (R : ENNReal) * ((2 ^ h : ℕ) : ENNReal) ^ (c - dm) ≠ ⊤ :=
    ENNReal.mul_ne_top hRt (ENNReal.pow_ne_top hBt)
  rw [hE2, div_eq_mul_inv, mul_pow,
    ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt), ← ENNReal.inv_pow,
    show (R : ENNReal) * (∑ p, f p) ^ dm * ((2 ^ h : ℕ) : ENNReal) ^ (c - dm) =
      ((R : ENNReal) * ((2 ^ h : ℕ) : ENNReal) ^ (c - dm)) * (∑ p, f p) ^ dm by ring,
    mul_comm ((R * ((2 ^ h : ℕ) : ENNReal) ^ (c - dm))⁻¹), mul_assoc,
    ← mul_assoc ((R * ((2 ^ h : ℕ) : ENNReal) ^ (c - dm))⁻¹),
    ENNReal.inv_mul_cancel hC0 hCt, one_mul, mul_comm]

theorem avg_E_e2OfE (g : E2 → ENNReal) :
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g (e2OfE c) =
      (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, g y := by
  rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ y : E2, ∀ a : K, e2OfE (eSplit.symm (y, a)) = y := fun y a =>
    congrArg Prod.fst (eSplit.apply_symm_apply (y, a))
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcardE : (Fintype.card E : ENNReal) = (Fintype.card E2 : ENNReal) * (Fintype.card K : ENNReal) := by
    have : Fintype.card E = Fintype.card E2 * Fintype.card K := by
      rw [Fintype.card_congr eSplit, Fintype.card_prod]
    exact_mod_cast this
  have hK0 : (Fintype.card K : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hKt : (Fintype.card K : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hE0 : (Fintype.card E2 : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hEt : (Fintype.card E2 : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcardE, ENNReal.mul_inv (Or.inl hE0) (Or.inl hEt), mul_assoc, ← mul_assoc (Fintype.card K : ENNReal)⁻¹,
    ENNReal.inv_mul_cancel hK0 hKt, one_mul]

theorem avg_E_powOKT_e2OfE {T : ℕ} (hT : T ≤ 2 ^ 64) (g : E2 → ENNReal) :
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, (if powOKT T c then g (e2OfE c) else 0) =
      thrP T * ((Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, g y) := by
  classical
  rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ y : E2, ∀ a : K, e2OfE (eSplit.symm (y, a)) = y := fun y a =>
    congrArg Prod.fst (eSplit.apply_symm_apply (y, a))
  have h2 : ∀ y : E2, ∀ a : K, powOKT T (eSplit.symm (y, a)) ↔ kToNat a < T := fun y a => by
    have hs : (eSplit.symm (y, a)).limb 2 = a := congrArg Prod.snd (eSplit.apply_symm_apply (y, a))
    unfold powOKT; rw [hs]
  simp_rw [h1, h2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_kToNat_ltT hT, ← Finset.mul_sum]
  have hK64 : Fintype.card K = 2 ^ 64 := by rw [Fintype.card_congr BF64.equivFin, Fintype.card_fin]
  have hcardE : (Fintype.card E : ENNReal) = (Fintype.card E2 : ENNReal) * ((2 : ENNReal) ^ 64) := by
    have hnat : Fintype.card E = Fintype.card E2 * 2 ^ 64 := by
      rw [Fintype.card_congr eSplit, Fintype.card_prod, hK64]
    rw [hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hE0 : (Fintype.card E2 : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hEt : (Fintype.card E2 : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcardE, ENNReal.mul_inv (Or.inl hE0) (Or.inl hEt), thrP, div_eq_mul_inv]
  have hpow64 : ((2 : ENNReal) ^ 64) = (18446744073709551616 : ENNReal) := by norm_num
  rw [hpow64]; ring

private theorem drawN_bind {α β : Type} : ∀ (n : ℕ) (f : List E → VerifierProgram α) (g : α → VerifierProgram β),
    (drawN n f).bind g = drawN n (fun cs => (f cs).bind g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [drawN, VerifierProgram.bind]
    congr 1; funext c
    exact drawN_bind n (fun cs => f (c :: cs)) g

private theorem after_drawN_samples {α : Type} :
    ∀ (n : ℕ) (f : List E → VerifierProgram α) (cs : List E), cs.length ≤ n →
      (drawN n f).after (cs.map Ev.sample) = some (drawN (n - cs.length) fun cs' => f (cs ++ cs'))
  | n, f, [], _ => by simp [after]
  | 0, f, _ :: _, h => by simp at h
  | n + 1, f, c :: cs, h => by
    simp only [List.map_cons, drawN, after, List.length_cons]
    have := after_drawN_samples n (fun cs' => f (c :: cs')) cs (by simp at h; omega)
    simpa [Nat.succ_sub_succ] using this

private theorem after_drawN_full {α : Type} (n : ℕ) (f : List E → VerifierProgram α) (cs : List E)
    (hlen : cs.length = n) (l' : List Ev) :
    (drawN n f).after (cs.map Ev.sample ++ l') = (f cs).after l' := by
  rw [VerifierProgram.after_append, after_drawN_samples n f cs (le_of_eq hlen), Option.bind_some,
    hlen, Nat.sub_self]
  simp [drawN]

/-- Parse a sample-prefix optionally followed by one `.query` event. -/
def parseSamps : List Ev → Option (List E × Option (List (List K)))
  | [] => some ([], none)
  | [Ev.query rows] => some ([], some rows)
  | Ev.sample c :: rest => (parseSamps rest).map fun r => (c :: r.1, r.2)
  | _ => none

theorem parseSamps_map_sample : ∀ cs : List E, parseSamps (cs.map Ev.sample) = some (cs, none)
  | [] => rfl
  | c :: cs => by simp [parseSamps, parseSamps_map_sample cs]

theorem parseSamps_map_sample_query : ∀ (cs : List E) (rows : List (List K)),
    parseSamps (cs.map Ev.sample ++ [Ev.query rows]) = some (cs, some rows)
  | [], _ => rfl
  | c :: cs, rows => by simp [parseSamps, parseSamps_map_sample_query cs rows]

theorem parseSamps_append_sample : ∀ (l : List Ev) (c : E),
    parseSamps (l ++ [Ev.sample c]) = (parseSamps l).bind fun r =>
      match r.2 with
      | none => some (r.1 ++ [c], none)
      | some _ => none
  | [], _ => rfl
  | [Ev.query _], _ => rfl
  | Ev.sample c' :: rest, c => by
    simp only [List.cons_append, parseSamps, parseSamps_append_sample rest c]
    cases parseSamps rest with
    | none => rfl
    | some r => rcases r with ⟨cs, oq⟩; cases oq <;> rfl
  | Ev.read _ :: _, _ => rfl
  | Ev.grind _ :: _, _ => rfl
  | Ev.commit _ _ _ :: _, _ => rfl
  | Ev.query _ :: _ :: _, _ => rfl

theorem parseSamps_append_query : ∀ (l : List Ev) (rows : List (List K)),
    parseSamps (l ++ [Ev.query rows]) = (parseSamps l).bind fun r =>
      match r.2 with
      | none => some (r.1, some rows)
      | some _ => none
  | [], _ => rfl
  | [Ev.query _], _ => rfl
  | Ev.sample c' :: rest, rows => by
    simp only [List.cons_append, parseSamps, parseSamps_append_query rest rows]
    cases parseSamps rest with
    | none => rfl
    | some r => rcases r with ⟨cs, oq⟩; cases oq <;> rfl
  | Ev.read _ :: _, _ => rfl
  | Ev.grind _ :: _, _ => rfl
  | Ev.commit _ _ _ :: _, _ => rfl
  | Ev.query _ :: _ :: _, _ => rfl

theorem commits_of_parseSamps : ∀ {l : List Ev} {r}, parseSamps l = some r → commits l = []
  | [], _, _ => rfl
  | [Ev.query _], _, _ => rfl
  | Ev.sample _ :: rest, _, h => by
    simp only [parseSamps, Option.map_eq_some_iff] at h
    obtain ⟨r', hr', _⟩ := h
    simp [commits, commits_of_parseSamps hr']
  | Ev.read _ :: _, _, h => by simp [parseSamps] at h
  | Ev.grind _ :: _, _, h => by simp [parseSamps] at h
  | Ev.commit _ _ _ :: _, _, h => by simp [parseSamps] at h
  | Ev.query _ :: _ :: _, _, h => by simp [parseSamps] at h

theorem eq_of_parseSamps : ∀ {l : List Ev} {cs oq}, parseSamps l = some (cs, oq) →
    match oq with
    | none => l = cs.map Ev.sample
    | some rows => l = cs.map Ev.sample ++ [Ev.query rows]
  | [], _, _, h => by simp [parseSamps] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | [Ev.query rows], _, _, h => by simp [parseSamps] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | Ev.sample c :: rest, _, _, h => by
    simp only [parseSamps, Option.map_eq_some_iff] at h
    obtain ⟨⟨cs', oq'⟩, hr', heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have ih := eq_of_parseSamps hr'
    cases oq' with
    | none => simp [ih]
    | some rows => simp [ih]
  | Ev.read _ :: _, _, _, h => by simp [parseSamps] at h
  | Ev.grind _ :: _, _, _, h => by simp [parseSamps] at h
  | Ev.commit _ _ _ :: _, _, _, h => by simp [parseSamps] at h
  | Ev.query _ :: _ :: _, _, _, h => by simp [parseSamps] at h

/-! ### `NoQuery` helpers for standard sub-programs -/

theorem noQuery_ret {α : Type} (a : α) : NoQuery (VerifierProgram.ret a) := by
  intro l i ps k h; cases l with | nil => cases h | cons e _ => cases e <;> simp [after] at h

theorem noQuery_read {α : Type} {k : E → VerifierProgram α} (hk : ∀ x, NoQuery (k x)) :
    NoQuery (VerifierProgram.read k) := by
  intro l i ps k' h; cases l with | nil => cases h | cons e r => cases e <;> simp [after] at h; exact hk _ r i ps k' h

theorem noQuery_sample {α : Type} {k : E → VerifierProgram α} (hk : ∀ c, NoQuery (k c)) :
    NoQuery (VerifierProgram.sample k) := by
  intro l i ps k' h; cases l with | nil => cases h | cons e r => cases e <;> simp [after] at h; exact hk _ r i ps k' h

theorem noQuery_commit {α : Type} {ht w : ℕ} {k : VerifierProgram α} (hk : NoQuery k) :
    NoQuery (VerifierProgram.commit ht w k) := by
  intro l i ps k' h; cases l with
  | nil => cases h
  | cons e r =>
    cases e <;> simp only [after] at h
    · cases h
    · cases h
    · cases h
    · split_ifs at h with heq; exact hk r i ps k' h
    · cases h

theorem noQuery_fail {α : Type} : NoQuery (VerifierProgram.fail : VerifierProgram α) := by
  intro l i ps k h; cases l with | nil => cases h | cons e _ => cases e <;> simp [after] at h

theorem noQuery_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : NoQuery p) (hf : ∀ a, NoQuery (f a)) : NoQuery (p.bind f) := by
  intro l i ps k h
  cases hsp : p.retSplit l with
  | none =>
    rw [VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp] at h
    cases hpa : p.after l with
    | none => rw [hpa] at h; simp at h
    | some q =>
      rw [hpa, Option.map_some, Option.some.injEq] at h
      cases q with
      | query i' ps' k' => exact hp l i' ps' k' hpa
      | ret a =>
        have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
        rw [hsp] at this; cases this
      | _ => cases h
  | some res =>
    rcases res with ⟨a, l₁, l₂⟩
    rw [VerifierProgram.after_bind_of_retSplit_eq_some f hsp] at h
    exact hf a l₂ i ps k h

theorem noQuery_readF_chalE2 : NoQuery (readF chalE2) :=
  noQuery_bind (noQuery_read fun _ => noQuery_ret _) fun _ => noQuery_ret _

theorem noQuery_readFs_chalE2 : ∀ n, NoQuery (readFs chalE2 n)
  | 0 => noQuery_ret _
  | n + 1 => noQuery_bind noQuery_readF_chalE2 fun _ =>
      noQuery_bind (noQuery_readFs_chalE2 n) fun _ => noQuery_ret _

theorem noQuery_sep_chalE2T : NoQuery chalE2T.sep :=
  noQuery_sample fun _ => noQuery_ret _

theorem noQuery_drawN {α : Type} : ∀ (n : ℕ) (f : List E → VerifierProgram α),
    (∀ cs, NoQuery (f cs)) → NoQuery (drawN n f)
  | 0, f, hf => hf []
  | n + 1, f, hf => noQuery_sample fun c => noQuery_drawN n (fun cs => f (c :: cs)) (fun cs => hf (c :: cs))

theorem noQuery_grp6T (T k : ℕ) : NoQuery (grp6T T k) :=
  noQuery_bind (noQuery_read fun _ => noQuery_ret _) fun _ =>
    noQuery_sample fun c => by
      split_ifs
      · exact noQuery_drawN k _ (fun _ => noQuery_ret _)
      · exact noQuery_fail

theorem noQuery_roundPT_chalE2T (T : ℕ) : NoQuery (roundPT chalE2T T) :=
  noQuery_bind noQuery_readF_chalE2 fun _ =>
  noQuery_bind noQuery_readF_chalE2 fun _ =>
  noQuery_bind noQuery_readF_chalE2 fun _ =>
  noQuery_bind noQuery_readF_chalE2 fun _ =>
  noQuery_bind (noQuery_grp6T T 1) fun _ => noQuery_ret _

theorem noQuery_roundsPT_chalE2T (T : ℕ) : ∀ j, NoQuery (roundsPT chalE2T T j)
  | 0 => noQuery_ret _
  | j + 1 => noQuery_bind (noQuery_roundPT_chalE2T T) fun _ =>
      noQuery_bind (noQuery_roundsPT_chalE2T T j) fun _ => noQuery_ret _

theorem noGrind_after {α : Type} : ∀ {p : VerifierProgram α} {l : List Ev} {q : VerifierProgram α},
    p.NoGrind → p.after l = some q → q.NoGrind
  | p, [], q, hng, ha => by simp [after] at ha; subst ha; exact hng
  | p, e :: es, q, hng, ha => by
    cases p with
    | ret _ => simp [after] at ha
    | fail => simp [after] at ha
    | read k =>
      cases e <;> simp [after] at ha
      exact noGrind_after (hng _) ha
    | sample k =>
      cases e <;> simp [after] at ha
      exact noGrind_after (hng _) ha
    | grind _ _ => exact False.elim hng
    | commit ht w k =>
      cases e <;> simp [after] at ha
      exact noGrind_after (p := k) hng ha.2
    | query _ _ k =>
      cases e <;> simp [after] at ha
      exact noGrind_after (hng _) ha

theorem reach_noGrind_zero {α : Type} {p : VerifierProgram α} (hng : p.NoGrind)
    (h₀ l : List Ev) (hr : p.Reach h₀ l) : grindBits l = 0 := by
  induction hr with
  | nil => rfl
  | read _ _ _ ih => simp [grindBits, ih]
  | sample _ _ _ ih => simp [grindBits, ih]
  | commit _ _ _ _ ih => simp [grindBits, ih]
  | query _ _ _ ih => simp [grindBits, ih]
  | grind _ ha _ => exact False.elim (noGrind_after hng ha)

theorem noGrind_ret {α : Type} (a : α) : (VerifierProgram.ret a).NoGrind := trivial
theorem noGrind_fail {α : Type} : (VerifierProgram.fail : VerifierProgram α).NoGrind := trivial
theorem noGrind_read {α : Type} {k : E → VerifierProgram α} (h : ∀ x, (k x).NoGrind) :
    (VerifierProgram.read k).NoGrind := h
theorem noGrind_sample {α : Type} {k : E → VerifierProgram α} (h : ∀ c, (k c).NoGrind) :
    (VerifierProgram.sample k).NoGrind := h
theorem noGrind_commit {α : Type} {ht w : ℕ} {k : VerifierProgram α} (h : k.NoGrind) :
    (VerifierProgram.commit ht w k).NoGrind := h
theorem noGrind_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : p.NoGrind) (hf : ∀ a, (f a).NoGrind) : (p.bind f).NoGrind := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => intro x; exact ih x (hp x)
  | sample k ih => intro c; exact ih c (hp c)
  | grind _ _ => exact False.elim hp
  | commit _ _ k ih => exact ih hp
  | query _ _ k ih => intro r; exact ih r (hp r)

theorem noGrind_readF_chalE2 : (readF chalE2).NoGrind :=
  noGrind_bind (noGrind_read fun _ => noGrind_ret _) fun _ => noGrind_ret _

theorem noGrind_readFs_chalE2 : ∀ n, (readFs chalE2 n).NoGrind
  | 0 => noGrind_ret _
  | n + 1 => noGrind_bind noGrind_readF_chalE2 fun _ =>
      noGrind_bind (noGrind_readFs_chalE2 n) fun _ => noGrind_ret _

theorem noGrind_sep_chalE2T : chalE2T.sep.NoGrind :=
  noGrind_sample fun _ => noGrind_ret _

theorem noGrind_drawN {α : Type} : ∀ (n : ℕ) (f : List E → VerifierProgram α),
    (∀ cs, (f cs).NoGrind) → (drawN n f).NoGrind
  | 0, f, hf => hf []
  | n + 1, f, hf => noGrind_sample fun c => noGrind_drawN n (fun cs => f (c :: cs)) (fun cs => hf (c :: cs))

theorem noGrind_grp6T (T k : ℕ) : (grp6T T k).NoGrind :=
  noGrind_bind (noGrind_read fun _ => noGrind_ret _) fun _ =>
    noGrind_sample fun c => by
      split_ifs
      · exact noGrind_drawN k _ (fun _ => noGrind_ret _)
      · exact noGrind_fail

theorem noGrind_roundPT_chalE2T (T : ℕ) : (roundPT chalE2T T).NoGrind :=
  noGrind_bind noGrind_readF_chalE2 fun _ =>
  noGrind_bind noGrind_readF_chalE2 fun _ =>
  noGrind_bind noGrind_readF_chalE2 fun _ =>
  noGrind_bind noGrind_readF_chalE2 fun _ =>
  noGrind_bind (noGrind_grp6T T 1) fun _ => noGrind_ret _

theorem noGrind_roundsPT_chalE2T (T : ℕ) : ∀ j, (roundsPT chalE2T T j).NoGrind
  | 0 => noGrind_ret _
  | j + 1 => noGrind_bind (noGrind_roundPT_chalE2T T) fun _ =>
      noGrind_bind (noGrind_roundsPT_chalE2T T j) fun _ => noGrind_ret _

/-! ### Adaptive MCHG query-group rules (`ambigPos`, `tailASpecJ2`, `tailASpecU2`) -/

open Classical in
/-- Ambiguous positions of commitment `i` (height `h`) under snapshot `σ` relative to canonical word `W`. -/
noncomputable def ambigPos (h : ℕ) (W : Word) (σ : Snap) (i : ℕ) : Finset (Fin (2 ^ h)) :=
  Finset.univ.filter fun p : Fin (2 ^ h) => ∃ row ∈ σ i p.val, row ≠ W p.val


/-! ### The θ-family of adaptive specifications, its query engine and cores -/

noncomputable section

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner VerifierProgram Finset Lvm.E2V Lvm6 Lvm6.Params17BS
open scoped ENNReal

/-! ## Per-tree multipliers and the excess escape of a budget -/

/-- First-term multiplier of tree `i` at `x` extra ambiguous positions: `((A_i − 1 + x)/(A_i − 1))^{w_i}`. -/
noncomputable def mchgW1 (i x : ℕ) : ℝ≥0∞ :=
  (((treeA i - 1 + x : ℕ) : ℝ≥0∞) / (treeA i - 1 : ℕ)) ^ treeW i
/-- Row-term multiplier of tree `i` at `y` excess rows: `((2^{H_i} + y)/2^{H_i})^{w_i}`. -/
noncomputable def mchgP2 (i y : ℕ) : ℝ≥0∞ :=
  (((2 ^ treeH i + y : ℕ) : ℝ≥0∞) / (2 ^ treeH i : ℕ)) ^ treeW i
/-- **Ratio function** of a budget: `∏_{i<3} W1_i · P2_i`. -/
noncomputable def mchgM (θ : Amb) : ℝ≥0∞ := ∏ i ∈ Finset.range 3, mchgW1 i (θ i).1 * mchgP2 i (θ i).2
/-- **Excess escape** of a budget over the multiplier-1 rows: `Σ_{i<3} ε₁_i (W1_i − 1) + ε₂_i (P2_i − 1)`. -/
noncomputable def mchgX (θ : Amb) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range 3, (mchgEps1 i * (mchgW1 i (θ i).1 - 1) + mchgEps2 i * (mchgP2 i (θ i).2 - 1))

/-- Bridge to the S1 row names (S1 review follow-up): the trees' `H`, `A`, `w` here are `whirH`, `whirA`, `whirW` of
`Lvm6Params17BS` (`rfl`), so the S5/S6 unpack lemma cannot pair rows and cores at different parameters. -/
theorem tree_whir_bridge : treeH = whirH ∧ treeA = whirA ∧ treeW = whirW := ⟨rfl, rfl, rfl⟩

/-- Proof helper: `A_i − 1 ≥ 1` at the three trees. -/
theorem treeA_sub_one_pos {i : ℕ} (hi : i < 3) : 0 < treeA i - 1 := by
  interval_cases i <;> decide

/-- Proof helper: the first-term base `A_i − 1` is a nonzero finite `ℝ≥0∞`. -/
theorem treeA_cast_ne_zero {i : ℕ} (hi : i < 3) : ((treeA i - 1 : ℕ) : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr (treeA_sub_one_pos hi).ne'

theorem pow_treeH_cast_ne_zero (i : ℕ) : ((2 ^ treeH i : ℕ) : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr (pow_pos (by norm_num) _).ne'

theorem mchgW1_zero {i : ℕ} (hi : i < 3) : mchgW1 i 0 = 1 := by
  unfold mchgW1
  rw [Nat.add_zero, ENNReal.div_self (treeA_cast_ne_zero hi) (ENNReal.natCast_ne_top _), one_pow]

theorem mchgP2_zero (i : ℕ) : mchgP2 i 0 = 1 := by
  unfold mchgP2
  rw [Nat.add_zero, ENNReal.div_self (pow_treeH_cast_ne_zero i) (ENNReal.natCast_ne_top _), one_pow]

theorem mchgW1_mono (i : ℕ) {x x' : ℕ} (h : x ≤ x') : mchgW1 i x ≤ mchgW1 i x' := by
  unfold mchgW1
  gcongr

theorem mchgP2_mono (i : ℕ) {y y' : ℕ} (h : y ≤ y') : mchgP2 i y ≤ mchgP2 i y' := by
  unfold mchgP2
  gcongr

theorem one_le_mchgW1 {i : ℕ} (hi : i < 3) (x : ℕ) : 1 ≤ mchgW1 i x :=
  (mchgW1_zero hi).symm.le.trans (mchgW1_mono i (Nat.zero_le x))

theorem one_le_mchgP2 (i y : ℕ) : 1 ≤ mchgP2 i y :=
  (mchgP2_zero i).symm.le.trans (mchgP2_mono i (Nat.zero_le y))

theorem mchgW1_ne_top {i : ℕ} (hi : i < 3) (x : ℕ) : mchgW1 i x ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (treeA_cast_ne_zero hi))

theorem mchgP2_ne_top (i y : ℕ) : mchgP2 i y ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_treeH_cast_ne_zero i))

theorem mchgX_zero : mchgX (fun _ => (0, 0)) = 0 := by
  unfold mchgX
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [mchgW1_zero (Finset.mem_range.mp hi), mchgP2_zero, tsub_self, mul_zero, mul_zero, add_zero]

theorem mchgX_mono {θ θ' : Amb} (h : θ ≤ θ') : mchgX θ ≤ mchgX θ' := by
  unfold mchgX
  refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
  · exact mul_le_mul_right (tsub_le_tsub_right (mchgW1_mono i (h i).1) 1) _
  · exact mul_le_mul_right (tsub_le_tsub_right (mchgP2_mono i (h i).2) 1) _

theorem mchgM_mono {θ θ' : Amb} (h : θ ≤ θ') : mchgM θ ≤ mchgM θ' := by
  unfold mchgM
  exact Finset.prod_le_prod fun i _ => mul_le_mul' (mchgW1_mono i (h i).1) (mchgP2_mono i (h i).2)

theorem one_le_mchgM (θ : Amb) : 1 ≤ mchgM θ := by
  unfold mchgM
  exact Finset.one_le_prod fun i hi =>
    one_le_mul_of_one_le_of_one_le (one_le_mchgW1 (Finset.mem_range.mp hi) _) (one_le_mchgP2 i _)

theorem mchgM_ne_top (θ : Amb) : mchgM θ ≠ ⊤ := by
  unfold mchgM
  exact ENNReal.prod_ne_top fun i hi =>
    ENNReal.mul_ne_top (mchgW1_ne_top (Finset.mem_range.mp hi) _) (mchgP2_ne_top i _)

/-- At tree `i`'s parameters the query escape at `(x, y)` is the base row plus tree `i`'s part of `mchgX`. -/
theorem eQry2Tθ_deployed {i n' m' : ℕ} (hi : i < 3) (L : TailIface E2 (2 ^ treeH i) n' m') (hLt : L.t = treeW i)
    (x y : ℕ) :
    eQry2Tθ L (mchgQT.getD i 0) (nextList i) (treeA i) x y =
      mchgEps1 i * mchgW1 i x + mchgEps2 i * mchgP2 i y := by
  have key : (((treeA i - 1 : ℕ) : ℝ≥0∞) / (2 ^ treeH i : ℕ)) ^ treeW i * mchgW1 i x =
      (((treeA i - 1 + x : ℕ) : ℝ≥0∞) / (2 ^ treeH i : ℕ)) ^ treeW i := by
    unfold mchgW1
    rw [← mul_pow]
    congr 1
    simp only [div_eq_mul_inv]
    rw [show ∀ a b c d : ℝ≥0∞, a * b * (c * d) = c * b * (a * d) by intros; ring,
      ENNReal.mul_inv_cancel (treeA_cast_ne_zero hi) (ENNReal.natCast_ne_top _), mul_one]
  unfold eQry2Tθ mchgEps1 mchgEps2
  rw [hLt, card_E2, mul_assoc (thrP (mchgQT.getD i 0)) _ (mchgW1 i x), key]
  unfold mchgP2
  simp only [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-! ## The `ASpecAt θ` combinators (the a′ bodies, with the budget `θ` in place of the a′ fixed budget) -/

namespace ASpecAt

variable {θ : Amb}


/-- Lift any standard `Spec` at lead `0`, tail `0` of a query-free program into `ASpecAt θ` (zero re-proof!). -/
def ofNoQuery {α : Type} {p : VerifierProgram α} {Pre Post} {εmax : ENNReal}
    (hno : NoQuery p) (hng : ∀ h₀ l, p.Reach h₀ l → grindBits l = 0)
    (S : Spec p Pre Post εmax 0 0) : ASpecAt θ p Pre Post εmax where
  D h₀ l _ := S.D h₀ l
  V h₀ l _ := S.V h₀ l
  le_one h₀ l _ := S.le_one h₀ l
  start_D h₀ _ hp := S.start_D h₀ hp
  start_V h₀ _ hp := le_antisymm (S.start_V h₀ hp) zero_le
  read x hr ha hD := S.read x (hr.toReach_of_noQuery hno) ha hD
  grind hr ha hD := S.grind (hr.toReach_of_noQuery hno) ha hD
  commit word hr ha hw hD := S.commit word (hr.toReach_of_noQuery hno) ha hw hD
  sample _ hr ha _ := S.sample (hr.toReach_of_noQuery hno) ha
  query hr ha _ := absurd ha (hno _ _ _ _)
  moveEnd hr ha hm hD := S.moveEnd (hr.toReach_of_noQuery hno) ha hm hD
  retEnd hr ha hD := S.retEnd (hr.toReach_of_noQuery hno) ha hD
  post hr ha hD := S.post (hr.toReach_of_noQuery hno) ha hD
  bound hr hne hm hD := by
    have hr' := hr.toReach_of_noQuery hno
    have hb := S.bound hr' hne hm hD
    rw [hng _ _ hr', pow_zero, one_mul] at hb
    exact hb

def mono {α : Type} {p : VerifierProgram α} {Pre Pre' : List Ev → Prop} {Post Post' : α → List Ev → Prop}
    {εmax εmax' : ENNReal} (S : ASpecAt θ p Pre Post εmax)
    (hpre : ∀ h, Pre' h → Pre h) (hpost : ∀ a h, Post a h → Post' a h) (hε : εmax ≤ εmax') :
    ASpecAt θ p Pre' Post' εmax' where
  D := S.D
  V := S.V
  le_one := S.le_one
  start_D h₀ σs₀ hp := S.start_D h₀ σs₀ (hpre h₀ hp)
  start_V h₀ σs₀ hp := S.start_V h₀ σs₀ (hpre h₀ hp)
  read := S.read
  grind := S.grind
  commit := S.commit
  sample := S.sample
  query := S.query
  moveEnd := S.moveEnd
  retEnd := S.retEnd
  post hr ha hD := hpost _ _ (S.post hr ha hD)
  bound hr hne hm hD := (S.bound hr hne hm hD).trans hε

private theorem after_ret_eq {α : Type} (a : α) {l : List Ev} {q : VerifierProgram α}
    (h : (VerifierProgram.ret a).after l = some q) : l = [] ∧ q = .ret a := by
  cases l with
  | nil => simp [after] at h; exact ⟨rfl, h.symm⟩
  | cons e _ => cases e <;> simp [after] at h

private theorem after_fail_eq {α : Type} {l : List Ev} {q : VerifierProgram α}
    (h : (VerifierProgram.fail : VerifierProgram α).after l = some q) : l = [] ∧ q = .fail := by
  cases l with
  | nil => simp [after] at h; exact ⟨rfl, h.symm⟩
  | cons e _ => cases e <;> simp [after] at h

noncomputable def ret {α : Type} {Post : α → List Ev → Prop} {εmax : ENNReal} (a : α) :
    ASpecAt θ (VerifierProgram.ret a) (Post a) Post εmax where
  D h₀ l _ := l = [] ∧ Post a h₀
  V h₀ _ _ := by classical exact if Post a h₀ then 0 else 1
  le_one h₀ _ _ := by classical split_ifs <;> simp
  start_D _ _ hp := ⟨rfl, hp⟩
  start_V _ _ hp := by classical simp [hp]
  read _ _ ha := by obtain ⟨_, hc⟩ := after_ret_eq a ha; cases hc
  grind _ ha := by obtain ⟨_, hc⟩ := after_ret_eq a ha; cases hc
  commit _ _ ha := by obtain ⟨_, hc⟩ := after_ret_eq a ha; cases hc
  sample _ _ ha := by obtain ⟨_, hc⟩ := after_ret_eq a ha; cases hc
  query _ ha := by obtain ⟨_, hc⟩ := after_ret_eq a ha; cases hc
  moveEnd _ ha hm := by obtain ⟨_, hc⟩ := after_ret_eq a ha; subst hc; exact absurd hm id
  retEnd hr ha hD := by
    classical
    obtain ⟨rfl, _⟩ := after_ret_eq a ha
    split_ifs with hp
    · exact absurd ⟨rfl, hp⟩ hD
    · exact le_rfl
  post hr ha hD := by
    obtain ⟨rfl, hp⟩ := hD
    simp only [after, Option.some.injEq, VerifierProgram.ret.injEq] at ha
    subst ha; simpa using hp
  bound _ hne _ hD := absurd hD.1 hne

def fail {α : Type} {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {εmax : ENNReal} :
    ASpecAt θ (VerifierProgram.fail : VerifierProgram α) Pre Post εmax where
  D _ _ _ := True
  V _ _ _ := 0
  le_one _ _ _ := zero_le_one
  start_D _ _ _ := trivial
  start_V _ _ _ := rfl
  read _ _ ha := by obtain ⟨_, hc⟩ := after_fail_eq ha; cases hc
  grind _ ha := by obtain ⟨_, hc⟩ := after_fail_eq ha; cases hc
  commit _ _ ha := by obtain ⟨_, hc⟩ := after_fail_eq ha; cases hc
  sample _ _ ha := by obtain ⟨_, hc⟩ := after_fail_eq ha; cases hc
  query _ ha := by obtain ⟨_, hc⟩ := after_fail_eq ha; cases hc
  moveEnd _ _ _ hD := absurd trivial hD
  retEnd _ _ hD := absurd trivial hD
  post _ ha _ := by obtain ⟨_, hc⟩ := after_fail_eq ha; cases hc
  bound _ _ _ _ := zero_le

def dead {α : Type} {p : VerifierProgram α} {Post : α → List Ev → Prop} {εmax : ENNReal} :
    ASpecAt θ p (fun _ => False) Post εmax where
  D _ _ _ := False
  V _ _ _ := 1
  le_one _ _ _ := le_rfl
  start_D _ _ h := h
  start_V _ _ h := False.elim h
  read _ _ _ h := h
  grind _ _ h := h
  commit _ _ _ _ h := h
  sample _ _ _ _ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  query _ _ _ := le_rfl
  moveEnd _ _ _ _ := le_rfl
  retEnd _ _ _ := le_rfl
  post _ _ h := False.elim h
  bound _ _ _ h := False.elim h

def ite {α : Type} {c : Prop} [Decidable c] {p q : VerifierProgram α} {Pre Post εmax}
    (S₁ : c → ASpecAt θ p Pre Post εmax) (S₂ : ¬ c → ASpecAt θ q Pre Post εmax) :
    ASpecAt θ (if c then p else q) Pre Post εmax := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact S₁ hc
  · rw [ite_eq_right hc]; exact S₂ hc

noncomputable def require {c : Prop} [Decidable c] {Pre : List Ev → Prop} {Post : Unit → List Ev → Prop} {εmax : ENNReal}
    (h : ∀ h₀, Pre h₀ → c → Post () h₀) : ASpecAt θ (VerifierProgram.require c) Pre Post εmax :=
  ite (fun hc => (ret ()).mono (fun h₀ hp => h h₀ hp hc) (fun _ _ hp => hp) le_rfl) (fun _ => fail)

private theorem endsMove_append_right {l₁ l₂ : List Ev} (hne : l₂ ≠ []) (hm : EndsMove (l₁ ++ l₂)) :
    EndsMove l₂ := by
  unfold EndsMove at hm ⊢
  rwa [List.getLast?_append_of_ne_nil l₁ hne] at hm

open Classical in
/-- Sequencing of two adaptive specifications (`p >>= f`). -/
noncomputable def bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {Pre : List Ev → Prop} {Mid : α → List Ev → Prop} {Post : β → List Ev → Prop} {εmax : ENNReal}
    (S₁ : ASpecAt θ p Pre Mid εmax) (S₂ : ∀ a, ASpecAt θ (f a) (Mid a) Post εmax) :
    ASpecAt θ (p.bind f) Pre Post εmax where
  D h₀ l σs := match p.retSplit l with
    | none => S₁.D h₀ l σs
    | some (a, l₁, l₂) => Mid a (h₀ ++ l₁) ∧ (S₂ a).D (h₀ ++ l₁) l₂ σs
  V h₀ l σs := match p.retSplit l with
    | none => S₁.V h₀ l σs
    | some (a, l₁, l₂) => if Mid a (h₀ ++ l₁) then (S₂ a).V (h₀ ++ l₁) l₂ σs else 1
  le_one h₀ l σs := by
    cases p.retSplit l with
    | none => exact S₁.le_one h₀ l σs
    | some r => rcases r with ⟨a, l₁, l₂⟩; dsimp only; split_ifs <;> [exact (S₂ a).le_one _ _ _; exact le_rfl]
  start_D h₀ σs₀ hp := by
    cases hsp : p.retSplit [] with
    | none => exact S₁.start_D h₀ σs₀ hp
    | some r =>
      rcases r with ⟨a, l₁, l₂⟩
      obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p [] hsp
      have hl1 : l₁ = [] := (List.append_eq_nil_iff.mp heq.symm).1
      have hl2 : l₂ = [] := (List.append_eq_nil_iff.mp heq.symm).2
      subst hl1; subst hl2
      have hm : Mid a (h₀ ++ []) := S₁.post .nil ha1 (S₁.start_D h₀ σs₀ hp)
      exact ⟨hm, (S₂ a).start_D (h₀ ++ []) σs₀ hm⟩
  start_V h₀ σs₀ hp := by
    cases hsp : p.retSplit [] with
    | none => exact S₁.start_V h₀ σs₀ hp
    | some r =>
      rcases r with ⟨a, l₁, l₂⟩
      obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p [] hsp
      have hl1 : l₁ = [] := (List.append_eq_nil_iff.mp heq.symm).1
      have hl2 : l₂ = [] := (List.append_eq_nil_iff.mp heq.symm).2
      subst hl1; subst hl2
      have hm : Mid a (h₀ ++ []) := S₁.post .nil ha1 (S₁.start_D h₀ σs₀ hp)
      simp only [hm, ↓reduceIte]
      exact (S₂ a).start_V (h₀ ++ []) σs₀ hm
  read := fun {h₀ σs₀ l σs k} x hr ha hD => by
    rcases hr.bind_cases with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · rw [hsp] at hD
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp
      rw [ha'] at ha
      cases hpa : p.after l with
      | none => rw [hpa] at ha; simp at ha
      | some q =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q with
        | read k' =>
          have hD' := S₁.read x hrp hpa hD
          cases hsp' : p.retSplit (l ++ [Ev.read x]) with
          | none => exact hD'
          | some res =>
            rcases res with ⟨a, l₁, l₂⟩
            obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p _ hsp'
            have hl₂ : l₂ = [] := by
              by_contra hne
              have hlt : l₁.length < (l ++ [Ev.read x]).length := by
                have hlen1 := congrArg List.length heq
                have hpos := List.length_pos_of_ne_nil hne
                simp only [List.length_append, List.length_singleton] at hlen1 ⊢; omega
              have hpre : l₁ <+: l := by
                have : l₁ = (l ++ [Ev.read x]).take l₁.length := by rw [heq, List.take_left]
                rw [this, List.take_append_of_le_length (by simp at hlt; omega)]
                exact List.take_prefix _ _
              obtain ⟨suf, hsuf⟩ := hpre
              have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨hsuf.symm, ha1⟩
              rw [hsp] at this; cases this
            subst hl₂; simp only [List.append_nil] at heq; subst heq
            have hm := S₁.post (hrp.read x hpa) ha1 hD'
            exact ⟨hm, (S₂ a).start_D _ [] hm⟩
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · rw [hsp] at hD
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      have hsp' : p.retSplit ((l₁ ++ l₂) ++ [Ev.read x]) = some (a, l₁, l₂ ++ [Ev.read x]) := by
        rw [List.append_assoc]; exact VerifierProgram.retSplit_eq_some_iff.mpr ⟨rfl, ha1⟩
      rw [hsp']
      exact ⟨hD.1, (S₂ a).read x hr2 ha hD.2⟩
  grind := fun {h₀ σs₀ l σs b k} hr ha hD => by
    rcases hr.bind_cases with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · rw [hsp] at hD
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp
      rw [ha'] at ha
      cases hpa : p.after l with
      | none => rw [hpa] at ha; simp at ha
      | some q =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q with
        | grind b' k' =>
          simp only [VerifierProgram.bind, VerifierProgram.grind.injEq] at ha
          obtain ⟨rfl, -⟩ := ha
          have hD' := S₁.grind hrp hpa hD
          cases hsp' : p.retSplit (l ++ [Ev.grind b']) with
          | none => exact hD'
          | some res =>
            rcases res with ⟨a, l₁, l₂⟩
            obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p _ hsp'
            have hl₂ : l₂ = [] := by
              by_contra hne
              have hlt : l₁.length < (l ++ [Ev.grind b']).length := by
                have hlen1 := congrArg List.length heq
                have hpos := List.length_pos_of_ne_nil hne
                simp only [List.length_append, List.length_singleton] at hlen1 ⊢; omega
              have hpre : l₁ <+: l := by
                have : l₁ = (l ++ [Ev.grind b']).take l₁.length := by rw [heq, List.take_left]
                rw [this, List.take_append_of_le_length (by simp at hlt; omega)]
                exact List.take_prefix _ _
              obtain ⟨suf, hsuf⟩ := hpre
              have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨hsuf.symm, ha1⟩
              rw [hsp] at this; cases this
            subst hl₂; simp only [List.append_nil] at heq; subst heq
            have hm := S₁.post (hrp.grind hpa) ha1 hD'
            exact ⟨hm, (S₂ a).start_D _ [] hm⟩
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · rw [hsp] at hD
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      have hsp' : p.retSplit ((l₁ ++ l₂) ++ [Ev.grind b]) = some (a, l₁, l₂ ++ [Ev.grind b]) := by
        rw [List.append_assoc]; exact VerifierProgram.retSplit_eq_some_iff.mpr ⟨rfl, ha1⟩
      rw [hsp']
      exact ⟨hD.1, (S₂ a).grind hr2 ha hD.2⟩
  commit := fun {h₀ σs₀ l σs ht w k} word hr ha hw hD => by
    rcases hr.bind_cases with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · rw [hsp] at hD
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp
      rw [ha'] at ha
      cases hpa : p.after l with
      | none => rw [hpa] at ha; simp at ha
      | some q =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q with
        | commit ht' w' k' =>
          simp only [VerifierProgram.bind, VerifierProgram.commit.injEq] at ha
          obtain ⟨rfl, rfl, -⟩ := ha
          have hD' := S₁.commit word hrp hpa hw hD
          cases hsp' : p.retSplit (l ++ [Ev.commit ht' w' word]) with
          | none => exact hD'
          | some res =>
            rcases res with ⟨a, l₁, l₂⟩
            obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p _ hsp'
            have hl₂ : l₂ = [] := by
              by_contra hne
              have hlt : l₁.length < (l ++ [Ev.commit ht' w' word]).length := by
                have hlen1 := congrArg List.length heq
                have hpos := List.length_pos_of_ne_nil hne
                simp only [List.length_append, List.length_singleton] at hlen1 ⊢; omega
              have hpre : l₁ <+: l := by
                have : l₁ = (l ++ [Ev.commit ht' w' word]).take l₁.length := by rw [heq, List.take_left]
                rw [this, List.take_append_of_le_length (by simp at hlt; omega)]
                exact List.take_prefix _ _
              obtain ⟨suf, hsuf⟩ := hpre
              have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨hsuf.symm, ha1⟩
              rw [hsp] at this; cases this
            subst hl₂; simp only [List.append_nil] at heq; subst heq
            have hm := S₁.post (hrp.commit word hpa hw) ha1 hD'
            exact ⟨hm, (S₂ a).start_D _ [] hm⟩
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · rw [hsp] at hD
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      have hsp' : p.retSplit ((l₁ ++ l₂) ++ [Ev.commit ht w word]) = some (a, l₁, l₂ ++ [Ev.commit ht w word]) := by
        rw [List.append_assoc]; exact VerifierProgram.retSplit_eq_some_iff.mpr ⟨rfl, ha1⟩
      rw [hsp']
      exact ⟨hD.1, (S₂ a).commit word hr2 ha hw hD.2⟩
  sample := fun {h₀ σs₀ l σs k} σ hr ha hσ => by
    rcases hr.bind_cases with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · rw [hsp]
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp
      rw [ha'] at ha
      cases hpa : p.after l with
      | none => rw [hpa] at ha; simp at ha
      | some q =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q with
        | sample k' =>
          refine le_trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun c _ => ?_)) (S₁.sample σ hrp hpa hσ)
          cases hsp' : p.retSplit (l ++ [Ev.sample c]) with
          | none => exact le_rfl
          | some res =>
            rcases res with ⟨a, l₁, l₂⟩
            obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p _ hsp'
            have hl₂ : l₂ = [] := by
              by_contra hne
              have hlt : l₁.length < (l ++ [Ev.sample c]).length := by
                have hlen1 := congrArg List.length heq
                have hpos := List.length_pos_of_ne_nil hne
                simp only [List.length_append, List.length_singleton] at hlen1 ⊢; omega
              have hpre : l₁ <+: l := by
                have : l₁ = (l ++ [Ev.sample c]).take l₁.length := by rw [heq, List.take_left]
                rw [this, List.take_append_of_le_length (by simp at hlt; omega)]
                exact List.take_prefix _ _
              obtain ⟨suf, hsuf⟩ := hpre
              have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨hsuf.symm, ha1⟩
              rw [hsp] at this; cases this
            subst hl₂; simp only [List.append_nil] at heq; subst heq
            dsimp only
            split_ifs with hm
            · rw [(S₂ a).start_V _ _ hm]; exact bot_le
            · exact S₁.retEnd (hrp.sample σ c hpa hσ) ha1 fun hD => hm (S₁.post (hrp.sample σ c hpa hσ) ha1 hD)
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · rw [hsp]
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      have hsp' : ∀ c, p.retSplit ((l₁ ++ l₂) ++ [Ev.sample c]) = some (a, l₁, l₂ ++ [Ev.sample c]) := fun c => by
        rw [List.append_assoc]; exact VerifierProgram.retSplit_eq_some_iff.mpr ⟨rfl, ha1⟩
      simp_rw [hsp']
      split_ifs with hm
      · rw [← List.append_assoc] at hσ
        exact (S₂ a).sample σ hr2 ha hσ
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  query := fun {h₀ σs₀ l σs i ps k rows} hr ha hans => by
    rcases hr.bind_cases with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · rw [hsp]
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p l hsp
      rw [ha'] at ha
      cases hpa : p.after l with
      | none => rw [hpa] at ha; simp at ha
      | some q =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q with
        | query i' ps' k' =>
          simp only [VerifierProgram.bind, VerifierProgram.query.injEq] at ha
          obtain ⟨rfl, rfl, -⟩ := ha
          refine le_trans ?_ (S₁.query hrp hpa hans)
          cases hsp' : p.retSplit (l ++ [Ev.query rows]) with
          | none => exact le_rfl
          | some res =>
            rcases res with ⟨a, l₁, l₂⟩
            obtain ⟨heq, ha1⟩ := VerifierProgram.retSplit_spec p _ hsp'
            have hl₂ : l₂ = [] := by
              by_contra hne
              have hlt : l₁.length < (l ++ [Ev.query rows]).length := by
                have hlen1 := congrArg List.length heq
                have hpos := List.length_pos_of_ne_nil hne
                simp only [List.length_append, List.length_singleton] at hlen1 ⊢; omega
              have hpre : l₁ <+: l := by
                have : l₁ = (l ++ [Ev.query rows]).take l₁.length := by rw [heq, List.take_left]
                rw [this, List.take_append_of_le_length (by simp at hlt; omega)]
                exact List.take_prefix _ _
              obtain ⟨suf, hsuf⟩ := hpre
              have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨hsuf.symm, ha1⟩
              rw [hsp] at this; cases this
            subst hl₂; simp only [List.append_nil] at heq; subst heq
            dsimp only
            split_ifs with hm
            · rw [(S₂ a).start_V _ _ hm]; exact bot_le
            · exact S₁.retEnd (hrp.query hpa hans) ha1 fun hD => hm (S₁.post (hrp.query hpa hans) ha1 hD)
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil l).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · rw [hsp]
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      have hsp' : p.retSplit ((l₁ ++ l₂) ++ [Ev.query rows]) = some (a, l₁, l₂ ++ [Ev.query rows]) := by
        rw [List.append_assoc]; exact VerifierProgram.retSplit_eq_some_iff.mpr ⟨rfl, ha1⟩
      rw [hsp']; dsimp only
      split_ifs with hm
      · rw [← List.append_assoc] at hans
        exact (S₂ a).query hr2 ha hans
      · exact le_rfl
  moveEnd hr ha hm hD := by
    rcases hr.bind_cases with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · rw [hsp] at hD ⊢
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p _ hsp
      rw [ha'] at ha
      cases hpa : p.after _ with
      | none => rw [hpa] at ha; simp at ha
      | some q' =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q' with
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil _).symm, hpa⟩
          rw [hsp] at this; cases this
        | read _ => exact S₁.moveEnd hrp hpa trivial hD
        | grind _ _ => exact S₁.moveEnd hrp hpa trivial hD
        | commit _ _ _ => exact S₁.moveEnd hrp hpa trivial hD
        | fail => cases ha; exact absurd hm id
        | sample _ => cases ha; exact absurd hm id
        | query _ _ _ => cases ha; exact absurd hm id
    · rw [hsp] at hD ⊢
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      dsimp only at hD ⊢
      split_ifs with hmid
      · exact (S₂ a).moveEnd hr2 ha hm fun h2 => hD ⟨hmid, h2⟩
      · exact le_rfl
  retEnd hr ha hD := by
    rcases hr.bind_cases with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p _ hsp
      rw [ha'] at ha
      cases hpa : p.after _ with
      | none => rw [hpa] at ha; simp at ha
      | some q' =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q' with
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil _).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · rw [hsp] at hD ⊢
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      dsimp only at hD ⊢
      split_ifs with hmid
      · exact (S₂ a).retEnd hr2 ha fun h2 => hD ⟨hmid, h2⟩
      · exact le_rfl
  post hr ha hD := by
    rcases hr.bind_cases with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · have ha' := VerifierProgram.after_bind_of_retSplit_eq_none f p _ hsp
      rw [ha'] at ha
      cases hpa : p.after _ with
      | none => rw [hpa] at ha; simp at ha
      | some q' =>
        rw [hpa, Option.map_some, Option.some.injEq] at ha
        cases q' with
        | ret a =>
          have := VerifierProgram.retSplit_eq_some_iff.mpr ⟨(List.append_nil _).symm, hpa⟩
          rw [hsp] at this; cases this
        | _ => cases ha
    · rw [hsp] at hD
      have ha' := VerifierProgram.after_bind_of_retSplit_eq_some f hsp
      rw [ha'] at ha
      rw [← List.append_assoc]
      exact (S₂ a).post hr2 ha hD.2
  bound hr hne hm hD := by
    rcases hr.bind_cases with ⟨hrp, hsp⟩ | ⟨a, l₁, l₂, σs₁, rfl, hsp, hr1, ha1, hr2⟩
    · rw [hsp] at hD ⊢
      exact S₁.bound hrp hne hm hD
    · rw [hsp] at hD ⊢
      dsimp only at hD ⊢
      rw [ite_eq_left hD.1]
      cases l₂ with
      | nil =>
        rw [(S₂ a).start_V _ _ hD.1]; exact bot_le
      | cons e es =>
        exact (S₂ a).bound hr2 (List.cons_ne_nil _ _) (endsMove_append_right (List.cons_ne_nil _ _) hm) hD.2

noncomputable def bind' {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {Pre Mid Post εmax} (S₁ : ASpecAt θ p Pre Mid εmax) (S₂ : ∀ a, ASpecAt θ (f a) (Mid a) Post εmax) :
    ASpecAt θ (p >>= f) Pre Post εmax :=
  S₁.bind S₂

noncomputable def frameAll {α : Type} {p : VerifierProgram α} {Pre Post εmax}
    (S : ASpecAt θ p Pre Post εmax) (J : List Ev → Prop) (hJ : ∀ h l, J h → J (h ++ l)) :
    ASpecAt θ p (fun h => Pre h ∧ J h) (fun a h => Post a h ∧ J h) εmax where
  D h₀ l σs := S.D h₀ l σs ∧ J h₀
  V h₀ l σs := by classical exact if J h₀ then S.V h₀ l σs else 1
  le_one h₀ l σs := by classical split_ifs <;> [exact S.le_one h₀ l σs; exact le_rfl]
  start_D h₀ σs₀ hp := ⟨S.start_D h₀ σs₀ hp.1, hp.2⟩
  start_V h₀ σs₀ hp := by classical simp [hp.2, S.start_V h₀ σs₀ hp.1]
  read x hr ha hD := ⟨S.read x hr ha hD.1, hD.2⟩
  grind hr ha hD := ⟨S.grind hr ha hD.1, hD.2⟩
  commit word hr ha hw hD := ⟨S.commit word hr ha hw hD.1, hD.2⟩
  sample σ hr ha hσ := by
    classical split_ifs
    · exact S.sample σ hr ha hσ
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  query hr ha hans := by classical split_ifs <;> [exact S.query hr ha hans; exact le_rfl]
  moveEnd hr ha hm hD := by
    classical split_ifs with hJ0
    · exact S.moveEnd hr ha hm fun h => hD ⟨h, hJ0⟩
    · exact le_rfl
  retEnd hr ha hD := by
    classical split_ifs with hJ0
    · exact S.retEnd hr ha fun h => hD ⟨h, hJ0⟩
    · exact le_rfl
  post hr ha hD := ⟨S.post hr ha hD.1, hJ _ _ hD.2⟩
  bound hr hne hm hD := by classical rw [if_pos hD.2]; exact S.bound hr hne hm hD.1

noncomputable def retInv {α : Type} {p : VerifierProgram α} {Pre Post εmax}
    (S : ASpecAt θ p Pre Post εmax) (Q : α → Prop) (hQ : ∀ l a, p.after l = some (.ret a) → Q a) :
    ASpecAt θ p Pre (fun a h => Post a h ∧ Q a) εmax where
  D := S.D
  V := S.V
  le_one := S.le_one
  start_D := S.start_D
  start_V := S.start_V
  read := S.read
  grind := S.grind
  commit := S.commit
  sample := S.sample
  query := S.query
  moveEnd := S.moveEnd
  retEnd := S.retEnd
  post hr ha hD := ⟨S.post hr ha hD, hQ _ _ ha⟩
  bound := S.bound

noncomputable def atLen {α : Type} {p : VerifierProgram α} {Pre Post εmax}
    (S : ∀ N : ℕ, ASpecAt θ p (fun h => Pre h ∧ h.length = N) Post εmax) :
    ASpecAt θ p Pre Post εmax where
  D h₀ l σs := (S h₀.length).D h₀ l σs
  V h₀ l σs := (S h₀.length).V h₀ l σs
  le_one h₀ l σs := (S h₀.length).le_one h₀ l σs
  start_D h₀ σs₀ hp := (S h₀.length).start_D h₀ σs₀ ⟨hp, rfl⟩
  start_V h₀ σs₀ hp := (S h₀.length).start_V h₀ σs₀ ⟨hp, rfl⟩
  read x hr ha hD := (S _).read x hr ha hD
  grind hr ha hD := (S _).grind hr ha hD
  commit word hr ha hw hD := (S _).commit word hr ha hw hD
  sample σ hr ha hσ := (S _).sample σ hr ha hσ
  query hr ha hans := (S _).query hr ha hans
  moveEnd hr ha hm hD := (S _).moveEnd hr ha hm hD
  retEnd hr ha hD := (S _).retEnd hr ha hD
  post hr ha hD := (S _).post hr ha hD
  bound hr hne hm hD := (S _).bound hr hne hm hD

noncomputable def traceAnd {α : Type} {p : VerifierProgram α} {Pre Post εmax}
    (S : ASpecAt θ p Pre Post εmax) (Q : α → List Ev → Prop)
    (hQ : ∀ h₀ σs₀ l σs a, Pre h₀ → AReachθ θ p h₀ σs₀ l σs → p.after l = some (.ret a) → Q a (h₀ ++ l)) :
    ASpecAt θ p Pre (fun a h => Post a h ∧ Q a h) εmax where
  D h₀ l σs := S.D h₀ l σs ∧ Pre h₀
  V h₀ l σs := by classical exact if Pre h₀ then S.V h₀ l σs else 1
  le_one h₀ l σs := by classical split_ifs <;> [exact S.le_one h₀ l σs; exact le_rfl]
  start_D h₀ σs₀ hp := ⟨S.start_D h₀ σs₀ hp, hp⟩
  start_V h₀ σs₀ hp := by classical simp [hp, S.start_V h₀ σs₀ hp]
  read x hr ha hD := ⟨S.read x hr ha hD.1, hD.2⟩
  grind hr ha hD := ⟨S.grind hr ha hD.1, hD.2⟩
  commit word hr ha hw hD := ⟨S.commit word hr ha hw hD.1, hD.2⟩
  sample σ hr ha hσ := by
    classical split_ifs
    · exact S.sample σ hr ha hσ
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  query hr ha hans := by classical split_ifs <;> [exact S.query hr ha hans; exact le_rfl]
  moveEnd hr ha hm hD := by
    classical split_ifs with hp
    · exact S.moveEnd hr ha hm fun h => hD ⟨h, hp⟩
    · exact le_rfl
  retEnd hr ha hD := by
    classical split_ifs with hp
    · exact S.retEnd hr ha fun h => hD ⟨h, hp⟩
    · exact le_rfl
  post hr ha hD := ⟨S.post hr ha hD.1, hQ _ _ _ _ _ hD.2 hr ha⟩
  bound hr hne hm hD := by classical rw [ite_eq_left hD.2]; exact S.bound hr hne hm hD.1

open Classical in
noncomputable def exPre {α ι : Type} {p : VerifierProgram α} {Pre : ι → List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax : ENNReal} (S : ∀ i, ASpecAt θ p (Pre i) Post εmax) :
    ASpecAt θ p (fun h => ∃ i, Pre i h) Post εmax where
  D h₀ l σs := if h : ∃ i, Pre i h₀ then (S h.choose).D h₀ l σs else False
  V h₀ l σs := if h : ∃ i, Pre i h₀ then (S h.choose).V h₀ l σs else 1
  le_one h₀ l σs := by split_ifs with h <;> [exact (S h.choose).le_one _ _ _; exact le_rfl]
  start_D h₀ σs₀ hp := by rw [dite_eq_left hp]; exact (S hp.choose).start_D h₀ σs₀ hp.choose_spec
  start_V h₀ σs₀ hp := by rw [dite_eq_left hp]; exact (S hp.choose).start_V h₀ σs₀ hp.choose_spec
  read x hr ha hD := by
    split_ifs at hD ⊢ with h
    exact (S h.choose).read x hr ha hD
  grind hr ha hD := by
    split_ifs at hD ⊢ with h
    exact (S h.choose).grind hr ha hD
  commit word hr ha hw hD := by
    split_ifs at hD ⊢ with h
    exact (S h.choose).commit word hr ha hw hD
  sample σ hr ha hσ := by
    split_ifs with h
    · exact (S h.choose).sample σ hr ha hσ
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  query hr ha hans := by
    split_ifs with h <;> [exact (S h.choose).query hr ha hans; exact le_rfl]
  moveEnd hr ha hm hD := by
    split_ifs at hD ⊢ with h <;> [exact (S h.choose).moveEnd hr ha hm hD; exact le_rfl]
  retEnd hr ha hD := by
    split_ifs at hD ⊢ with h <;> [exact (S h.choose).retEnd hr ha hD; exact le_rfl]
  post hr ha hD := by
    split_ifs at hD with h
    exact (S h.choose).post hr ha hD
  bound hr hne hm hD := by
    split_ifs at hD ⊢ with h
    exact (S h.choose).bound hr hne hm hD


end ASpecAt

/-! ## The θ-family -/

/-- **θ-family of adaptive specifications** (MCHG cap form): one `ASpecAt θ` per ambiguity budget at escape
`εmax + mchgX θ`, all with the same defect predicate, and the ratio law: raising the budget from `θ` to `θ'`
raises the value by at most the factor `mchgM θ' / mchgM θ`. -/
structure ASpecFam {α : Type} (p : VerifierProgram α) (Pre : List Ev → Prop) (Post : α → List Ev → Prop)
    (εmax : ENNReal) where
  S : ∀ θ : Amb, ASpecAt θ p Pre Post (εmax + mchgX θ)
  D_eq : ∀ θ θ', (S θ).D = (S θ').D
  raise : ∀ θ θ', θ ≤ θ' → ∀ h₀ l σs, mchgM θ * (S θ').V h₀ l σs ≤ mchgM θ' * (S θ).V h₀ l σs

namespace ASpecFam

def ofNoQuery {α : Type} {p : VerifierProgram α} {Pre Post} {εmax : ENNReal}
    (hno : NoQuery p) (hng : ∀ h₀ l, p.Reach h₀ l → grindBits l = 0)
    (S : Spec p Pre Post εmax 0 0) : ASpecFam p Pre Post εmax
  where
  S θ := (ASpecAt.ofNoQuery hno hng S).mono (fun _ h => h) (fun _ _ h => h) le_self_add
  D_eq _ _ := rfl
  raise _ _ h _ _ _ := mul_le_mul' (mchgM_mono h) le_rfl

def mono {α : Type} {p : VerifierProgram α} {Pre Pre' : List Ev → Prop} {Post Post' : α → List Ev → Prop}
    {εmax εmax' : ENNReal} (S : ASpecFam p Pre Post εmax)
    (hpre : ∀ h, Pre' h → Pre h) (hpost : ∀ a h, Post a h → Post' a h) (hε : εmax ≤ εmax') :
    ASpecFam p Pre' Post' εmax'
  where
  S θ := (S.S θ).mono hpre hpost (add_le_add hε le_rfl)
  D_eq := S.D_eq
  raise := S.raise

noncomputable def ret {α : Type} {Post : α → List Ev → Prop} {εmax : ENNReal} (a : α) :
    ASpecFam (VerifierProgram.ret a) (Post a) Post εmax
  where
  S _ := ASpecAt.ret a
  D_eq _ _ := rfl
  raise _ _ h _ _ _ := mul_le_mul' (mchgM_mono h) le_rfl

def fail {α : Type} {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {εmax : ENNReal} :
    ASpecFam (VerifierProgram.fail : VerifierProgram α) Pre Post εmax
  where
  S _ := ASpecAt.fail
  D_eq _ _ := rfl
  raise _ _ h _ _ _ := mul_le_mul' (mchgM_mono h) le_rfl

def dead {α : Type} {p : VerifierProgram α} {Post : α → List Ev → Prop} {εmax : ENNReal} :
    ASpecFam p (fun _ => False) Post εmax
  where
  S _ := ASpecAt.dead
  D_eq _ _ := rfl
  raise _ _ h _ _ _ := mul_le_mul' (mchgM_mono h) le_rfl

def ite {α : Type} {c : Prop} [Decidable c] {p q : VerifierProgram α} {Pre Post εmax}
    (S₁ : c → ASpecFam p Pre Post εmax) (S₂ : ¬ c → ASpecFam q Pre Post εmax) :
    ASpecFam (if c then p else q) Pre Post εmax := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact S₁ hc
  · rw [ite_eq_right hc]; exact S₂ hc

noncomputable def require {c : Prop} [Decidable c] {Pre : List Ev → Prop} {Post : Unit → List Ev → Prop}
    {εmax : ENNReal} (h : ∀ h₀, Pre h₀ → c → Post () h₀) : ASpecFam (VerifierProgram.require c) Pre Post εmax :=
  ite (fun hc => (ret ()).mono (fun h₀ hp => h h₀ hp hc) (fun _ _ hp => hp) le_rfl) (fun _ => fail)

noncomputable def bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {Pre : List Ev → Prop} {Mid : α → List Ev → Prop} {Post : β → List Ev → Prop} {εmax : ENNReal}
    (S₁ : ASpecFam p Pre Mid εmax) (S₂ : ∀ a, ASpecFam (f a) (Mid a) Post εmax) :
    ASpecFam (p.bind f) Pre Post εmax
  where
  S θ := (S₁.S θ).bind fun a => (S₂ a).S θ
  D_eq θ θ' := by
    funext h₀ l σs
    simp only [ASpecAt.bind]
    cases p.retSplit l with
    | none => exact congrFun (congrFun (congrFun (S₁.D_eq θ θ') h₀) l) σs
    | some r =>
      rcases r with ⟨a, l₁, l₂⟩
      simp only [(S₂ a).D_eq θ θ']
  raise θ θ' hθ h₀ l σs := by
    simp only [ASpecAt.bind]
    cases p.retSplit l with
    | none => exact S₁.raise θ θ' hθ h₀ l σs
    | some r =>
      rcases r with ⟨a, l₁, l₂⟩
      dsimp only
      split_ifs
      · exact (S₂ a).raise θ θ' hθ _ _ _
      · exact mul_le_mul' (mchgM_mono hθ) le_rfl

noncomputable def bind' {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {Pre Mid Post εmax} (S₁ : ASpecFam p Pre Mid εmax) (S₂ : ∀ a, ASpecFam (f a) (Mid a) Post εmax) :
    ASpecFam (p >>= f) Pre Post εmax :=
  S₁.bind S₂

noncomputable def frameAll {α : Type} {p : VerifierProgram α} {Pre Post εmax}
    (S : ASpecFam p Pre Post εmax) (J : List Ev → Prop) (hJ : ∀ h l, J h → J (h ++ l)) :
    ASpecFam p (fun h => Pre h ∧ J h) (fun a h => Post a h ∧ J h) εmax
  where
  S θ := (S.S θ).frameAll J hJ
  D_eq θ θ' := by simp only [ASpecAt.frameAll, S.D_eq θ θ']
  raise θ θ' hθ h₀ l σs := by
    simp only [ASpecAt.frameAll]
    split_ifs
    · exact S.raise θ θ' hθ h₀ l σs
    · exact mul_le_mul' (mchgM_mono hθ) le_rfl

noncomputable def retInv {α : Type} {p : VerifierProgram α} {Pre Post εmax}
    (S : ASpecFam p Pre Post εmax) (Q : α → Prop) (hQ : ∀ l a, p.after l = some (.ret a) → Q a) :
    ASpecFam p Pre (fun a h => Post a h ∧ Q a) εmax
  where
  S θ := (S.S θ).retInv Q hQ
  D_eq := S.D_eq
  raise := S.raise

noncomputable def atLen {α : Type} {p : VerifierProgram α} {Pre Post εmax}
    (S : ∀ N : ℕ, ASpecFam p (fun h => Pre h ∧ h.length = N) Post εmax) :
    ASpecFam p Pre Post εmax
  where
  S θ := ASpecAt.atLen fun N => (S N).S θ
  D_eq θ θ' := by
    funext h₀ l σs
    exact congrFun (congrFun (congrFun ((S h₀.length).D_eq θ θ') h₀) l) σs
  raise θ θ' hθ h₀ l σs := (S h₀.length).raise θ θ' hθ h₀ l σs

/-- The trace hypothesis quantifies over every budget `θ` (a′: `AReach` = `AReachθ ambA` only): a weaker combinator
than a′'s (stronger hypothesis), forced by the family since each member's `post` sees `AReachθ θ` at its own `θ`.
Callers: `ASpecFam.runRec` (Lvm6WhirSL, binds the reachability argument to `_`) and `Subfield32Good.openGoodA_B`,
whose local `have hR` quantifies over `θ` (its proof ignores the argument). -/
noncomputable def traceAnd {α : Type} {p : VerifierProgram α} {Pre Post εmax}
    (S : ASpecFam p Pre Post εmax) (Q : α → List Ev → Prop)
    (hQ : ∀ θ h₀ σs₀ l σs a, Pre h₀ → AReachθ θ p h₀ σs₀ l σs → p.after l = some (.ret a) → Q a (h₀ ++ l)) :
    ASpecFam p Pre (fun a h => Post a h ∧ Q a h) εmax
  where
  S θ := (S.S θ).traceAnd Q (hQ θ)
  D_eq θ θ' := by simp only [ASpecAt.traceAnd, S.D_eq θ θ']
  raise θ θ' hθ h₀ l σs := by
    simp only [ASpecAt.traceAnd]
    split_ifs
    · exact S.raise θ θ' hθ h₀ l σs
    · exact mul_le_mul' (mchgM_mono hθ) le_rfl

noncomputable def exPre {α ι : Type} {p : VerifierProgram α} {Pre : ι → List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax : ENNReal} (S : ∀ i, ASpecFam p (Pre i) Post εmax) :
    ASpecFam p (fun h => ∃ i, Pre i h) Post εmax
  where
  S θ := ASpecAt.exPre fun i => (S i).S θ
  D_eq θ θ' := by
    funext h₀ l σs
    simp only [ASpecAt.exPre]
    split_ifs with h
    · exact congrFun (congrFun (congrFun ((S h.choose).D_eq θ θ') h₀) l) σs
    · rfl
  raise θ θ' hθ h₀ l σs := by
    simp only [ASpecAt.exPre]
    split_ifs with h
    · exact (S h.choose).raise θ θ' hθ h₀ l σs
    · exact mul_le_mul' (mchgM_mono hθ) le_rfl

end ASpecFam

/-! ## θ copy of the a′ query-group engine `grp6T_query_ASpec` -/

open Classical in
/-- Proof helper (θ form of a′ `card_ambigPos_le`): at most `(θ i).1` ambiguous positions. -/
theorem card_ambigPos_leθ {θ : Amb} {h₀ : List Ev} {σ : Snap} {i h wd : ℕ} {W : Word}
    (hσ : SnapOKθ θ h₀ σ) (hc : (commits h₀)[i]? = some (h, wd, W)) :
    (ambigPos h W σ i).card ≤ (θ i).1 := by
  have h1 := (hσ i h wd W hc).2.1
  refine le_trans ?_ h1
  refine Finset.card_le_card_of_injOn (fun p : Fin (2 ^ h) => p.val) (fun p hp => ?_) (fun p1 _ p2 _ heq => Fin.ext heq)
  simp only [ambigPos, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p.isLt, hp⟩)

open Classical in
/-- Proof helper (θ form of a′ `sum_snap_card_le`): at most `2^h + (θ i).2` reachable rows. -/
theorem sum_snap_card_leθ {θ : Amb} {h₀ : List Ev} {σ : Snap} {i h wd : ℕ} {W : Word}
    (hσ : SnapOKθ θ h₀ σ) (hc : (commits h₀)[i]? = some (h, wd, W)) :
    ∑ p : Fin (2 ^ h), ((σ i p.val).card : ENNReal) ≤ ((2 ^ h + (θ i).2 : ℕ) : ENNReal) := by
  have h1 := (hσ i h wd W hc).2.2
  have hsum_eq : ∑ p : Fin (2 ^ h), (σ i p.val).card = ∑ p ∈ Finset.range (2 ^ h), (σ i p).card :=
    Fin.sum_univ_eq_sum_range (fun p => (σ i p).card) (2 ^ h)
  rw [← Nat.cast_sum, hsum_eq]
  exact_mod_cast h1


/-- Proof helper: the defect predicate of `grp6T_query_ASpecθ` (a′'s local `D'`; it reads neither `θ`, `e` nor `Φ`). -/
def grp6TD (T : ℕ) (Pre : List Ev → Prop) (Good : List Ev → List E2 → List (List K) → Prop) :
    List Ev → List Ev → List Snap → Prop := fun h₀ l _ =>
  match l with
  | [] => Pre h₀
  | Ev.read _ :: rest =>
    match parseSamps rest with
    | some ([], none) => Pre h₀
    | some (c₀ :: cs', none) => if powOKT T c₀ then Pre h₀ else True
    | some (c₀ :: cs', some rows) => Pre h₀ ∧ Good h₀ (e2OfE c₀ :: cs'.map e2OfE) rows
    | _ => False
  | _ => False

open Classical in
/-- Proof helper: the potential of `grp6T_query_ASpecθ` (a′'s local `V'`). -/
noncomputable def grp6TV (T : ℕ) (Pre : List Ev → Prop) (Good : List Ev → List E2 → List (List K) → Prop)
    (e : ENNReal) (Φ : List Ev → List E2 → List Snap → ENNReal) : List Ev → List Ev → List Snap → ENNReal :=
  fun h₀ l σs =>
  match l with
  | [] => if Pre h₀ then 0 else 1
  | Ev.read _ :: rest =>
    match parseSamps rest with
    | some ([], none) => if Pre h₀ then min 1 e else 1
    | some (c₀ :: cs', none) =>
      if powOKT T c₀ then (if Pre h₀ then min 1 (Φ h₀ (e2OfE c₀ :: cs'.map e2OfE) σs) else 1) else 0
    | some (c₀ :: cs', some rows) =>
      if Pre h₀ ∧ Good h₀ (e2OfE c₀ :: cs'.map e2OfE) rows then 0 else 1
    | _ => 1
  | _ => 1

/-- Proof helper: the ratio law passes through `min 1 ·`. -/
theorem mul_min_one_le {a a' b b' : ℝ≥0∞} (ha : a ≤ a') (hb : a * b' ≤ a' * b) :
    a * min 1 b' ≤ a' * min 1 b := by
  rcases le_total 1 b with h1 | h1
  · rw [min_eq_left h1, mul_one]
    exact (mul_le_mul' le_rfl (min_le_left _ _)).trans (by rw [mul_one]; exact ha)
  · rw [min_eq_right h1]
    exact (mul_le_mul' le_rfl (min_le_right _ _)).trans hb

open Classical in
/-- Proof helper: the ratio law for `grp6TV`, from the ratio law of its escape and of its supermartingale. -/
theorem grp6TV_raise {T : ℕ} {Pre : List Ev → Prop} {Good : List Ev → List E2 → List (List K) → Prop}
    {e e' a a' : ℝ≥0∞} {Φ Φ' : List Ev → List E2 → List Snap → ENNReal} (ha : a ≤ a') (he : a * e' ≤ a' * e)
    (hΦ : ∀ h₀ xs σs, a * Φ' h₀ xs σs ≤ a' * Φ h₀ xs σs) (h₀ : List Ev) (l : List Ev) (σs : List Snap) :
    a * grp6TV T Pre Good e' Φ' h₀ l σs ≤ a' * grp6TV T Pre Good e Φ h₀ l σs := by
  have hc : ∀ c : ℝ≥0∞, a * c ≤ a' * c := fun c => mul_le_mul' ha le_rfl
  unfold grp6TV
  rcases l with _ | ⟨e0, rest⟩
  · exact hc _
  · cases e0 with
    | read x =>
      dsimp only
      rcases parseSamps rest with _ | ⟨cs, oq⟩
      · exact hc _
      · rcases cs with _ | ⟨c₀, cs'⟩ <;> rcases oq with _ | rows
        · dsimp only; split_ifs
          · exact mul_min_one_le ha he
          · exact hc _
        · exact hc _
        · dsimp only; split_ifs
          · exact mul_min_one_le ha (hΦ _ _ _)
          · exact hc _
          · exact hc _
        · exact hc _
    | _ => exact hc _

open Classical in
/-- **Generic adaptive rule for `grp6T T k >>= queryOpenings i >>= cont`** (where `cont qv rows` is
always `.ret a` or `.fail`). Given a backward-induction supermartingale `Φ h₀ xs σs` (`|xs| = |σs| ≤ k + 1`)
whose expected value decreases at each draw for ANY valid snapshot `σ`, starts with `thrP T * Φ [] [] ≤ e ≤ εmax`,
and dominates `1` whenever `Good h₀ qv rows` fails for any `AnsOK` opening `rows`, returns an `ASpecAt θ`.
θ copy of a′ `grp6T_query_ASpec` (the budget enters only through `hΦstep`'s `SnapOKθ θ`); its defect predicate is
`grp6TD T Pre Good` and its potential `grp6TV T Pre Good e Φ` (`grp6T_query_ASpecθ_D`, `grp6T_query_ASpecθ_V`). -/
noncomputable def grp6T_query_ASpecθ (θ : Amb) {β : Type} (T k i : ℕ) (hT : T ≤ 2 ^ 64)
    (psOf : List E2 → List ℕ) (cont : List E2 → List (List K) → VerifierProgram β)
    (hcont : ∀ qv rows, (∃ a, cont qv rows = .ret a) ∨ cont qv rows = .fail)
    (Pre : List Ev → Prop) (Good : List Ev → List E2 → List (List K) → Prop)
    (Post : β → List Ev → Prop) (εmax e : ENNReal) (he : e ≤ εmax)
    (Φ : List Ev → List E2 → List Snap → ENNReal)
    (hΦ0 : ∀ h₀, Pre h₀ → thrP T * Φ h₀ [] [] ≤ e)
    (hΦstep : ∀ h₀ xs σs σ, Pre h₀ → xs.length ≤ k → σs.length = xs.length → SnapOKθ θ h₀ σ →
      (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, Φ h₀ (xs ++ [y]) (σs ++ [σ]) ≤ Φ h₀ xs σs)
    (hΦleaf : ∀ h₀ xs σs rows, Pre h₀ → xs.length = k + 1 → σs.length = k + 1 →
      AnsOK h₀ σs i (psOf xs) rows → ¬ Good h₀ xs rows → 1 ≤ Φ h₀ xs σs)
    (hPost : ∀ h₀ xs rows a l, Pre h₀ → Good h₀ xs rows → cont xs rows = .ret a →
      commits l = [] → Post a (h₀ ++ l)) :
    ASpecAt θ (grp6T T k >>= fun qv => queryOpenings i (psOf qv) >>= fun rows => cont qv rows)
      Pre Post εmax := by
  set prog : VerifierProgram β :=
    grp6T T k >>= fun qv => queryOpenings i (psOf qv) >>= fun rows => cont qv rows
  have hprog_eq : prog = VerifierProgram.read fun _ =>
      VerifierProgram.sample fun c₀ =>
        if powOKT T c₀ then
          drawN k fun cs => VerifierProgram.query i (psOf (e2OfE c₀ :: cs.map e2OfE))
            fun rows => cont (e2OfE c₀ :: cs.map e2OfE) rows
        else VerifierProgram.fail := by
    simp only [prog, Bind.bind, grp6T, grp6P, draws6P, VerifierProgram.readScalar,
      VerifierProgram.queryOpenings, VerifierProgram.bind]
    congr 1; funext _; congr 1; funext c₀
    split_ifs
    · rw [drawN_bind]; rfl
    · rfl
  -- Exact classification of `AReachθ θ prog h₀ σs₀ l σs`
  have hreach_shape : ∀ {h₀ σs₀ l σs}, AReachθ θ prog h₀ σs₀ l σs →
      (l = [] ∧ σs = σs₀) ∨
      (∃ x cs, l = Ev.read x :: cs.map Ev.sample ∧ σs.length = cs.length ∧
        ((cs = [] ∧ σs = []) ∨
         (∃ c₀, cs = [c₀] ∧ ¬ powOKT T c₀) ∨
         (∃ c₀ cs', cs = c₀ :: cs' ∧ powOKT T c₀ ∧ cs'.length ≤ k))) ∨
      (∃ x c₀ cs' rows, l = Ev.read x :: (c₀ :: cs').map Ev.sample ++ [Ev.query rows] ∧
        powOKT T c₀ ∧ cs'.length = k ∧ σs.length = k + 1 ∧
        AnsOK h₀ σs i (psOf (e2OfE c₀ :: cs'.map e2OfE)) rows) := by
    intro h₀ σs₀ l σs hr
    induction hr with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | @read l σs k' x hr ha ih =>
      rcases ih with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, hlen, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, hsl, hans⟩
      · right; left; exact ⟨x, [], rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exfalso
        rw [hprog_eq] at ha
        rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          cases hdiff : k - cs'.length with
          | zero => simp [hdiff, drawN] at ha
          | succ m => simp [hdiff, drawN] at ha
      · exfalso
        rw [hprog_eq] at ha
        simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows]] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows with ⟨a, hret⟩ | hfail
        · simp [hret] at ha
        · simp [hfail] at ha
    | @grind l σs b k' hr ha ih =>
      exfalso; rw [hprog_eq] at ha
      rcases ih with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, hlen, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, hsl, hans⟩
      · simp [after] at ha
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          cases hdiff : k - cs'.length with
          | zero => simp [hdiff, drawN] at ha
          | succ m => simp [hdiff, drawN] at ha
      · simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows]] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows with ⟨a, hret⟩ | hfail
        · simp [hret] at ha
        · simp [hfail] at ha
    | @commit l σs ht w k' word hr ha hw ih =>
      exfalso; rw [hprog_eq] at ha
      rcases ih with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, hlen, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, hsl, hans⟩
      · simp [after] at ha
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          cases hdiff : k - cs'.length with
          | zero => simp [hdiff, drawN] at ha
          | succ m => simp [hdiff, drawN] at ha
      · simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows]] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows with ⟨a, hret⟩ | hfail
        · simp [hret] at ha
        · simp [hfail] at ha
    | @sample l σs k' σ c hr ha hσ ih =>
      rw [hprog_eq] at ha
      rcases ih with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, hlen, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, hsl, hans⟩
      · simp [after] at ha
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · right; left
          by_cases hpw : powOKT T c
          · exact ⟨x', [c], by simp, by simp, Or.inr (Or.inr ⟨c, [], rfl, hpw, Nat.zero_le k⟩)⟩
          · exact ⟨x', [c], by simp, by simp, Or.inr (Or.inl ⟨c, rfl, hpw⟩)⟩
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          have hlt : cs'.length < k := by
            by_contra hge
            have heq : k - cs'.length = 0 := by omega
            simp [heq, drawN] at ha
          right; left
          exact ⟨x', c₀ :: (cs' ++ [c]), by simp, by simp; omega,
            Or.inr (Or.inr ⟨c₀, cs' ++ [c], rfl, hpw, by simp; omega⟩)⟩
      · simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows]] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows with ⟨a, hret⟩ | hfail
        · simp [hret] at ha
        · simp [hfail] at ha
    | @query l σs i' ps' k' rows hr ha hans ih =>
      rw [hprog_eq] at ha
      rcases ih with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, hlen, hcase⟩ | ⟨x', c₀, cs', rows', rfl, hpw, hcl, hsl, hans'⟩
      · simp [after] at ha
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          have hcl : cs'.length = k := by
            by_contra hne
            have hpos : 0 < k - cs'.length := by omega
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - cs'.length ≠ 0)
            simp [hm, drawN] at ha
          rw [hcl, Nat.sub_self] at ha
          simp only [drawN, Option.some.injEq, VerifierProgram.query.injEq] at ha
          obtain ⟨rfl, rfl, -⟩ := ha
          have hcm : commits (Ev.read x' :: Ev.sample c₀ :: cs'.map Ev.sample) = [] := by
            have := commits_of_parseSamps (parseSamps_map_sample (c₀ :: cs'))
            simpa [commits] using this
          have hans0 : AnsOK h₀ σs i (psOf (e2OfE c₀ :: cs'.map e2OfE)) rows := by
            simpa [AnsOK, VerifierProgram.commits_app, hcm] using hans
          right; right
          exact ⟨x', c₀, cs', rows, by simp, hpw, hcl, by simp at hlen; omega, hans0⟩
      · simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows']] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows' with ⟨a, hret⟩ | hfail
        · simp [hret] at ha
        · simp [hfail] at ha
  -- Define `D` and `V` directly via `parseSamps`!
  let D' : List Ev → List Ev → List Snap → Prop := fun h₀ l _ =>
    match l with
    | [] => Pre h₀
    | Ev.read _ :: rest =>
      match parseSamps rest with
      | some ([], none) => Pre h₀
      | some (c₀ :: cs', none) => if powOKT T c₀ then Pre h₀ else True
      | some (c₀ :: cs', some rows) => Pre h₀ ∧ Good h₀ (e2OfE c₀ :: cs'.map e2OfE) rows
      | _ => False
    | _ => False
  let V' : List Ev → List Ev → List Snap → ENNReal := fun h₀ l σs =>
    match l with
    | [] => if Pre h₀ then 0 else 1
    | Ev.read _ :: rest =>
      match parseSamps rest with
      | some ([], none) => if Pre h₀ then min 1 e else 1
      | some (c₀ :: cs', none) =>
        if powOKT T c₀ then (if Pre h₀ then min 1 (Φ h₀ (e2OfE c₀ :: cs'.map e2OfE) σs) else 1) else 0
      | some (c₀ :: cs', some rows) =>
        if Pre h₀ ∧ Good h₀ (e2OfE c₀ :: cs'.map e2OfE) rows then 0 else 1
      | _ => 1
    | _ => 1
  refine {
    D := D', V := V',
    le_one := fun h₀ l σs => by
      cases l with
      | nil => dsimp only [V']; split_ifs <;> simp
      | cons e0 rest =>
        cases e0 <;> dsimp only [V'] <;> try exact le_rfl
        cases parseSamps rest with
        | none => exact le_rfl
        | some r =>
          rcases r with ⟨cs, oq⟩
          cases cs with
          | nil => cases oq <;> dsimp only <;> (try split_ifs) <;> simp
          | cons c₀ cs' => cases oq <;> dsimp only <;> (try split_ifs) <;> simp
    start_D := fun h₀ _ hp => hp
    start_V := fun h₀ _ hp => by simp [V', hp]
    read := fun x hr ha hD => by
      rcases hreach_shape hr with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, _, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, _, _⟩
      · simpa [D', parseSamps] using hD
      · exfalso; rw [hprog_eq] at ha
        rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          cases hdiff : k - cs'.length <;> simp [hdiff, drawN] at ha
      · exfalso; rw [hprog_eq] at ha
        simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows]] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows with ⟨a, hret⟩ | hfail
        · simp [hret] at ha
        · simp [hfail] at ha
    grind := fun hr ha _ => by
      exfalso; rw [hprog_eq] at ha
      rcases hreach_shape hr with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, _, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, _, _⟩
      · simp [after] at ha
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          cases hdiff : k - cs'.length <;> simp [hdiff, drawN] at ha
      · simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows]] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows with ⟨a, hret⟩ | hfail
        · simp [hret] at ha
        · simp [hfail] at ha
    commit := fun _ hr ha _ _ => by
      exfalso; rw [hprog_eq] at ha
      rcases hreach_shape hr with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, _, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, _, _⟩
      · simp [after] at ha
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          cases hdiff : k - cs'.length <;> simp [hdiff, drawN] at ha
      · simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows]] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows with ⟨a, hret⟩ | hfail
        · simp [hret] at ha
        · simp [hfail] at ha
    sample := fun {h₀ σs₀ l σs k'} σ hr ha hσ => by
      rw [hprog_eq] at ha
      rcases hreach_shape hr with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, hlen, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, _, _⟩
      · simp [after] at ha
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · -- Ground draw `c₀`
          simp only [List.map_nil, List.cons_append, List.nil_append, V', parseSamps, Option.map_some]
          by_cases hp : Pre h₀
          · simp only [hp, ↓reduceIte]
            have hσ0 : SnapOKθ θ h₀ σ := by simpa [SnapOKθ, VerifierProgram.commits_app, commits] using hσ
            have hle1 : (Fintype.card E : ENNReal)⁻¹ * ∑ c : E,
                (if powOKT T c then min 1 (Φ h₀ [e2OfE c] [σ]) else 0) ≤ 1 := by
              calc _ ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ _c : E, (1 : ENNReal) := by
                    gcongr with c; split_ifs <;> simp
                _ = 1 := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                      ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
            have hleE : (Fintype.card E : ENNReal)⁻¹ * ∑ c : E,
                (if powOKT T c then min 1 (Φ h₀ [e2OfE c] [σ]) else 0) ≤ e := by
              calc _ ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E,
                    (if powOKT T c then Φ h₀ [e2OfE c] [σ] else 0) := by
                    gcongr with c; split_ifs <;> simp
                _ = thrP T * ((Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, Φ h₀ [y] [σ]) :=
                    avg_E_powOKT_e2OfE hT (fun y => Φ h₀ [y] [σ])
                _ ≤ thrP T * Φ h₀ [] [] := mul_le_mul' le_rfl (hΦstep h₀ [] [] σ hp (Nat.zero_le k) rfl hσ0)
                _ ≤ e := hΦ0 h₀ hp
            exact le_min hle1 hleE
          · simp only [hp, ↓reduceIte]
            calc _ ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ _c : E, (1 : ENNReal) := by
                  gcongr with c; split_ifs <;> simp
              _ = 1 := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
        · simp [after, hnp] at ha
        · -- Continuation draw `m ≥ 1`
          simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          have hlt : cs'.length < k := by
            by_contra hge
            have heq : k - cs'.length = 0 := by omega
            simp [heq, drawN] at ha
          have hps1 : parseSamps ((c₀ :: cs').map Ev.sample) = some (c₀ :: cs', none) :=
            parseSamps_map_sample (c₀ :: cs')
          have hps2 : ∀ c : E, parseSamps ((c₀ :: cs').map Ev.sample ++ [Ev.sample c]) =
              some (c₀ :: (cs' ++ [c]), none) := fun c => by
            rw [parseSamps_append_sample, hps1]; rfl
          simp only [List.cons_append, V', hps1, hps2, hpw, ↓reduceIte]
          by_cases hp : Pre h₀
          · simp only [hp, ↓reduceIte]
            have hcm : commits (Ev.read x' :: Ev.sample c₀ :: cs'.map Ev.sample) = [] := by
              have := commits_of_parseSamps (parseSamps_map_sample (c₀ :: cs'))
              simpa [commits] using this
            have hσ0 : SnapOKθ θ h₀ σ := by simpa [SnapOKθ, VerifierProgram.commits_app, hcm] using hσ
            have hle1 : (Fintype.card E : ENNReal)⁻¹ * ∑ c : E,
                min 1 (Φ h₀ (e2OfE c₀ :: (cs' ++ [c]).map e2OfE) (σs ++ [σ])) ≤ 1 := by
              calc _ ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ _c : E, (1 : ENNReal) := by
                    gcongr with c; exact min_le_left _ _
                _ = 1 := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                      ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
            have hleΦ : (Fintype.card E : ENNReal)⁻¹ * ∑ c : E,
                min 1 (Φ h₀ (e2OfE c₀ :: (cs' ++ [c]).map e2OfE) (σs ++ [σ])) ≤
                Φ h₀ (e2OfE c₀ :: cs'.map e2OfE) σs := by
              calc _ ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E,
                    Φ h₀ ((e2OfE c₀ :: cs'.map e2OfE) ++ [e2OfE c]) (σs ++ [σ]) := by
                    gcongr with c; simpa using min_le_right 1 _
                _ = (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2,
                    Φ h₀ ((e2OfE c₀ :: cs'.map e2OfE) ++ [y]) (σs ++ [σ]) :=
                    avg_E_e2OfE (fun y => Φ h₀ ((e2OfE c₀ :: cs'.map e2OfE) ++ [y]) (σs ++ [σ]))
                _ ≤ Φ h₀ (e2OfE c₀ :: cs'.map e2OfE) σs :=
                    hΦstep h₀ (e2OfE c₀ :: cs'.map e2OfE) σs σ hp (by simp; omega) (by simpa using hlen) hσ0
            exact le_min hle1 hleΦ
          · simp only [hp, ↓reduceIte]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
      · simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows]] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows with ⟨a, hret⟩ | hfail
        · simp [hret] at ha
        · simp [hfail] at ha
    query := fun {h₀ σs₀ l σs i' ps' k' rows} hr ha hans => by
      rw [hprog_eq] at ha
      rcases hreach_shape hr with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, hlen, hcase⟩ | ⟨x', c₀, cs', rows', rfl, hpw, hcl, _, _⟩
      · simp [after] at ha
      · rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          have hcl : cs'.length = k := by
            by_contra hne
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - cs'.length ≠ 0)
            simp [hm, drawN] at ha
          rw [hcl, Nat.sub_self] at ha
          simp only [drawN, Option.some.injEq, VerifierProgram.query.injEq] at ha
          obtain ⟨rfl, rfl, -⟩ := ha
          have hps1 : parseSamps ((c₀ :: cs').map Ev.sample) = some (c₀ :: cs', none) :=
            parseSamps_map_sample (c₀ :: cs')
          have hps2 : parseSamps ((c₀ :: cs').map Ev.sample ++ [Ev.query rows]) =
              some (c₀ :: cs', some rows) := parseSamps_map_sample_query (c₀ :: cs') rows
          simp only [List.cons_append, V', hps1, hps2, hpw, ↓reduceIte]
          by_cases hp : Pre h₀
          · simp only [hp, true_and, ↓reduceIte]
            split_ifs with hgd
            · exact bot_le
            · have hcm : commits (Ev.read x' :: Ev.sample c₀ :: cs'.map Ev.sample) = [] := by
                have := commits_of_parseSamps hps1
                simpa [commits] using this
              have hans0 : AnsOK h₀ σs i (psOf (e2OfE c₀ :: cs'.map e2OfE)) rows := by
                simpa [AnsOK, VerifierProgram.commits_app, hcm] using hans
              exact le_min le_rfl (hΦleaf h₀ (e2OfE c₀ :: cs'.map e2OfE) σs rows hp (by simp [hcl])
                (by simp at hlen; omega) hans0 hgd)
          · simp [hp]
      · simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows']] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows' with ⟨a, hret⟩ | hfail
        · simp [hret] at ha
        · simp [hfail] at ha
    moveEnd := fun hr ha hm hD => by
      rcases hreach_shape hr with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, _, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, _, _⟩
      · simp only [D'] at hD; simp [V', hD]
      · exfalso; rw [hprog_eq] at ha
        rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha; subst ha; exact hm
        · simp [after, hnp] at ha; subst ha; exact hm
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          cases hdiff : k - cs'.length with
          | zero => simp [hdiff, drawN] at ha; subst ha; exact hm
          | succ m => simp [hdiff, drawN] at ha; subst ha; exact hm
      · exfalso; rw [hprog_eq] at ha
        simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows]] at ha
        simp only [after] at ha
        rcases hcont (e2OfE c₀ :: cs'.map e2OfE) rows with ⟨a, hret⟩ | hfail
        · rw [hret] at ha; cases ha; exact hm
        · rw [hfail] at ha; cases ha; exact hm
    retEnd := fun hr ha hD => by
      rcases hreach_shape hr with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, _, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, _, _⟩
      · rw [hprog_eq] at ha; simp [after] at ha
      · exfalso; rw [hprog_eq] at ha
        rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          cases hdiff : k - cs'.length <;> simp [hdiff, drawN] at ha
      · have hps := parseSamps_map_sample_query (c₀ :: cs') rows
        simp only [D', List.cons_append, hps] at hD
        simp only [V', List.cons_append, hps, hD, ↓reduceIte]
        exact le_rfl
    post := fun hr ha hD => by
      rcases hreach_shape hr with ⟨rfl, rfl⟩ | ⟨x', cs, rfl, _, hcase⟩ | ⟨x', c₀, cs', rows, rfl, hpw, hcl, _, _⟩
      · rw [hprog_eq] at ha; simp [after] at ha
      · exfalso; rw [hprog_eq] at ha
        rcases hcase with ⟨rfl, rfl⟩ | ⟨c₀, rfl, hnp⟩ | ⟨c₀, cs', rfl, hpw, hle⟩
        · simp [after] at ha
        · simp [after, hnp] at ha
        · simp only [List.map_cons, after, hpw, ↓reduceIte] at ha
          rw [after_drawN_samples k _ cs' hle] at ha
          cases hdiff : k - cs'.length <;> simp [hdiff, drawN] at ha
      · rw [hprog_eq] at ha
        simp only [List.map_cons, List.cons_append, after, hpw, ↓reduceIte] at ha
        rw [after_drawN_full k _ cs' hcl [Ev.query rows]] at ha
        simp only [after, Option.some.injEq] at ha
        have hps := parseSamps_map_sample_query (c₀ :: cs') rows
        simp only [D', List.cons_append, hps] at hD
        have hcm : commits (Ev.read x' :: (c₀ :: cs').map Ev.sample ++ [Ev.query rows]) = [] := by
          have := commits_of_parseSamps hps
          simpa [commits] using this
        exact hPost _ (e2OfE c₀ :: cs'.map e2OfE) rows _ _ hD.1 hD.2 ha hcm
    bound := fun hr hne hm hD => by
      rcases hreach_shape hr with ⟨rfl, _⟩ | ⟨x', cs, rfl, _, hcase⟩ | ⟨x', c₀, cs', rows, rfl, _, _, _, _⟩
      · exact absurd rfl hne
      · rcases hcase with ⟨rfl, _⟩ | ⟨c₀, rfl, _⟩ | ⟨c₀, cs', rfl, _, _⟩
        · simp only [List.map_nil, D', parseSamps] at hD
          simp only [List.map_nil, V', parseSamps, hD, ↓reduceIte]
          exact (min_le_right 1 e).trans he
        · simp [EndsMove] at hm
        · cases cs' with
          | nil => simp [EndsMove] at hm
          | cons c1 cs'' =>
            have hgl : (Ev.read x' :: (c₀ :: c1 :: cs'').map Ev.sample).getLast? =
                ((c₀ :: c1 :: cs'').map Ev.sample).getLast? := List.getLast?_cons_cons
            have hne' : (c₀ :: c1 :: cs'') ≠ [] := by simp
            have hgl2 : ((c₀ :: c1 :: cs'').map Ev.sample).getLast? =
                some (Ev.sample ((c₀ :: c1 :: cs'').getLast hne')) := by
              rw [List.getLast?_eq_some_getLast (by simp), List.getLast_map]
            simp only [EndsMove, hgl, hgl2] at hm
      · have hgl : (Ev.read x' :: (c₀ :: cs').map Ev.sample ++ [Ev.query rows]).getLast? =
            some (Ev.query rows) := by
          rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
        simp only [EndsMove, hgl] at hm
  }


/-- Proof helper: the defect predicate of `grp6T_query_ASpecθ` is `grp6TD` (free of `θ`, `e`, `Φ`). -/
theorem grp6T_query_ASpecθ_D {θ : Amb} {β : Type} {T k i : ℕ} {hT : T ≤ 2 ^ 64}
    {psOf : List E2 → List ℕ} {cont : List E2 → List (List K) → VerifierProgram β}
    {hcont : ∀ qv rows, (∃ a, cont qv rows = .ret a) ∨ cont qv rows = .fail}
    {Pre : List Ev → Prop} {Good : List Ev → List E2 → List (List K) → Prop}
    {Post : β → List Ev → Prop} {εmax e : ENNReal} {he : e ≤ εmax}
    {Φ : List Ev → List E2 → List Snap → ENNReal}
    {hΦ0 : ∀ h₀, Pre h₀ → thrP T * Φ h₀ [] [] ≤ e}
    {hΦstep : ∀ h₀ xs σs σ, Pre h₀ → xs.length ≤ k → σs.length = xs.length → SnapOKθ θ h₀ σ →
      (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, Φ h₀ (xs ++ [y]) (σs ++ [σ]) ≤ Φ h₀ xs σs}
    {hΦleaf : ∀ h₀ xs σs rows, Pre h₀ → xs.length = k + 1 → σs.length = k + 1 →
      AnsOK h₀ σs i (psOf xs) rows → ¬ Good h₀ xs rows → 1 ≤ Φ h₀ xs σs}
    {hPost : ∀ h₀ xs rows a l, Pre h₀ → Good h₀ xs rows → cont xs rows = .ret a →
      commits l = [] → Post a (h₀ ++ l)} :
    (grp6T_query_ASpecθ θ T k i hT psOf cont hcont Pre Good Post εmax e he Φ hΦ0 hΦstep hΦleaf hPost).D =
      grp6TD T Pre Good := rfl

/-- Proof helper: the potential of `grp6T_query_ASpecθ` is `grp6TV`. -/
theorem grp6T_query_ASpecθ_V {θ : Amb} {β : Type} {T k i : ℕ} {hT : T ≤ 2 ^ 64}
    {psOf : List E2 → List ℕ} {cont : List E2 → List (List K) → VerifierProgram β}
    {hcont : ∀ qv rows, (∃ a, cont qv rows = .ret a) ∨ cont qv rows = .fail}
    {Pre : List Ev → Prop} {Good : List Ev → List E2 → List (List K) → Prop}
    {Post : β → List Ev → Prop} {εmax e : ENNReal} {he : e ≤ εmax}
    {Φ : List Ev → List E2 → List Snap → ENNReal}
    {hΦ0 : ∀ h₀, Pre h₀ → thrP T * Φ h₀ [] [] ≤ e}
    {hΦstep : ∀ h₀ xs σs σ, Pre h₀ → xs.length ≤ k → σs.length = xs.length → SnapOKθ θ h₀ σ →
      (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, Φ h₀ (xs ++ [y]) (σs ++ [σ]) ≤ Φ h₀ xs σs}
    {hΦleaf : ∀ h₀ xs σs rows, Pre h₀ → xs.length = k + 1 → σs.length = k + 1 →
      AnsOK h₀ σs i (psOf xs) rows → ¬ Good h₀ xs rows → 1 ≤ Φ h₀ xs σs}
    {hPost : ∀ h₀ xs rows a l, Pre h₀ → Good h₀ xs rows → cont xs rows = .ret a →
      commits l = [] → Post a (h₀ ++ l)} :
    (grp6T_query_ASpecθ θ T k i hT psOf cont hcont Pre Good Post εmax e he Φ hΦ0 hΦstep hΦleaf hPost).V =
      grp6TV T Pre Good e Φ := rfl

/-- Proof helper: a ratio law at exponent `t` gives it at every exponent `r ≤ t` and over any denominator. -/
theorem ratio_pow_le {M M' : ℝ≥0∞} {u u' n t r : ℕ} (hu : u ≠ 0) (huu : u ≤ u') (hr : r ≤ t)
    (hM : M * (u' : ℝ≥0∞) ^ t ≤ M' * (u : ℝ≥0∞) ^ t) :
    M * ((u' : ℝ≥0∞) / n) ^ r ≤ M' * ((u : ℝ≥0∞) / n) ^ r := by
  have key : M * (u' : ℝ≥0∞) ^ r ≤ M' * (u : ℝ≥0∞) ^ r := by
    have hne0 : ((u : ℝ≥0∞) ^ (t - r)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hu)
    have hnet : ((u : ℝ≥0∞) ^ (t - r)) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    have huu' : (u : ℝ≥0∞) ≤ u' := by exact_mod_cast huu
    refine (ENNReal.mul_le_mul_iff_left hne0 hnet).mp ?_
    calc M * (u' : ℝ≥0∞) ^ r * (u : ℝ≥0∞) ^ (t - r)
        ≤ M * (u' : ℝ≥0∞) ^ r * (u' : ℝ≥0∞) ^ (t - r) := mul_le_mul' le_rfl (pow_le_pow_left' huu' _)
      _ = M * (u' : ℝ≥0∞) ^ t := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
      _ ≤ M' * (u : ℝ≥0∞) ^ t := hM
      _ = M' * (u : ℝ≥0∞) ^ r * (u : ℝ≥0∞) ^ (t - r) := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
  simp only [div_eq_mul_inv, mul_pow, ← mul_assoc]
  exact mul_le_mul' key le_rfl

/-- Proof helper: a one-tree budget below `θ` at that tree is below `θ`. -/
theorem update_zero_le (θ : Amb) (i : ℕ) {x y : ℕ} (hx : x ≤ (θ i).1) (hy : y ≤ (θ i).2) :
    Function.update (fun _ => (0, 0)) i (x, y) ≤ θ := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa [Function.update_self] using Prod.mk_le_mk.mpr ⟨hx, hy⟩
  · simp only [Function.update_apply, hj, ↓reduceIte]
    exact Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩

/-! ## θ versions of the query cores -/

/-- **Tail query core on the family**. a′ `tailQryASpec_core` with `hpow2` and `heQ` (at `A + deltaA i`) replaced
by the base row `heQ` at `(0, 0)`, its excess `hX` (tree `i`'s part of `mchgX`) and the ratio laws `hM1`, `hM2`
(every summand of the potential is a power `≤ t` of `(A − 1 + x)/2^h` or `(2^h + y)/2^h`). `hX`, `hM1`, `hM2` are
stated against the global `mchgM`/`mchgX`, which carry tree `i`'s DEPLOYED parameters: they hold only when the
instance is tree `i`'s deployed one (`A = treeA i`, `h = treeH i`, `L.t = treeW i`, `TQ = queryT i`,
`jl n' A' L.d' = nextList i`); `hyps_deployed` discharges them there. `hA : 2 ≤ A` (a′: `1 ≤ A`): at `A = 1`
`hM1` is false for every `θ'` with a positive first component. -/
noncomputable def tailQryASpecθ_core {h n' m' : ℕ} (L : TailIface E2 (2 ^ h) n' m')
    (i TQ c : ℕ) (hTQ : TQ ≤ 2 ^ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : L.t ≤ (L.kq + 1) * c)
    (hc_eq : mchgDrawC i = c)
    (hpos_eq : L.pos = posE2 h c (L.kq + 1) L.t hc ht)
    (vals : List E2 → (Fin L.t → Fin (2 ^ h)) → List (List K) → Fin L.t → E2)
    (hi : List E2) (y y' : E2) (z z' : Fin (L.ko + 1) → E2)
    (cur : List (ℕ × ℕ × Word) → Wd E2 (2 ^ h) 0) (nxt : List (ℕ × ℕ × Word) → Wd E2 n' m')
    (W : Tup E2 0 →ₗ[E2] E2) (σv : E2) (A A' : ℕ) (hA : 2 ≤ A)
    (hgap : n' * L.d' < A' * A')
    (Pre : List Ev → Prop)
    (hcom : ∀ h₀, Pre h₀ → ∃ wd Wc, (commits h₀)[i]? = some (h, wd, Wc) ∧
      ∀ ps rows (r : Fin L.t), rows.length = L.t → rows.getD r.val [] = Wc (ps r).val →
        vals hi ps rows r = qVals L (cur (commits h₀)) hi ps r)
    (Good : List Ev → List E2 → List (List K) → Prop)
    (hGood_wit : ∀ h₀, Pre h₀ → ∃ S : Finset (Fin (2 ^ h)), S.card ≤ A - 1 ∧
      ∀ qv rows, qv.length = L.kq + 2 → rows.length = L.t → ¬ Good h₀ qv rows →
        ∃ U ∈ tupleList L.dom' (nxt (commits h₀)) A' L.d',
          glued2 L W z z' (qLam L qv) (qPos L qv) U = gluedC2 σv y y' (qLam L qv) (vals hi (qPos L qv) rows) ∧
          (coefQ2 L W σv y y' z z' (qPos L qv) (vals hi (qPos L qv) rows) U = 0 →
            ∀ r : Fin L.t, vals hi (qPos L qv) rows r = qVals L (cur (commits h₀)) hi (qPos L qv) r →
              qPos L qv r ∈ S))
    (Post : List E2 × List (List K) → List Ev → Prop)
    (hPost : ∀ h₀ qv rows l, Pre h₀ → Good h₀ qv rows → commits l = [] →
      Post (qv, rows) (h₀ ++ l))
    (εmax : ENNReal) (heQ : eQry2Tθ L TQ (jl n' A' L.d') A 0 0 ≤ εmax)
    (hX : ∀ x y, eQry2Tθ L TQ (jl n' A' L.d') A x y ≤
      eQry2Tθ L TQ (jl n' A' L.d') A 0 0 + mchgX (Function.update (fun _ => (0, 0)) i (x, y)))
    (hM1 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((A - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((A - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ L.t)
    (hM2 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((2 ^ h + (θ' i).2 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((2 ^ h + (θ i).2 : ℕ) : ℝ≥0∞) ^ L.t) :
    ASpecFam (grp6T TQ (L.kq + 1) >>= fun qv =>
        queryOpenings i (List.ofFn fun k => (qPos L qv k : ℕ)) >>= fun rows =>
        pure (qv, rows))
      Pre Post εmax := by
  classical
  let done : ℕ → ℕ := fun m => min L.t (m * c)
  let rem : ℕ → ℕ := fun m => L.t - done m
  let dm : ℕ → ℕ := fun m => done (m + 1) - done m
  let getW : List Ev → Word := fun h₀ =>
    match (commits h₀)[i]? with | some (_, _, Wc) => Wc | none => fun _ => []
  let getS : List Ev → Finset (Fin (2 ^ h)) := fun h₀ =>
    if hp : Pre h₀ then (hGood_wit h₀ hp).choose else ∅
  let okPref : List Ev → List E2 → List Snap → Prop := fun h₀ xs σs =>
    ∀ r : Fin (done xs.length),
      drawDig h (xs.getD (r.val / c) 0) (r.val % c) ∈
        getS h₀ ∪ ambigPos h (getW h₀) (σs.getD (r.val / c) (fun _ _ => ∅)) i
  let prodCard : List Ev → List E2 → List Snap → ENNReal := fun h₀ xs σs =>
    ∏ r : Fin (done xs.length),
      (((σs.getD (r.val / c) (fun _ _ => ∅)) i (drawDig h (xs.getD (r.val / c) 0) (r.val % c)).val).card : ENNReal)
  let lamCoef : ENNReal := (((L.t + 2) * jl n' A' L.d' : ℕ) : ENNReal) / (Fintype.card E2 : ENNReal)
  let pEff : Amb → ENNReal := fun θ => (((A - 1 + (θ i).1 : ℕ) : ENNReal) / ((2 ^ h : ℕ) : ENNReal))
  let pRow : Amb → ENNReal := fun θ => (((2 ^ h + (θ i).2 : ℕ) : ENNReal) / ((2 ^ h : ℕ) : ENNReal))
  let Φ : Amb → List Ev → List E2 → List Snap → ENNReal := fun θ h₀ xs σs =>
    if xs.length ≤ L.kq + 1 then
      (if okPref h₀ xs σs then pEff θ ^ rem xs.length else 0) +
      prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef
    else
      if ∃ rows, AnsOK h₀ σs i (List.ofFn fun k => (qPos L xs k : ℕ)) rows ∧ ¬ Good h₀ xs rows then 1 else 0
  let eQ : Amb → ENNReal := fun θ => eQry2Tθ L TQ (jl n' A' L.d') A (θ i).1 (θ i).2
  have hqPos_eq : ∀ (xs : List E2) (r : Fin L.t),
      qPos L xs r = drawDig h (xs.getD (r.val / c) 0) (r.val % c) := fun xs r => by
    unfold qPos; rw [hpos_eq]; rfl
  have hdone_full : done (L.kq + 1) = L.t := Nat.min_eq_left ht
  have hrem_full : rem (L.kq + 1) = 0 := by simp [rem, hdone_full]
  have hΦ0 : ∀ θ h₀, Pre h₀ → thrP TQ * Φ θ h₀ [] [] ≤ eQ θ := by
    intro θ h₀ hp
    have hdone0 : done 0 = 0 := by simp [done]
    have hrem0 : rem 0 = L.t := by simp [rem, hdone0]
    have hok0 : okPref h₀ [] [] := fun r => absurd r.isLt (by simp [hdone0])
    have hprod0 : prodCard h₀ [] [] = 1 := by
      unfold prodCard
      rw [Finset.prod_eq_one]
      intro r; exact absurd r.isLt (by simp [hdone0])
    simp only [Φ, List.length_nil, Nat.zero_le, ↓reduceIte, hok0, hrem0, hprod0, one_mul]
    simp only [eQ, eQry2Tθ]
    refine mul_le_mul' le_rfl (le_of_eq ?_)
    rw [add_comm, mul_comm]
  have hΦstep : ∀ θ h₀ xs σs σ, Pre h₀ → xs.length ≤ L.kq + 1 → σs.length = xs.length → SnapOKθ θ h₀ σ →
      (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, Φ θ h₀ (xs ++ [y]) (σs ++ [σ]) ≤ Φ θ h₀ xs σs := by
    intro θ h₀ xs σs σ hp hle hlen hσ
    obtain ⟨wd, Wc, hcom_i, hvals_c⟩ := hcom h₀ hp
    have hgetW : getW h₀ = Wc := by simp [getW, hcom_i]
    have hScard : (getS h₀).card ≤ A - 1 := by simp only [getS, hp, ↓reduceDIte]; exact (hGood_wit h₀ hp).choose_spec.1
    by_cases hlt : xs.length < L.kq + 1
    · -- Position draw `m = xs.length ≤ L.kq`
      set m := xs.length
      have hlen_y : ∀ y : E2, (xs ++ [y]).length = m + 1 := fun _ => by simp [m]
      have hle1 : ∀ y : E2, (xs ++ [y]).length ≤ L.kq + 1 := fun y => by rw [hlen_y y]; omega
      have hdm_le : dm m ≤ c := by
        unfold dm done
        have : (m + 1) * c = m * c + c := by ring
        omega
      have hdone_add : done (m + 1) = done m + dm m := by
        unfold dm done
        have : (m + 1) * c = m * c + c := by ring
        omega
      have hrem_add : rem m = dm m + rem (m + 1) := by
        unfold rem
        have h1 : done (m + 1) ≤ L.t := Nat.min_le_left _ _
        omega
      have hdone_eq_mc : ∀ r : ℕ, done m ≤ r → r < done (m + 1) → r / c = m ∧ r % c = r - done m := by
        intro r hr1 hr2
        have hmul1 : (m + 1) * c = m * c + c := by ring
        have hlt_mc : m * c < L.t := by
          by_contra hge
          have h1 : done m = L.t := Nat.min_eq_left (by omega)
          have h2 : done (m + 1) = L.t := Nat.min_eq_left (by omega)
          omega
        have hdm_eq : done m = m * c := Nat.min_eq_right (by omega)
        have hdm1_le : done (m + 1) ≤ (m + 1) * c := Nat.min_le_right _ _
        have hr_lo : m * c ≤ r := by omega
        have hr_hi : r < m * c + c := by omega
        have hdiv : r / c = m := by
          have hr_eq : r = c * m + (r - m * c) := by rw [Nat.mul_comm c m]; omega
          rw [hr_eq, Nat.mul_add_div hc, Nat.div_eq_of_lt (by omega), add_zero]
        have hmod : r % c = r - m * c := by
          have hda := Nat.div_add_mod r c
          rw [hdiv, Nat.mul_comm c m] at hda; omega
        exact ⟨hdiv, by omega⟩
      have hget_old : ∀ (y : E2) (r : ℕ), r < done m →
          (xs ++ [y]).getD (r / c) 0 = xs.getD (r / c) 0 ∧
          (σs ++ [σ]).getD (r / c) (fun _ _ => ∅) = σs.getD (r / c) (fun _ _ => ∅) := by
        intro y r hr
        have hr_mc : r < m * c := lt_of_lt_of_le hr (Nat.min_le_right _ _)
        have hrc : r / c < m := (Nat.div_lt_iff_lt_mul hc).mpr hr_mc
        have h1 : r / c < xs.length := hrc
        have h2 : r / c < σs.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_append_left h2, and_self]
      have hget_new : ∀ (y : E2),
          (xs ++ [y]).getD m 0 = y ∧ (σs ++ [σ]).getD m (fun _ _ => ∅) = σ := by
        intro y
        have h1 : (xs ++ [y]).getD m 0 = y := by
          rw [List.getD_eq_getElem?_getD, show m = xs.length from rfl, List.getElem?_concat_length]; rfl
        have h2 : (σs ++ [σ]).getD m (fun _ _ => ∅) = σ := by
          rw [List.getD_eq_getElem?_getD, show m = σs.length from hlen.symm, List.getElem?_concat_length]; rfl
        exact ⟨h1, h2⟩
      have hok_split : ∀ y : E2, okPref h₀ (xs ++ [y]) (σs ++ [σ]) ↔
          okPref h₀ xs σs ∧ ∀ u : Fin (dm m), drawDig h y u.val ∈ getS h₀ ∪ ambigPos h Wc σ i := by
        intro y
        have hdone_y : done (xs ++ [y]).length = done (m + 1) := by rw [hlen_y y]
        unfold okPref
        constructor
        · intro hall
          refine ⟨fun r => ?_, fun u => ?_⟩
          · have hrlt : r.val < done m := r.isLt
            have hlt' : r.val < done (xs ++ [y]).length := by rw [hdone_y]; omega
            have h := hall ⟨r.val, hlt'⟩
            have ho := hget_old y r.val hrlt
            simpa only [ho.1, ho.2] using h
          · have hult := u.isLt
            have hlt1 : done m + u.val < done (m + 1) := by omega
            have hlt' : done m + u.val < done (xs ++ [y]).length := by rw [hdone_y]; exact hlt1
            have h := hall ⟨done m + u.val, hlt'⟩
            obtain ⟨hdiv, hmod⟩ := hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) hlt1
            have hmod' : (done m + u.val) % c = u.val := by omega
            have hn := hget_new y
            simpa only [hdiv, hmod', hn.1, hn.2, hgetW] using h
        · rintro ⟨hold, hnew⟩ r
          have hrlt : r.val < done (m + 1) := by rw [← hdone_y]; exact r.isLt
          by_cases hr : r.val < done m
          · have ho := hget_old y r.val hr
            simpa only [ho.1, ho.2] using hold ⟨r.val, hr⟩
          · obtain ⟨hdiv, hmod⟩ := hdone_eq_mc r.val (by omega) hrlt
            have hu : r.val - done m < dm m := by omega
            have hn := hget_new y
            simpa only [hdiv, hmod, hn.1, hn.2, hgetW] using hnew ⟨r.val - done m, hu⟩
      have hprod_split : ∀ y : E2, prodCard h₀ (xs ++ [y]) (σs ++ [σ]) =
          prodCard h₀ xs σs * ∏ u : Fin (dm m), ((σ i (drawDig h y u.val).val).card : ENNReal) := by
        intro y
        have hdone_y : done (xs ++ [y]).length = done m + dm m := by rw [hlen_y y, hdone_add]
        unfold prodCard
        have hfin_eq : (∏ r : Fin (done (xs ++ [y]).length),
            ((((σs ++ [σ]).getD (r.val / c) (fun _ _ => ∅)) i
              (drawDig h ((xs ++ [y]).getD (r.val / c) 0) (r.val % c)).val).card : ENNReal)) =
            (∏ r : Fin (done m + dm m),
              ((((σs ++ [σ]).getD (r.val / c) (fun _ _ => ∅)) i
                (drawDig h ((xs ++ [y]).getD (r.val / c) 0) (r.val % c)).val).card : ENNReal)) := by
          refine Finset.prod_bij (fun r _ => ⟨r.val, by rw [← hdone_y]; exact r.isLt⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun r _ => ⟨⟨r.val, by rw [hdone_y]; exact r.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hfin_eq, Fin.prod_univ_add]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => ?_
          have ho := hget_old y r.val r.isLt
          simp only [Fin.val_castAdd, ho.1, ho.2]
        · refine Finset.prod_congr rfl fun u _ => ?_
          have hult := u.isLt
          obtain ⟨hdiv, hmod⟩ := hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) (by omega)
          have hmod' : (done m + u.val) % c = u.val := by omega
          have hn := hget_new y
          simp only [Fin.val_natAdd, hdiv, hmod', hn.1, hn.2]
      -- Now evaluate the expectation over `y : E2`
      have hle_xs : xs.length ≤ L.kq + 1 := hle
      simp only [Φ, hle_xs, ↓reduceIte, hle1]
      rw [Finset.sum_add_distrib, mul_add]
      refine add_le_add ?_ ?_
      · -- Term 1: `okPref` indicator
        by_cases hok : okPref h₀ xs σs
        · simp only [hok, ↓reduceIte, hok_split, true_and]
          set S_eff := getS h₀ ∪ ambigPos h Wc σ i
          have hSeff_card : S_eff.card ≤ A - 1 + (θ i).1 := by
            have ha := card_ambigPos_leθ hσ hcom_i
            have hu := Finset.card_union_le (getS h₀) (ambigPos h Wc σ i)
            show (getS h₀ ∪ ambigPos h Wc σ i).card ≤ A - 1 + (θ i).1
            omega
          have hite_prod : ∀ y : E2, (if ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff then pEff θ ^ rem (m + 1) else 0) =
              (∏ u : Fin (dm m), (if drawDig h y u.val ∈ S_eff then (1 : ENNReal) else 0)) * pEff θ ^ rem (m + 1) := by
            intro y
            by_cases hall : ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff
            · rw [ite_eq_left hall, Finset.prod_eq_one (fun u _ => ite_eq_left (hall u)), one_mul]
            · rw [ite_eq_right hall]
              push Not at hall; obtain ⟨u0, hu0⟩ := hall
              rw [Finset.prod_eq_zero (Finset.mem_univ u0) (ite_eq_right hu0), zero_mul]
          simp_rw [hlen_y, hite_prod, ← Finset.sum_mul, ← mul_assoc]
          rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => if p ∈ S_eff then (1 : ENNReal) else 0)]
          have hsum_ind : ∑ p : Fin (2 ^ h), (if p ∈ S_eff then (1 : ENNReal) else 0) = (S_eff.card : ENNReal) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext p; simp
          rw [hsum_ind, hrem_add, pow_add]
          refine mul_le_mul' (pow_le_pow_left' ?_ _) le_rfl
          exact ENNReal.div_le_div_right (by exact_mod_cast hSeff_card) _
        · simp only [hok, ↓reduceIte, hok_split, false_and, Finset.sum_const_zero, mul_zero, le_rfl]
      · -- Term 2: `prodCard`
        simp_rw [hlen_y, hprod_split]
        have hfact : ∀ y : E2,
            prodCard h₀ xs σs * (∏ u : Fin (dm m), ((σ i (drawDig h y u.val).val).card : ENNReal)) *
              pRow θ ^ rem (m + 1) * lamCoef =
            (∏ u : Fin (dm m), ((σ i (drawDig h y u.val).val).card : ENNReal)) *
              (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef) := fun y => by ring
        simp_rw [hfact, ← Finset.sum_mul, ← mul_assoc]
        rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => ((σ i p.val).card : ENNReal))]
        have hsum_le := sum_snap_card_leθ hσ hcom_i
        have hpow_le : ((∑ p : Fin (2 ^ h), ((σ i p.val).card : ENNReal)) / ((2 ^ h : ℕ) : ENNReal)) ^ dm m ≤
            pRow θ ^ dm m := pow_le_pow_left' (ENNReal.div_le_div_right hsum_le _) _
        calc ((∑ p : Fin (2 ^ h), ((σ i p.val).card : ENNReal)) / ((2 ^ h : ℕ) : ENNReal)) ^ dm m *
              prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef
            = ((∑ p : Fin (2 ^ h), ((σ i p.val).card : ENNReal)) / ((2 ^ h : ℕ) : ENNReal)) ^ dm m *
                (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef) := by ring
          _ ≤ pRow θ ^ dm m * (prodCard h₀ xs σs * pRow θ ^ rem (m + 1) * lamCoef) := mul_le_mul' hpow_le le_rfl
          _ = prodCard h₀ xs σs * pRow θ ^ rem m * lamCoef := by rw [hrem_add, pow_add]; ring
    · -- Final draw `lam` (`xs.length = L.kq + 1`)!
      have hlen_eq : xs.length = L.kq + 1 := by omega
      have hnot_le : ∀ y : E2, ¬ (xs ++ [y]).length ≤ L.kq + 1 := fun _ => by simp; omega
      simp only [Φ, hnot_le, hlen_eq, le_rfl, ↓reduceIte, hrem_full, pow_zero, mul_one]
      by_cases hok : okPref h₀ xs σs
      · -- `okPref` holds -> RHS ≥ 1 ≥ avg_y (if ... then 1 else 0)!
        simp only [hok, ↓reduceIte]
        refine le_trans ?_ le_self_add
        calc (Fintype.card E2 : ENNReal)⁻¹ * ∑ y : E2, (if ∃ rows, _ then (1 : ENNReal) else 0)
            ≤ (Fintype.card E2 : ENNReal)⁻¹ * ∑ _y : E2, (1 : ENNReal) := by
              gcongr with y; split_ifs <;> simp
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
      · -- `¬ okPref` -> every bad `(rows, U)` has `coefQ2 ≠ 0` -> at most `prodCard * (t + 2) * L'` bad `lam`!
        simp only [hok, ↓reduceIte, zero_add]
        set ps : Fin L.t → Fin (2 ^ h) := fun r => drawDig h (xs.getD (r.val / c) 0) (r.val % c)
        have hps_eq : ∀ (y : E2) (r : Fin L.t), qPos L (xs ++ [y]) r = ps r := fun y r => by
          rw [hqPos_eq]
          have hrc : r.val / c < xs.length := by
            rw [hlen_eq]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r.isLt ht)
          simp only [ps, List.getD_eq_getElem?_getD, List.getElem?_append_left hrc]
        have hlam_eq : ∀ y : E2, qLam L (xs ++ [y]) = y := fun y => by
          unfold qLam
          rw [List.getD_eq_getElem?_getD, ← hlen_eq, List.getElem?_concat_length]; rfl
        let validF : Finset (Fin L.t → List K) :=
          Fintype.piFinset fun r : Fin L.t => (σs.getD (r.val / c) (fun _ _ => ∅)) i (ps r).val
        have hcard_validF : (validF.card : ENNReal) = prodCard h₀ xs σs := by
          have hdeq : done xs.length = L.t := by rw [hlen_eq, hdone_full]
          rw [Fintype.card_piFinset, Nat.cast_prod]
          unfold prodCard
          refine Finset.prod_bij (fun r _ => ⟨r.val, by rw [hdeq]; exact r.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun r _ => ⟨⟨r.val, by have hr := r.isLt; omega⟩,
              Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        set Ls := tupleList L.dom' (nxt (commits h₀)) A' L.d'
        let badL : (Fin L.t → List K) × Tup E2 m' → Finset E2 := fun pU =>
          Finset.univ.filter fun lam : E2 =>
            let co := coefQ2 L W σv y y' z z' ps (vals hi ps (List.ofFn pU.1)) pU.2
            co ≠ 0 ∧ ∑ j : Fin (L.t + 3), co j * lam ^ (j : ℕ) = 0
        have hbad_sub : (Finset.univ.filter fun lam : E2 =>
            ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
              ¬ Good h₀ (xs ++ [lam]) rows) ⊆ (validF ×ˢ Ls).biUnion badL := by
          intro lam hlam
          obtain ⟨rows, hans, hng⟩ := (Finset.mem_filter.mp hlam).2
          obtain ⟨ht', wd', Wc', hc', hrlen, hr_mem⟩ := hans
          rw [hcom_i, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc'
          obtain ⟨rfl, rfl, rfl⟩ := hc'
          have hrlen' : rows.length = L.t := by simpa using hrlen
          let f : Fin L.t → List K := fun r => rows[r.val]'(by omega)
          have hf_eq : List.ofFn f = rows := List.ext_getElem (by simp [hrlen']) fun r h1 h2 => by simp [f]
          have hf_mem : f ∈ validF := by
            rw [Fintype.mem_piFinset]
            intro r
            have hr' := hr_mem r.val (by simp)
            have hrc : r.val / c < σs.length := by
              rw [hlen, hlen_eq]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r.isLt ht)
            rw [hc_eq, List.getElem?_append_left hrc] at hr'
            have hget : (σs.getD (r.val / c) (fun _ _ => ∅)) = σs[r.val / c]'hrc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrc]; rfl
            rw [hget]
            rw [List.getElem?_eq_getElem hrc] at hr'
            have hps_r : (List.ofFn fun k : Fin L.t => (qPos L (xs ++ [lam]) k : ℕ))[r.val]'(by simp) % 2 ^ h =
                (ps r).val := by
              rw [List.getElem_ofFn, hps_eq lam r, Nat.mod_eq_of_lt (ps r).isLt]
            have hrow_r : rows.getD r.val [] = f r :=
              List.getD_eq_getElem _ _ (by omega)
            simpa only [hrow_r, hps_r] using hr'
          obtain ⟨U, hU, hgl, hzero⟩ := (hGood_wit h₀ hp).choose_spec.2 (xs ++ [lam]) rows
            (by simp [hlen_eq]) hrlen' hng
          have hps_fun : qPos L (xs ++ [lam]) = ps := funext (hps_eq lam)
          rw [hps_fun, hlam_eq lam, ← hf_eq] at hgl
          rw [hps_fun, ← hf_eq] at hzero
          have hco_ne : coefQ2 L W σv y y' z z' ps (vals hi ps (List.ofFn f)) U ≠ 0 := by
            intro hco0
            apply hok
            intro r
            have hdeq : done xs.length = L.t := by rw [hlen_eq, hdone_full]
            have hr_lt : r.val < L.t := by have hr := r.isLt; omega
            let r' : Fin L.t := ⟨r.val, hr_lt⟩
            by_cases hcan : f r' = Wc (ps r').val
            · have hget_f : (List.ofFn f).getD r'.val [] = Wc (ps r').val := by
                rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; exact hcan
              have hv := hvals_c ps (List.ofFn f) r' (by simp) hget_f
              refine Finset.mem_union_left _ ?_
              simp only [getS, hp, ↓reduceDIte]
              exact hzero hco0 r' hv
            · refine Finset.mem_union_right _ ?_
              rw [hgetW]
              simp only [ambigPos, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨f r', Fintype.mem_piFinset.mp hf_mem r', hcan⟩
          refine Finset.mem_biUnion.mpr ⟨(f, U), Finset.mem_product.mpr ⟨hf_mem, hU⟩, ?_⟩
          simp only [badL, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hco_ne, by rw [← glued2_sub, hgl, sub_self]⟩
        have hbadL_card : ∀ pU ∈ validF ×ˢ Ls, (badL pU).card ≤ L.t + 2 := by
          intro pU _
          set co := coefQ2 L W σv y y' z z' ps (vals hi ps (List.ofFn pU.1)) pU.2
          by_cases hco : co = 0
          · have : badL pU = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1 hco
            rw [this]; simp
          · have hsub : badL pU ⊆ Finset.univ.filter fun lam : E2 => ∑ j : Fin (L.t + 3), co j * lam ^ (j : ℕ) = 0 := by
              intro lam hlam
              simp only [badL, Finset.mem_filter, Finset.mem_univ, true_and] at hlam ⊢
              exact hlam.2
            exact (Finset.card_le_card hsub).trans
              (LeanVM.Protocol.Whir.card_powerBatch_eq_zero_le co (Function.ne_iff.mp hco))
        have hcard_le : ((Finset.univ.filter fun lam : E2 =>
            ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
              ¬ Good h₀ (xs ++ [lam]) rows).card : ENNReal) ≤
            prodCard h₀ xs σs * (((L.t + 2) * jl n' A' L.d' : ℕ) : ENNReal) := by
          have hnat : (Finset.univ.filter fun lam : E2 =>
              ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
                ¬ Good h₀ (xs ++ [lam]) rows).card ≤
              validF.card * ((L.t + 2) * jl n' A' L.d') := by
            calc _ ≤ ((validF ×ˢ Ls).biUnion badL).card := Finset.card_le_card hbad_sub
              _ ≤ ∑ pU ∈ validF ×ˢ Ls, (badL pU).card := Finset.card_biUnion_le
              _ ≤ ∑ _pU ∈ validF ×ˢ Ls, (L.t + 2) := Finset.sum_le_sum hbadL_card
              _ = validF.card * Ls.card * (L.t + 2) := by
                  rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
              _ ≤ validF.card * jl n' A' L.d' * (L.t + 2) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_tupleList_le_jl L.dom' _ A' L.d' hgap))
              _ = validF.card * ((L.t + 2) * jl n' A' L.d') := by ring
          calc _ ≤ ((validF.card * ((L.t + 2) * jl n' A' L.d') : ℕ) : ENNReal) := by exact_mod_cast hnat
            _ = prodCard h₀ xs σs * (((L.t + 2) * jl n' A' L.d' : ℕ) : ENNReal) := by
                rw [Nat.cast_mul, hcard_validF]
        have hsum_ind : ∑ y : E2, (if ∃ rows, AnsOK h₀ (σs ++ [σ]) i
              (List.ofFn fun k => (qPos L (xs ++ [y]) k : ℕ)) rows ∧ ¬ Good h₀ (xs ++ [y]) rows
              then (1 : ENNReal) else 0) =
            ((Finset.univ.filter fun lam : E2 =>
              ∃ rows, AnsOK h₀ (σs ++ [σ]) i (List.ofFn fun k => (qPos L (xs ++ [lam]) k : ℕ)) rows ∧
                ¬ Good h₀ (xs ++ [lam]) rows).card : ENNReal) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_ind]
        calc (Fintype.card E2 : ENNReal)⁻¹ * _
            ≤ (Fintype.card E2 : ENNReal)⁻¹ * (prodCard h₀ xs σs * (((L.t + 2) * jl n' A' L.d' : ℕ) : ENNReal)) :=
              mul_le_mul' le_rfl hcard_le
          _ = prodCard h₀ xs σs * lamCoef := by
              unfold lamCoef; rw [div_eq_mul_inv]; ring
  have hΦleaf : ∀ θ h₀ xs σs rows, Pre h₀ → xs.length = L.kq + 1 + 1 → σs.length = L.kq + 1 + 1 →
      AnsOK h₀ σs i (List.ofFn fun k => (qPos L xs k : ℕ)) rows → ¬ Good h₀ xs rows → 1 ≤ Φ θ h₀ xs σs := by
    intro θ h₀ xs σs rows _ hxl _ hans hng
    have hnot : ¬ xs.length ≤ L.kq + 1 := by omega
    simp only [Φ, hnot, ↓reduceIte]
    rw [ite_eq_left ⟨rows, hans, hng⟩]
  have hu1 : ∀ θ : Amb, A - 1 + (θ i).1 ≠ 0 := fun θ => by omega
  have hu2 : ∀ θ : Amb, 2 ^ h + (θ i).2 ≠ 0 := fun θ => by positivity
  have he : ∀ θ, eQ θ ≤ εmax + mchgX θ := fun θ =>
    (hX (θ i).1 (θ i).2).trans (add_le_add heQ (mchgX_mono (update_zero_le θ i le_rfl le_rfl)))
  have heraise : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * eQ θ' ≤ mchgM θ' * eQ θ := by
    intro θ θ' hθ
    simp only [eQ, eQry2Tθ]
    rw [mul_left_comm, mul_left_comm (mchgM θ')]
    refine mul_le_mul' le_rfl ?_
    rw [mul_add, mul_add]
    refine add_le_add ?_ (ratio_pow_le (hu1 θ) (Nat.add_le_add_left (hθ i).1 _) le_rfl (hM1 θ θ' hθ))
    rw [mul_left_comm, mul_left_comm (mchgM θ')]
    exact mul_le_mul' le_rfl (ratio_pow_le (hu2 θ) (Nat.add_le_add_left (hθ i).2 _) le_rfl (hM2 θ θ' hθ))
  have hΦraise : ∀ θ θ' : Amb, θ ≤ θ' → ∀ h₀ xs σs, mchgM θ * Φ θ' h₀ xs σs ≤ mchgM θ' * Φ θ h₀ xs σs := by
    intro θ θ' hθ h₀ xs σs
    simp only [Φ]
    split_ifs
    · rw [mul_add, mul_add]
      refine add_le_add ?_ ?_
      · exact ratio_pow_le (hu1 θ) (Nat.add_le_add_left (hθ i).1 _) (Nat.sub_le _ _) (hM1 θ θ' hθ)
      · have hr := ratio_pow_le (n := 2 ^ h) (r := rem xs.length) (hu2 θ) (Nat.add_le_add_left (hθ i).2 _)
          (Nat.sub_le _ _) (hM2 θ θ' hθ)
        calc mchgM θ * (prodCard h₀ xs σs * pRow θ' ^ rem xs.length * lamCoef)
            = prodCard h₀ xs σs * lamCoef * (mchgM θ * pRow θ' ^ rem xs.length) := by ring
          _ ≤ prodCard h₀ xs σs * lamCoef * (mchgM θ' * pRow θ ^ rem xs.length) := mul_le_mul' le_rfl hr
          _ = mchgM θ' * (prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef) := by ring
    · rw [mul_add, mul_add]
      refine add_le_add (by simp) ?_
      have hr := ratio_pow_le (n := 2 ^ h) (r := rem xs.length) (hu2 θ) (Nat.add_le_add_left (hθ i).2 _)
        (Nat.sub_le _ _) (hM2 θ θ' hθ)
      calc mchgM θ * (prodCard h₀ xs σs * pRow θ' ^ rem xs.length * lamCoef)
          = prodCard h₀ xs σs * lamCoef * (mchgM θ * pRow θ' ^ rem xs.length) := by ring
        _ ≤ prodCard h₀ xs σs * lamCoef * (mchgM θ' * pRow θ ^ rem xs.length) := mul_le_mul' le_rfl hr
        _ = mchgM θ' * (prodCard h₀ xs σs * pRow θ ^ rem xs.length * lamCoef) := by ring
    all_goals exact mul_le_mul' (mchgM_mono hθ) le_rfl
  have hPost' : ∀ h₀ xs rows a l, Pre h₀ → Good h₀ xs rows →
      VerifierProgram.ret (xs, rows) = VerifierProgram.ret a → commits l = [] → Post a (h₀ ++ l) :=
    fun h₀ xs rows a l hp hgd hret hcm => by
      simp only [VerifierProgram.ret.injEq] at hret; subst hret
      exact hPost h₀ xs rows l hp hgd hcm
  exact
    { S := fun θ => grp6T_query_ASpecθ θ TQ (L.kq + 1) i hTQ
        (fun qv => List.ofFn fun k => (qPos L qv k : ℕ))
        (fun qv rows => VerifierProgram.ret (qv, rows))
        (fun qv rows => Or.inl ⟨_, rfl⟩)
        Pre Good Post (εmax + mchgX θ) (eQ θ) (he θ) (Φ θ) (hΦ0 θ) (hΦstep θ) (hΦleaf θ) hPost'
      D_eq := fun θ θ' => by rw [grp6T_query_ASpecθ_D, grp6T_query_ASpecθ_D]
      raise := fun θ θ' hθ h₀ l σs => by
        rw [grp6T_query_ASpecθ_V, grp6T_query_ASpecθ_V]
        exact grp6TV_raise (mchgM_mono hθ) (heraise θ θ' hθ) (hΦraise θ θ' hθ) h₀ l σs }

open Classical in
/-- **Final query core on the family**. a′ `finQryASpec_core` with `heF` (at `A + deltaA i`) replaced by the base
row at `0`, its excess `hX` and the ratio law `hM1`; as for the tail core these pin the instance to tree `i`'s
deployed parameters (`hyps_deployed_fin`), and `hA : 2 ≤ A`. -/
noncomputable def finQryASpecθ_core {h : ℕ} (Fv : FinIface E2 (2 ^ h))
    (i Tq c : ℕ) (hTq : Tq ≤ 2 ^ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : Fv.t ≤ (Fv.kq + 1) * c)
    (hc_eq : mchgDrawC i = c) (hpos_eq : Fv.pos = posE2 h c (Fv.kq + 1) Fv.t hc ht)
    (fv : (Fin Fv.t → Fin (2 ^ h)) → List (List K) → Fin Fv.t → E2)
    (P : Tup E2 0) (cur : List (ℕ × ℕ × Word) → Wd E2 (2 ^ h) 0) (A : ℕ) (hA : 2 ≤ A)
    (chk : VerifierProgram Bool) (hchk_ret : ∃ b, chk = VerifierProgram.ret b)
    (Pre : List Ev → Prop)
    (hcom : ∀ h₀, Pre h₀ → ∃ wd Wc, (commits h₀)[i]? = some (h, wd, Wc) ∧
      ∀ ps rows (r : Fin Fv.t), rows.length = Fv.t → rows.getD r.val [] = Wc (ps r).val →
        fv ps rows r = cur (commits h₀) lane0 (ps r))
    (Post : Bool → List Ev → Prop)
    (hPost : ∀ h₀ b l, Pre h₀ → chk = VerifierProgram.ret b → commits l = [] →
      A ≤ (agree Fv.dom P (cur (commits h₀))).card → Post b (h₀ ++ l))
    (εmax : ℝ≥0∞) (heF : eFinTθ Fv Tq A 0 ≤ εmax)
    (hX : ∀ x, eFinTθ Fv Tq A x ≤ eFinTθ Fv Tq A 0 + mchgX (Function.update (fun _ => (0, 0)) i (x, 0)))
    (hM1 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((A - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ Fv.t ≤
      mchgM θ' * ((A - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ Fv.t) :
    ASpecFam (chalE2T.grpT Tq Fv.kq >>= fun qv ↦
      queryOpenings i (List.ofFn fun k ↦ (fPos Fv qv k : ℕ)) >>= fun rows ↦
      if ∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k)) then chk
      else VerifierProgram.fail) Pre Post εmax := by
  let done : ℕ → ℕ := fun m => min Fv.t (m * c)
  let rem : ℕ → ℕ := fun m => Fv.t - done m
  let dm : ℕ → ℕ := fun m => done (m + 1) - done m
  let getW : List Ev → Word := fun h₀ =>
    match (commits h₀)[i]? with | some (_, _, Wc) => Wc | none => fun _ => []
  let okPref : List Ev → List E2 → List Snap → Prop := fun h₀ xs σs =>
    ∀ r : Fin (done xs.length),
      drawDig h (xs.getD (r.val / c) 0) (r.val % c) ∈
        agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h (getW h₀) (σs.getD (r.val / c) (fun _ _ => ∅)) i
  let pEff : Amb → ℝ≥0∞ := fun θ => ((A - 1 + (θ i).1 : ℕ) : ℝ≥0∞) / ((2 ^ h : ℕ) : ℝ≥0∞)
  let Φ : Amb → List Ev → List E2 → List Snap → ℝ≥0∞ := fun θ h₀ xs σs =>
    if (agree Fv.dom P (cur (commits h₀))).card < A ∧ okPref h₀ xs σs then pEff θ ^ rem xs.length else 0
  let eF : Amb → ℝ≥0∞ := fun θ => eFinTθ Fv Tq A (θ i).1
  have hfPos_eq : ∀ (xs : List E2) (r : Fin Fv.t),
      fPos Fv xs r = drawDig h (xs.getD (r.val / c) 0) (r.val % c) := by
    intro xs r
    unfold fPos
    rw [hpos_eq]; rfl
  have hdone_full : done (Fv.kq + 1) = Fv.t := Nat.min_eq_left ht
  have hrem_full : rem (Fv.kq + 1) = 0 := by simp [rem, hdone_full]
  have hΦ0 : ∀ θ h₀, Pre h₀ → thrP Tq * Φ θ h₀ [] [] ≤ eF θ := by
    intro θ h₀ _
    have hdone0 : done 0 = 0 := by simp [done]
    have hrem0 : rem 0 = Fv.t := by simp [rem, hdone0]
    simp only [eF, eFinTθ]
    refine mul_le_mul' le_rfl ?_
    simp only [Φ, List.length_nil, hrem0]
    split_ifs
    · exact le_rfl
    · exact bot_le
  have hΦstep : ∀ θ h₀ xs σs σ, Pre h₀ → xs.length ≤ Fv.kq → σs.length = xs.length → SnapOKθ θ h₀ σ →
      (Fintype.card E2 : ℝ≥0∞)⁻¹ * ∑ y : E2, Φ θ h₀ (xs ++ [y]) (σs ++ [σ]) ≤ Φ θ h₀ xs σs := by
    intro θ h₀ xs σs σ hp _ hlen hσ
    obtain ⟨wd, Wc, hcom_i, -⟩ := hcom h₀ hp
    have hgetW : getW h₀ = Wc := by simp [getW, hcom_i]
    set m := xs.length
    have hlen_y : ∀ y : E2, (xs ++ [y]).length = m + 1 := fun _ => by simp [m]
    have hdm_le : dm m ≤ c := by
      unfold dm done
      have : (m + 1) * c = m * c + c := by ring
      omega
    have hdone_add : done (m + 1) = done m + dm m := by
      unfold dm done
      have : (m + 1) * c = m * c + c := by ring
      omega
    have hrem_add : rem m = dm m + rem (m + 1) := by
      unfold rem
      have h1 : done (m + 1) ≤ Fv.t := Nat.min_le_left _ _
      omega
    have hdone_eq_mc : ∀ r : ℕ, done m ≤ r → r < done (m + 1) → r / c = m ∧ r % c = r - done m := by
      intro r hr1 hr2
      have hmul1 : (m + 1) * c = m * c + c := by ring
      have hlt_mc : m * c < Fv.t := by
        by_contra hge
        have h1 : done m = Fv.t := Nat.min_eq_left (by omega)
        have h2 : done (m + 1) = Fv.t := Nat.min_eq_left (by omega)
        omega
      have hdm_eq : done m = m * c := Nat.min_eq_right (by omega)
      have hdm1_le : done (m + 1) ≤ (m + 1) * c := Nat.min_le_right _ _
      have hr_lo : m * c ≤ r := by omega
      have hr_hi : r < m * c + c := by omega
      have hdiv : r / c = m := by
        have hr_eq : r = c * m + (r - m * c) := by rw [Nat.mul_comm c m]; omega
        rw [hr_eq, Nat.mul_add_div hc, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : r % c = r - m * c := by
        have hda := Nat.div_add_mod r c
        rw [hdiv, Nat.mul_comm c m] at hda; omega
      exact ⟨hdiv, by omega⟩
    have hget_old : ∀ (y : E2) (r : ℕ), r < done m →
        (xs ++ [y]).getD (r / c) 0 = xs.getD (r / c) 0 ∧
        (σs ++ [σ]).getD (r / c) (fun _ _ => ∅) = σs.getD (r / c) (fun _ _ => ∅) := by
      intro y r hr
      have hr_mc : r < m * c := lt_of_lt_of_le hr (Nat.min_le_right _ _)
      have hrc : r / c < m := (Nat.div_lt_iff_lt_mul hc).mpr hr_mc
      have h1 : r / c < xs.length := hrc
      have h2 : r / c < σs.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_append_left h2, and_self]
    have hget_new : ∀ (y : E2),
        (xs ++ [y]).getD m 0 = y ∧ (σs ++ [σ]).getD m (fun _ _ => ∅) = σ := by
      intro y
      have h1 : (xs ++ [y]).getD m 0 = y := by
        rw [List.getD_eq_getElem?_getD, show m = xs.length from rfl, List.getElem?_concat_length]; rfl
      have h2 : (σs ++ [σ]).getD m (fun _ _ => ∅) = σ := by
        rw [List.getD_eq_getElem?_getD, show m = σs.length from hlen.symm, List.getElem?_concat_length]; rfl
      exact ⟨h1, h2⟩
    have hok_split : ∀ y : E2, okPref h₀ (xs ++ [y]) (σs ++ [σ]) ↔
        okPref h₀ xs σs ∧ ∀ u : Fin (dm m),
          drawDig h y u.val ∈ agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h Wc σ i := by
      intro y
      have hdone_y : done (xs ++ [y]).length = done (m + 1) := by rw [hlen_y y]
      unfold okPref
      constructor
      · intro hall
        refine ⟨fun r => ?_, fun u => ?_⟩
        · have hrlt : r.val < done m := r.isLt
          have hlt' : r.val < done (xs ++ [y]).length := by rw [hdone_y]; omega
          have h := hall ⟨r.val, hlt'⟩
          have ho := hget_old y r.val hrlt
          simpa only [ho.1, ho.2] using h
        · have hult := u.isLt
          have hlt1 : done m + u.val < done (m + 1) := by omega
          have hlt' : done m + u.val < done (xs ++ [y]).length := by rw [hdone_y]; exact hlt1
          have h := hall ⟨done m + u.val, hlt'⟩
          obtain ⟨hdiv, hmod⟩ := hdone_eq_mc (done m + u.val) (Nat.le_add_right _ _) hlt1
          have hmod' : (done m + u.val) % c = u.val := by omega
          have hn := hget_new y
          simpa only [hdiv, hmod', hn.1, hn.2, hgetW] using h
      · rintro ⟨hold, hnew⟩ r
        have hrlt : r.val < done (m + 1) := by rw [← hdone_y]; exact r.isLt
        by_cases hr : r.val < done m
        · have ho := hget_old y r.val hr
          simpa only [ho.1, ho.2] using hold ⟨r.val, hr⟩
        · obtain ⟨hdiv, hmod⟩ := hdone_eq_mc r.val (by omega) hrlt
          have hu : r.val - done m < dm m := by omega
          have hn := hget_new y
          simpa only [hdiv, hmod, hn.1, hn.2, hgetW] using hnew ⟨r.val - done m, hu⟩
    by_cases hcond : (agree Fv.dom P (cur (commits h₀))).card < A ∧ okPref h₀ xs σs
    · simp only [Φ, hcond, ↓reduceIte, hok_split, true_and]
      set S_eff := agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h Wc σ i
      have hSeff_card : S_eff.card ≤ A - 1 + (θ i).1 := by
        have ha := card_ambigPos_leθ hσ hcom_i
        have hu := Finset.card_union_le (agree Fv.dom P (cur (commits h₀))) (ambigPos h Wc σ i)
        show (agree Fv.dom P (cur (commits h₀)) ∪ ambigPos h Wc σ i).card ≤ A - 1 + (θ i).1
        have hlt := hcond.1
        omega
      have hite_prod : ∀ y : E2, (if ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff then pEff θ ^ rem (m + 1) else 0) =
          (∏ u : Fin (dm m), (if drawDig h y u.val ∈ S_eff then (1 : ℝ≥0∞) else 0)) * pEff θ ^ rem (m + 1) := by
        intro y
        by_cases hall : ∀ u : Fin (dm m), drawDig h y u.val ∈ S_eff
        · rw [ite_eq_left hall, Finset.prod_eq_one (fun u _ => ite_eq_left (hall u)), one_mul]
        · rw [ite_eq_right hall]
          push Not at hall; obtain ⟨u0, hu0⟩ := hall
          rw [Finset.prod_eq_zero (Finset.mem_univ u0) (ite_eq_right hu0), zero_mul]
      simp_rw [hlen_y, hite_prod, ← Finset.sum_mul, ← mul_assoc]
      rw [avg_e2_prod_drawDig hc hch hdm_le (fun p => if p ∈ S_eff then (1 : ℝ≥0∞) else 0)]
      have hsum_ind : ∑ p : Fin (2 ^ h), (if p ∈ S_eff then (1 : ℝ≥0∞) else 0) = (S_eff.card : ℝ≥0∞) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp
      rw [hsum_ind, hrem_add, pow_add]
      refine mul_le_mul' (pow_le_pow_left' ?_ _) le_rfl
      exact ENNReal.div_le_div_right (by exact_mod_cast hSeff_card) _
    · have hzero : ∀ y : E2, ¬ ((agree Fv.dom P (cur (commits h₀))).card < A ∧ okPref h₀ (xs ++ [y]) (σs ++ [σ])) := by
        intro y hy
        exact hcond ⟨hy.1, ((hok_split y).mp hy.2).1⟩
      simp only [Φ, hcond, hzero, ↓reduceIte, Finset.sum_const_zero, mul_zero, le_rfl]
  let Good : List Ev → List E2 → List (List K) → Prop := fun h₀ qv rows =>
    (∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k))) →
      A ≤ (agree Fv.dom P (cur (commits h₀))).card
  have hΦleaf : ∀ θ h₀ xs σs rows, Pre h₀ → xs.length = Fv.kq + 1 → σs.length = Fv.kq + 1 →
      AnsOK h₀ σs i (List.ofFn fun k => (fPos Fv xs k : ℕ)) rows → ¬ Good h₀ xs rows → 1 ≤ Φ θ h₀ xs σs := by
    intro θ h₀ xs σs rows hp hxl hsl hans hng
    obtain ⟨wd, Wc, hcom_i, hfv_c⟩ := hcom h₀ hp
    have hgetW : getW h₀ = Wc := by simp [getW, hcom_i]
    simp only [Good, not_imp, not_le] at hng
    obtain ⟨hall, hltA⟩ := hng
    obtain ⟨ht', wd', Wc', hc', hrlen, hr_mem⟩ := hans
    rw [hcom_i, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hc'
    obtain ⟨rfl, rfl, rfl⟩ := hc'
    have hrlen' : rows.length = Fv.t := by simpa using hrlen
    have hok : okPref h₀ xs σs := by
      intro r
      have hdeq : done xs.length = Fv.t := by rw [hxl, hdone_full]
      have hr_lt : r.val < Fv.t := by have hr := r.isLt; omega
      let r' : Fin Fv.t := ⟨r.val, hr_lt⟩
      have hdig : drawDig h (xs.getD (r.val / c) 0) (r.val % c) = fPos Fv xs r' := (hfPos_eq xs r').symm
      rw [hdig]
      by_cases hcan : rows.getD r'.val [] = Wc (fPos Fv xs r').val
      · refine Finset.mem_union_left _ ?_
        rw [mem_agree0]
        exact (hall r').symm.trans (hfv_c (fPos Fv xs) rows r' hrlen' hcan)
      · refine Finset.mem_union_right _ ?_
        rw [hgetW]
        simp only [ambigPos, Finset.mem_filter, Finset.mem_univ, true_and]
        have hr' := hr_mem r'.val (by simp)
        have hrc : r'.val / c < σs.length := by
          rw [hsl]; exact (Nat.div_lt_iff_lt_mul hc).mpr (lt_of_lt_of_le r'.isLt ht)
        rw [hc_eq, List.getElem?_eq_getElem hrc] at hr'
        have hget : (σs.getD (r'.val / c) (fun _ _ => ∅)) = σs[r'.val / c]'hrc := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrc]; rfl
        have hps_r : (List.ofFn fun k : Fin Fv.t => (fPos Fv xs k : ℕ))[r'.val]'(by simp) % 2 ^ h =
            (fPos Fv xs r').val := by
          rw [List.getElem_ofFn, Nat.mod_eq_of_lt (fPos Fv xs r').isLt]
        rw [hps_r] at hr'
        exact ⟨rows.getD r'.val [], by simpa only [r', hget] using hr', hcan⟩
    simp only [Φ, hltA, hok, and_self, ↓reduceIte, hxl, hrem_full, pow_zero, le_rfl]
  have hu : ∀ θ : Amb, A - 1 + (θ i).1 ≠ 0 := fun θ => by omega
  have he : ∀ θ, eF θ ≤ εmax + mchgX θ := fun θ =>
    (hX (θ i).1).trans (add_le_add heF (mchgX_mono (update_zero_le θ i le_rfl (Nat.zero_le _))))
  have heraise : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * eF θ' ≤ mchgM θ' * eF θ := by
    intro θ θ' hθ
    simp only [eF, eFinTθ]
    rw [mul_left_comm, mul_left_comm (mchgM θ')]
    exact mul_le_mul' le_rfl (ratio_pow_le (hu θ) (Nat.add_le_add_left (hθ i).1 _) le_rfl (hM1 θ θ' hθ))
  have hΦraise : ∀ θ θ' : Amb, θ ≤ θ' → ∀ h₀ xs σs, mchgM θ * Φ θ' h₀ xs σs ≤ mchgM θ' * Φ θ h₀ xs σs := by
    intro θ θ' hθ h₀ xs σs
    simp only [Φ]
    split_ifs
    · exact ratio_pow_le (hu θ) (Nat.add_le_add_left (hθ i).1 _) (Nat.sub_le _ _) (hM1 θ θ' hθ)
    · simp
  have hPost' : ∀ h₀ xs rows b l, Pre h₀ → Good h₀ xs rows →
      (if ∀ k, fv (fPos Fv xs) rows k = (P lane0).eval (Fv.dom (fPos Fv xs k)) then chk
        else VerifierProgram.fail) = VerifierProgram.ret b →
      commits l = [] → Post b (h₀ ++ l) := fun h₀ xs rows b l hp hgd hret hcm => by
    split_ifs at hret with hall
    exact hPost h₀ b l hp hret hcm (hgd hall)
  have hcont : ∀ (qv : List E2) (rows : List (List K)),
      (∃ b, (if ∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k)) then chk
        else VerifierProgram.fail) = VerifierProgram.ret b) ∨
      (if ∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k)) then chk
        else VerifierProgram.fail) = VerifierProgram.fail := fun qv rows => by
    split_ifs
    · exact Or.inl hchk_ret
    · exact Or.inr rfl
  exact
    { S := fun θ => grp6T_query_ASpecθ θ Tq Fv.kq i hTq
        (fun qv => List.ofFn fun k => (fPos Fv qv k : ℕ))
        (fun qv rows => if ∀ k, fv (fPos Fv qv) rows k = (P lane0).eval (Fv.dom (fPos Fv qv k)) then chk
          else VerifierProgram.fail)
        hcont Pre Good Post (εmax + mchgX θ) (eF θ) (he θ) (Φ θ) (hΦ0 θ) (hΦstep θ) (hΦleaf θ) hPost'
      D_eq := fun θ θ' => by rw [grp6T_query_ASpecθ_D, grp6T_query_ASpecθ_D]
      raise := fun θ θ' hθ h₀ l σs => by
        rw [grp6T_query_ASpecθ_V, grp6T_query_ASpecθ_V]
        exact grp6TV_raise (mchgM_mono hθ) (heraise θ θ' hθ) (hΦraise θ θ' hθ) h₀ l σs }

/-! ## Deployed-level non-vacuity of the cores' hypotheses (R1-3/R1-4, R2-2/R2-3) -/

/-- Proof helper: `mchgM` split at tree `i`. -/
theorem mchgM_split {i : ℕ} (hi : i < 3) (θ : Amb) :
    mchgM θ = mchgW1 i (θ i).1 * mchgP2 i (θ i).2 *
      ∏ j ∈ (Finset.range 3).erase i, (mchgW1 j (θ j).1 * mchgP2 j (θ j).2) :=
  (Finset.mul_prod_erase _ (fun j => mchgW1 j (θ j).1 * mchgP2 j (θ j).2) (Finset.mem_range.mpr hi)).symm

/-- Proof helper: the other trees' factor of `mchgM` is monotone. -/
theorem mchgRest_mono (i : ℕ) {θ θ' : Amb} (h : θ ≤ θ') :
    ∏ j ∈ (Finset.range 3).erase i, (mchgW1 j (θ j).1 * mchgP2 j (θ j).2) ≤
      ∏ j ∈ (Finset.range 3).erase i, (mchgW1 j (θ' j).1 * mchgP2 j (θ' j).2) :=
  Finset.prod_le_prod fun j _ => mul_le_mul' (mchgW1_mono j (h j).1) (mchgP2_mono j (h j).2)

/-- Proof helper: the first-term ratio law at tree `i`'s deployed parameters. -/
theorem hM1_at {i : ℕ} (hi : i < 3) :
    ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((treeA i - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ treeW i ≤
      mchgM θ' * ((treeA i - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ treeW i := by
  intro θ θ' hθ
  rw [mchgM_split hi θ, mchgM_split hi θ']
  have hkey : mchgW1 i (θ i).1 * ((treeA i - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ treeW i =
      mchgW1 i (θ' i).1 * ((treeA i - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ treeW i := by
    unfold mchgW1; simp only [div_eq_mul_inv, mul_pow]; ring
  calc _ = (mchgW1 i (θ i).1 * ((treeA i - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ treeW i) *
        (mchgP2 i (θ i).2 * ∏ j ∈ (Finset.range 3).erase i, (mchgW1 j (θ j).1 * mchgP2 j (θ j).2)) := by ring
    _ = (mchgW1 i (θ' i).1 * ((treeA i - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ treeW i) *
        (mchgP2 i (θ i).2 * ∏ j ∈ (Finset.range 3).erase i, (mchgW1 j (θ j).1 * mchgP2 j (θ j).2)) := by
      rw [hkey]
    _ ≤ (mchgW1 i (θ' i).1 * ((treeA i - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ treeW i) *
        (mchgP2 i (θ' i).2 * ∏ j ∈ (Finset.range 3).erase i, (mchgW1 j (θ' j).1 * mchgP2 j (θ' j).2)) :=
      mul_le_mul' le_rfl (mul_le_mul' (mchgP2_mono i (hθ i).2) (mchgRest_mono i hθ))
    _ = _ := by ring

/-- Proof helper: the row-term ratio law at tree `i`'s deployed parameters. -/
theorem hM2_at {i : ℕ} (hi : i < 3) :
    ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((2 ^ treeH i + (θ' i).2 : ℕ) : ℝ≥0∞) ^ treeW i ≤
      mchgM θ' * ((2 ^ treeH i + (θ i).2 : ℕ) : ℝ≥0∞) ^ treeW i := by
  intro θ θ' hθ
  rw [mchgM_split hi θ, mchgM_split hi θ']
  have hkey : mchgP2 i (θ i).2 * ((2 ^ treeH i + (θ' i).2 : ℕ) : ℝ≥0∞) ^ treeW i =
      mchgP2 i (θ' i).2 * ((2 ^ treeH i + (θ i).2 : ℕ) : ℝ≥0∞) ^ treeW i := by
    unfold mchgP2; simp only [div_eq_mul_inv, mul_pow]; ring
  calc _ = (mchgP2 i (θ i).2 * ((2 ^ treeH i + (θ' i).2 : ℕ) : ℝ≥0∞) ^ treeW i) *
        (mchgW1 i (θ i).1 * ∏ j ∈ (Finset.range 3).erase i, (mchgW1 j (θ j).1 * mchgP2 j (θ j).2)) := by ring
    _ = (mchgP2 i (θ' i).2 * ((2 ^ treeH i + (θ i).2 : ℕ) : ℝ≥0∞) ^ treeW i) *
        (mchgW1 i (θ i).1 * ∏ j ∈ (Finset.range 3).erase i, (mchgW1 j (θ j).1 * mchgP2 j (θ j).2)) := by
      rw [hkey]
    _ ≤ (mchgP2 i (θ' i).2 * ((2 ^ treeH i + (θ i).2 : ℕ) : ℝ≥0∞) ^ treeW i) *
        (mchgW1 i (θ' i).1 * ∏ j ∈ (Finset.range 3).erase i, (mchgW1 j (θ' j).1 * mchgP2 j (θ' j).2)) :=
      mul_le_mul' le_rfl (mul_le_mul' (mchgW1_mono i (hθ i).1) (mchgRest_mono i hθ))
    _ = _ := by ring

/-- Proof helper: `mchgX` at one tree's budget is that tree's term. -/
theorem mchgX_update {i : ℕ} (hi : i < 3) (x y : ℕ) :
    mchgX (Function.update (fun _ => (0, 0)) i (x, y)) =
      mchgEps1 i * (mchgW1 i x - 1) + mchgEps2 i * (mchgP2 i y - 1) := by
  unfold mchgX
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Function.update_apply, hji, mchgW1_zero (Finset.mem_range.mp hj), mchgP2_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-- Proof helper: the final group's escape at tree `i`'s deployed parameters. -/
theorem eFinTθ_deployed {i : ℕ} (hi : i < 3) (Fv : FinIface E2 (2 ^ treeH i)) (hFt : Fv.t = treeW i) (x : ℕ) :
    eFinTθ Fv (mchgQT.getD i 0) (treeA i) x = mchgEps1 i * mchgW1 i x := by
  unfold eFinTθ mchgEps1 mchgW1
  rw [hFt, mul_assoc, ← mul_pow]
  congr 2
  simp only [div_eq_mul_inv]
  rw [show ∀ a b c d : ℝ≥0∞, a * b * (c * d) = c * b * (a * d) by intros; ring,
    ENNReal.mul_inv_cancel (treeA_cast_ne_zero hi) (ENNReal.natCast_ne_top _), mul_one]

/-- **The cores' `hX`, `hM1`, `hM2` hold at tree `i`'s deployed parameters** (`A = treeA i`, `n = 2^treeH i`,
`t = treeW i`, `T = mchgQT i`, `Lst = nextList i`), for every tail interface of that shape. -/
theorem hyps_deployed {i n' m' : ℕ} (hi : i < 3) (L : TailIface E2 (2 ^ treeH i) n' m') (hLt : L.t = treeW i) :
    (∀ x y, eQry2Tθ L (mchgQT.getD i 0) (nextList i) (treeA i) x y ≤
      eQry2Tθ L (mchgQT.getD i 0) (nextList i) (treeA i) 0 0 + mchgX (Function.update (fun _ => (0, 0)) i (x, y))) ∧
    (∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((treeA i - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((treeA i - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ L.t) ∧
    (∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((2 ^ treeH i + (θ' i).2 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((2 ^ treeH i + (θ i).2 : ℕ) : ℝ≥0∞) ^ L.t) := by
  rw [hLt]
  refine ⟨fun x y => le_of_eq ?_, hM1_at hi, hM2_at hi⟩
  rw [eQry2Tθ_deployed hi L hLt, eQry2Tθ_deployed hi L hLt, mchgW1_zero hi, mchgP2_zero, mchgX_update hi]
  conv_lhs => rw [← add_tsub_cancel_of_le (one_le_mchgW1 hi x), ← add_tsub_cancel_of_le (one_le_mchgP2 i y)]
  ring

/-- The final core's `hX`, `hM1` at tree `i`'s deployed parameters. -/
theorem hyps_deployed_fin {i : ℕ} (hi : i < 3) (Fv : FinIface E2 (2 ^ treeH i)) (hFt : Fv.t = treeW i) :
    (∀ x, eFinTθ Fv (mchgQT.getD i 0) (treeA i) x ≤
      eFinTθ Fv (mchgQT.getD i 0) (treeA i) 0 + mchgX (Function.update (fun _ => (0, 0)) i (x, 0))) ∧
    (∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((treeA i - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ Fv.t ≤
      mchgM θ' * ((treeA i - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ Fv.t) := by
  refine ⟨fun x => le_of_eq ?_, hFt ▸ hM1_at hi⟩
  rw [eFinTθ_deployed hi Fv hFt, eFinTθ_deployed hi Fv hFt, mchgW1_zero hi, mchgX_update hi, mchgP2_zero,
    tsub_self, mul_zero, add_zero]
  conv_lhs => rw [← add_tsub_cancel_of_le (one_le_mchgW1 hi x)]
  ring

/-- The deployed thresholds are the ones the definitions read (`decide`): `A_i − 1 ≥ 1`, so `hA : 2 ≤ A` holds. -/
theorem tree_params_ctl :
    treeA 0 = 1498785 ∧ treeA 1 = 270139 ∧ treeA 2 = 696 ∧ treeW 0 = 24 ∧ treeW 1 = 18 ∧ treeW 2 = 9 ∧
    treeH 0 = 25 ∧ treeH 1 = 24 ∧ treeH 2 = 22 ∧ nextList 2 = 0 := by decide

/-! ## Controls -/

/-- `SnapOKθ` control (positive and negative): on one commitment of height `0`, width `1`, the canonical snapshot is
valid at budget `0`; one extra non-canonical row is invalid at `0` and valid at `(1, 1)` for that commitment. -/
theorem snapOKθ_ctl :
    let h : List Ev := [Ev.commit 0 1 (fun _ => [0])]
    let σc : Snap := fun i _ => if i = 0 then {[0]} else ∅
    let σ1 : Snap := fun i _ => if i = 0 then {[0], [1]} else ∅
    SnapOKθ (fun _ => (0, 0)) h σc ∧ ¬ SnapOKθ (fun _ => (0, 0)) h σ1 ∧
      SnapOKθ (Function.update (fun _ => (0, 0)) 0 (1, 1)) h σ1 := by
  intro h σc σ1
  have hcom : ∀ i ht wd (W : Word), (commits h)[i]? = some (ht, wd, W) →
      i = 0 ∧ ht = 0 ∧ wd = 1 ∧ W = fun _ => [0] := by
    intro i ht wd W hc
    cases i with
    | zero =>
      simp only [h, commits, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hc
      exact ⟨rfl, hc.1.symm, hc.2.1.symm, hc.2.2.symm⟩
    | succ i => simp [h, commits] at hc
  have h10 : ([1] : List K) ≠ [0] := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro i ht wd W hc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcom i ht wd W hc
    refine ⟨?_, ?_, ?_⟩
    · intro p r hr; simp [σc] at hr; simp [hr]
    · simp [σc]
    · simp [σc]
  · intro hok
    obtain ⟨-, h2, -⟩ := hok 0 0 1 (fun _ => [0]) (by simp [h, commits])
    have : ((Finset.range (2 ^ 0)).filter fun p => ∃ r ∈ σ1 0 p, r ≠ [0]).card = 1 := by
      simp [σ1, h10]
    rw [this] at h2
    exact absurd h2 (by norm_num)
  · intro i ht wd W hc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcom i ht wd W hc
    refine ⟨?_, ?_, ?_⟩
    · intro p r hr; simp [σ1] at hr; rcases hr with rfl | rfl <;> rfl
    · simp [σ1, h10]
    · simp [σ1, h10]

/-- Proof helper: one extra position of tree `0` strictly raises `W1`. -/
theorem one_lt_mchgW1_0_1 : 1 < mchgW1 0 1 := by
  unfold mchgW1
  have ha : treeA 0 - 1 = 1498784 := by decide
  have hw : treeW 0 = 24 := by decide
  rw [ha, hw]
  refine one_lt_pow₀ ?_ (by norm_num)
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast (by norm_num : 1498784 < 1498784 + 1)

/-- `mchgM`/`mchgX` controls: both are trivial at budget `0` and move at one extra position of tree `0`. -/
theorem mchgM_ctl : mchgM (fun _ => (0, 0)) = 1 ∧ 1 < mchgM (Function.update (fun _ => (0, 0)) 0 (1, 0)) := by
  have h0 := mchgW1_zero (show 0 < 3 by decide)
  have h1 := mchgW1_zero (show 1 < 3 by decide)
  have h2 := mchgW1_zero (show 2 < 3 by decide)
  refine ⟨?_, ?_⟩
  · simp [mchgM, Finset.prod_range_succ, h0, h1, h2, mchgP2_zero]
  · have : mchgM (Function.update (fun _ => (0, 0)) 0 (1, 0)) = mchgW1 0 1 := by
      simp [mchgM, Finset.prod_range_succ, Function.update_apply, h1, h2, mchgP2_zero]
    rw [this]; exact one_lt_mchgW1_0_1

theorem mchgX_ctl : mchgX (fun _ => (0, 0)) = 0 ∧ 0 < mchgX (Function.update (fun _ => (0, 0)) 0 (1, 0)) := by
  have h1 := mchgW1_zero (show 1 < 3 by decide)
  have h2 := mchgW1_zero (show 2 < 3 by decide)
  refine ⟨mchgX_zero, ?_⟩
  have : mchgX (Function.update (fun _ => (0, 0)) 0 (1, 0)) = mchgEps1 0 * (mchgW1 0 1 - 1) := by
    simp [mchgX, Finset.sum_range_succ, Function.update_apply, h1, h2, mchgP2_zero]
  rw [this]
  have hT : mchgQT.getD 0 0 ≠ 0 := by decide
  refine ENNReal.mul_pos ?_ (tsub_pos_of_lt one_lt_mchgW1_0_1).ne'
  unfold mchgEps1 thrP
  refine mul_ne_zero (ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hT, by simp⟩) (pow_ne_zero _ ?_)
  exact ENNReal.div_ne_zero.mpr ⟨treeA_cast_ne_zero (by decide), ENNReal.natCast_ne_top _⟩

/-- **Parameter fact behind `raise`, not a control of the law**: it does not mention `ASpecFam`, `raise` or any
potential `V`. It says only that the first factor of the tail core's potential at deployed tree `0`,
`(treeA 0 − 1 + θ₀)^(treeW 0)`, strictly rises from `θ = 0` to `θ' = (1, 0)` (`745552^30 < 745553^30`), so it fails only
if `treeA` or `treeW` degenerate. The real non-vacuity control of `raise` (`raise_nonvac`: one reachable state of a
deployed core with `(S θ').V > (S θ).V`) needs the core proof and is an exit condition of S2b. -/
theorem raise_neg :
    let θ : Amb := fun _ => (0, 0)
    let θ' : Amb := Function.update (fun _ => (0, 0)) 0 (1, 0)
    θ ≤ θ' ∧ ((treeA 0 - 1 + (θ 0).1 : ℕ) : ℝ≥0∞) ^ treeW 0 < ((treeA 0 - 1 + (θ' 0).1 : ℕ) : ℝ≥0∞) ^ treeW 0 := by
  intro θ θ'
  refine ⟨fun i => ?_, ?_⟩
  · by_cases h : i = 0
    · subst h; simp [θ, θ']
    · simp [θ, θ', Function.update_apply, h]
  · have hw : treeW 0 ≠ 0 := by decide
    simp only [θ, θ', Function.update_self]
    rw [← Nat.cast_pow, ← Nat.cast_pow]
    exact_mod_cast Nat.pow_lt_pow_left (by omega : treeA 0 - 1 + 0 < treeA 0 - 1 + 1) hw


end

/-! ### Adaptive MCHG query-group rules on the family (`tailASpecJ2`, `tailASpecU2`) and the hit factors -/

noncomputable section

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset Lvm.E2V Lvm6
  Lvm6.Params17BS
open scoped ENNReal NNReal

open Classical in
/-- **Adaptive doom spec of `tailP2`** under MCHG-Merkle (the θ-family: `eQry2Tθ` at the base row plus `mchgX θ`). -/
noncomputable def tailASpecJ2 {h n' m' : ℕ} (L : TailIface E2 (2 ^ h) n' m')
    (ht wd i TO TQ c : ℕ) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht_le : L.t ≤ (L.kq + 1) * c)
    (hc_eq : mchgDrawC i = c) (hpos_eq : L.pos = posE2 h c (L.kq + 1) L.t hc ht_le)
    (vals : List E2 → (Fin L.t → Fin (2 ^ h)) → List (List K) → Fin L.t → E2)
    (Rd : List (ℕ × ℕ × Word) → Prop)
    (cur : List (ℕ × ℕ × Word) → Wd E2 (2 ^ h) 0) (nxt : List (ℕ × ℕ × Word) → Wd E2 n' m')
    (W : Tup E2 0 →ₗ[E2] E2) (hWH : ∀ hi, W (L.hp hi) = 0) (σv : E2) (A A' : ℕ) (hA : 2 ≤ A)
    (B : List (ℕ × ℕ × Word) → Tup E2 0 → Prop)
    (hstab : ∀ cs cm, cs.length = i + 1 → Rd cs →
      cur (cs ++ [cm]) = cur cs ∧ B (cs ++ [cm]) = B cs ∧ Rd (cs ++ [cm]))
    (hcom : ∀ cs wd0 Wc, cs.length = i + 2 → Rd cs → cs[i]? = some (h, wd0, Wc) →
      ∀ hi ps rows (r : Fin L.t), rows.length = L.t → rows.getD r.val [] = Wc (ps r).val →
        vals hi ps rows r = qVals L (cur cs) hi ps r)
    (hgap : n' * L.d' < A' * A')
    {εmax : ENNReal}
    (heO : eOod2T L TO (jl n' A' L.d') < 1) (heOT : eOod2T L TO (jl n' A' L.d') ≤ εmax)
    (heQT : eQry2Tθ L TQ (jl n' A' L.d') A 0 0 ≤ εmax)
    (hX : ∀ x y, eQry2Tθ L TQ (jl n' A' L.d') A x y ≤
      eQry2Tθ L TQ (jl n' A' L.d') A 0 0 + mchgX (Function.update (fun _ => (0, 0)) i (x, y)))
    (hM1 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((A - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((A - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ L.t)
    (hM2 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((2 ^ h + (θ' i).2 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((2 ^ h + (θ i).2 : ℕ) : ℝ≥0∞) ^ L.t) :
    ASpecFam (tailP2 L chalE2T ht wd i TO TQ vals)
      (fun h₀ ↦ tailPre L i Rd cur W σv A B (commits h₀) ∧ ∃ wd0 Wc, (commits h₀)[i]? = some (h, wd0, Wc))
      (fun o h₀ ↦ ((commits h₀).length = i + 2 ∧ Rd (commits h₀) ∧
          ∃ wd1 Wc1, (commits h₀)[i + 1]? = some (ht, wd1, Wc1)) ∧
        tailPost2 L cur nxt W σv A A' B o (commits h₀)) εmax := by
  have h0 : (0 : ENNReal) ≤ εmax := bot_le
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    cs.length = i + 2 ∧ Rd cs ∧ (∃ wd0 Wc, cs[i]? = some (h, wd0, Wc)) ∧
      (∃ wd1 Wc1, cs[i + 1]? = some (ht, wd1, Wc1)) ∧ TViol L.dom (cur cs) W σv A L.d (B cs)
  unfold tailP2
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 L.nh) (reach_noGrind_zero (noGrind_readFs_chalE2 L.nh))
    ((readFsSpec chalE2 (Inv := fun cs ↦ tailPre L i Rd cur W σv A B cs ∧ ∃ wd0 Wc, cs[i]? = some (h, wd0, Wc))
      (T := 0) h0 h0 L.nh).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun hi ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_commit (noQuery_ret _)) (reach_noGrind_zero (noGrind_commit (noGrind_ret _)))
    (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) ht wd (fun h₀ word hP _ ↦ by
      rw [commits_append_commit]
      obtain ⟨⟨hl, hR, hT⟩, wd0, Wc, hci⟩ := hP
      obtain ⟨hcu, hb, hr⟩ := hstab _ (ht, wd, word) hl hR
      refine ⟨by simp [hl], hr, ⟨wd0, Wc, by rw [List.getElem?_append_left (by omega)]; exact hci⟩,
        ⟨wd, word, by rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl⟩,
        by rw [hcu, hb]; exact hT⟩) h0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec D1 εmax 0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_grp6T TO ((L.ko + 1) + L.ko)) (reach_noGrind_zero (noGrind_grp6T TO _))
    ((chalE2T.grpSpecT TO ((L.ko + 1) + L.ko) hTO D1
      (fun u cs ↦ D1 cs ∧ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
      (eOod2T L TO (jl n' A' L.d')) heO fun cs hI ↦ by
        refine le_trans (grpTE_mono E2 (Q := fun u ↦ ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
          fun u hu h ↦ hu ⟨hI, h⟩) ?_
        rw [grpTE_eq]; exact ood2_escape_le L TO (nxt cs) A' hgap).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) heOT le_rfl le_rfl)).bind' fun zv ↦ ?_
  set zz := ood2Split L (gv (k := (L.ko + 1) + (L.ko + 1)) zv)
  refine (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    ((readFSpec chalE2 (Inv := fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun y ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    ((readFSpec chalE2 (Inv := fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun y' ↦ ?_
  refine tailQryASpecθ_core L i TQ c hTQ hc hch ht_le hc_eq hpos_eq vals hi y y' zz.1 zz.2 cur nxt W σv A A' hA
    hgap (fun h₀ => D1 (commits h₀) ∧ OodOK2 L zz.1 zz.2 (nxt (commits h₀)) A')
    (fun h₀ hp => by
      obtain ⟨wd0, Wc, hc0⟩ := hp.1.2.2.1
      exact ⟨wd0, Wc, hc0, fun ps rows r hr heq => hcom (commits h₀) wd0 Wc hp.1.1 hp.1.2.1 hc0 hi ps rows r hr heq⟩)
    (fun h₀ qv rows => TViol L.dom' (nxt (commits h₀)) (glued2 L W zz.1 zz.2 (qLam L qv) (qPos L qv))
      (gluedC2 σv y y' (qLam L qv) (vals hi (qPos L qv) rows)) A' L.d'
      (nextB L A (cur (commits h₀)) (B (commits h₀)) hi))
    (fun h₀ hp => by
      set Ls := tupleList L.dom' (nxt (commits h₀)) A' L.d'
      set f := cur (commits h₀)
      set Bc := B (commits h₀)
      by_cases h0u : ∃ U₀ ∈ Ls, nextB L A f Bc hi U₀ ∧ W (L.φ U₀) = σv ∧ L.ood zz.1 U₀ = y ∧ L.ood zz.2 U₀ = y'
      · obtain ⟨U₀, hU₀, hB₀, hW₀, hy₀, hy₀'⟩ := h0u
        refine ⟨agree L.dom (L.cand hi U₀) f, ?_, ?_⟩
        · have hU₀' := (mem_tupleList _ _ _ _ U₀).mp hU₀
          by_contra hlt; have hAg : A ≤ (agree L.dom (L.cand hi U₀) f).card := by omega
          exact hp.1.2.2.2.2 _ (L.cand_deg U₀ hi hU₀'.1) hAg (hB₀ hAg) (by simp only [map_add, hWH, add_zero, hW₀])
        · intro qv rows _ _ hng
          simp only [TViol, not_forall, not_not, exists_prop] at hng
          obtain ⟨U, hUdeg, hUag, hUB, hgl⟩ := hng
          have hUmem : U ∈ Ls := (mem_tupleList _ _ _ _ U).mpr ⟨hUdeg, hUag⟩
          refine ⟨U, hUmem, hgl, fun hco0 r hvalr => ?_⟩
          have hkey : L.key U = L.key U₀ := by
            by_contra hk
            have e1 := congrFun hco0 (Fin.succ 0)
            have e2 := congrFun hco0 (Fin.succ (Fin.succ 0))
            simp only [coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at e1 e2
            rcases hp.2 U hUmem U₀ hU₀ hk with h1 | h2
            · exact h1 (e1.trans hy₀.symm)
            · exact h2 (e2.trans hy₀'.symm)
          have hφ := L.φ_key U U₀ hkey
          have er := congrFun hco0 r.succ.succ.succ
          simp only [coefQ2, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, evx, LinearMap.coe_mk, AddHom.coe_mk] at er
          rw [hvalr, qVals] at er
          rw [mem_agree0]
          simp only [TailIface.cand, Pi.add_apply, Polynomial.eval_add, ← hφ, er]
          ring
      · refine ⟨∅, by simp, fun qv rows _ _ hng => ?_⟩
        simp only [TViol, not_forall, not_not, exists_prop] at hng
        obtain ⟨U, hUdeg, hUag, hUB, hgl⟩ := hng
        have hUmem : U ∈ Ls := (mem_tupleList _ _ _ _ U).mpr ⟨hUdeg, hUag⟩
        refine ⟨U, hUmem, hgl, fun hco0 => False.elim (h0u ⟨U, hUmem, hUB, ?_, ?_, ?_⟩)⟩
        · simpa [coefQ2, sub_eq_zero] using congrFun hco0 0
        · simpa [coefQ2, sub_eq_zero] using congrFun hco0 (Fin.succ 0)
        · simpa only [coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] using
            congrFun hco0 (Fin.succ (Fin.succ 0)))
    (fun qr h₀ => ((commits h₀).length = i + 2 ∧ Rd (commits h₀) ∧
        ∃ wd1 Wc1, (commits h₀)[i + 1]? = some (ht, wd1, Wc1)) ∧
      TViol L.dom' (nxt (commits h₀)) (glued2 L W zz.1 zz.2 (qLam L qr.1) (qPos L qr.1))
        (gluedC2 σv y y' (qLam L qr.1) (vals hi (qPos L qr.1) qr.2)) A' L.d'
        (nextB L A (cur (commits h₀)) (B (commits h₀)) hi))
    (fun h₀ qv rows l hp hgd hcm => by
      have hc_eq' : commits (h₀ ++ l) = commits h₀ := by rw [VerifierProgram.commits_app, hcm, List.append_nil]
      rw [hc_eq']
      exact ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.2.1⟩, hgd⟩)
    εmax heQT hX hM1 hM2 |>.bind' fun qr ↦
  (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    ((readFSpec chalE2 (Inv := fun cs ↦ (cs.length = i + 2 ∧ Rd cs ∧ ∃ wd1 Wc1, cs[i + 1]? = some (ht, wd1, Wc1)) ∧
      TViol L.dom' (nxt cs) (glued2 L W zz.1 zz.2 (qLam L qr.1) (qPos L qr.1))
        (gluedC2 σv y y' (qLam L qr.1) (vals hi (qPos L qr.1) qr.2)) A' L.d'
        (nextB L A (cur cs) (B cs) hi)) h0).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun cSum ↦
  (ASpecFam.require (c := cSum = ∑ k : Fin L.t, (qLam L qr.1) ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k)
    (Post := fun _ h₀ ↦ ((commits h₀).length = i + 2 ∧ Rd (commits h₀) ∧
        ∃ wd1 Wc1, (commits h₀)[i + 1]? = some (ht, wd1, Wc1)) ∧
      tailPost2 L cur nxt W σv A A' B ⟨hi, zz.1, zz.2, y, y', qPos L qr.1, qLam L qr.1, cSum⟩ (commits h₀))
    fun _ hp hEq ↦ ⟨hp.1, by simp only [tailPost2]; rw [hEq, gluedCSum_eq]; exact hp.2⟩).bind' fun _ ↦
  ASpecFam.ret (Post := fun o h₀ ↦ ((commits h₀).length = i + 2 ∧ Rd (commits h₀) ∧
      ∃ wd1 Wc1, (commits h₀)[i + 1]? = some (ht, wd1, Wc1)) ∧
    tailPost2 L cur nxt W σv A A' B o (commits h₀)) ⟨hi, zz.1, zz.2, y, y', qPos L qr.1, qLam L qr.1, cSum⟩

open Classical in
/-- **Adaptive unconditional spec of `tailP2`** under MCHG-Merkle (the θ-family: `eQry2Tθ` at the base row plus `mchgX θ`). -/
noncomputable def tailASpecU2 {h n' m' : ℕ} (L : TailIface E2 (2 ^ h) n' m')
    (ht wd i TO TQ c : ℕ) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht_le : L.t ≤ (L.kq + 1) * c)
    (hc_eq : mchgDrawC i = c) (hpos_eq : L.pos = posE2 h c (L.kq + 1) L.t hc ht_le)
    (vals : List E2 → (Fin L.t → Fin (2 ^ h)) → List (List K) → Fin L.t → E2)
    (cur : List (ℕ × ℕ × Word) → Wd E2 (2 ^ h) 0) (nxt : List (ℕ × ℕ × Word) → Wd E2 n' m')
    (W : Tup E2 0 →ₗ[E2] E2) (σv : E2) (A A' : ℕ) (hA : 2 ≤ A)
    (hcom : ∀ cs wd0 Wc, cs.length = i + 2 → cs[i]? = some (h, wd0, Wc) →
      ∀ hi ps rows (r : Fin L.t), rows.length = L.t → rows.getD r.val [] = Wc (ps r).val →
        vals hi ps rows r = qVals L (cur cs) hi ps r)
    (hgap : n' * L.d' < A' * A')
    {εmax : ENNReal}
    (heO : eOod2T L TO (jl n' A' L.d') < 1) (heOT : eOod2T L TO (jl n' A' L.d') ≤ εmax)
    (heQT : eQry2Tθ L TQ (jl n' A' L.d') A 0 0 ≤ εmax)
    (hX : ∀ x y, eQry2Tθ L TQ (jl n' A' L.d') A x y ≤
      eQry2Tθ L TQ (jl n' A' L.d') A 0 0 + mchgX (Function.update (fun _ => (0, 0)) i (x, y)))
    (hM1 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((A - 1 + (θ' i).1 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((A - 1 + (θ i).1 : ℕ) : ℝ≥0∞) ^ L.t)
    (hM2 : ∀ θ θ' : Amb, θ ≤ θ' → mchgM θ * ((2 ^ h + (θ' i).2 : ℕ) : ℝ≥0∞) ^ L.t ≤
      mchgM θ' * ((2 ^ h + (θ i).2 : ℕ) : ℝ≥0∞) ^ L.t) :
    ASpecFam (tailP2 L chalE2T ht wd i TO TQ vals)
      (fun h₀ ↦ (commits h₀).length = i + 1 ∧ ∃ wd0 Wc, (commits h₀)[i]? = some (h, wd0, Wc))
      (fun o h₀ ↦ ((commits h₀).length = i + 2 ∧ ∃ wd1 Wc1, (commits h₀)[i + 1]? = some (ht, wd1, Wc1)) ∧
        TailFacts2 L (cur (commits h₀)) (nxt (commits h₀)) W σv A A' o) εmax := by
  have h0 : (0 : ENNReal) ≤ εmax := bot_le
  let D1 : List (ℕ × ℕ × Word) → Prop := fun cs ↦
    cs.length = i + 2 ∧ (∃ wd0 Wc, cs[i]? = some (h, wd0, Wc)) ∧
      (∃ wd1 Wc1, cs[i + 1]? = some (ht, wd1, Wc1))
  unfold tailP2
  refine (ASpecFam.ofNoQuery (noQuery_readFs_chalE2 L.nh) (reach_noGrind_zero (noGrind_readFs_chalE2 L.nh))
    ((readFsSpec chalE2 (Inv := fun cs ↦ cs.length = i + 1 ∧ ∃ wd0 Wc, cs[i]? = some (h, wd0, Wc))
      (T := 0) h0 h0 L.nh).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl)).bind' fun hi ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_commit (noQuery_ret _)) (reach_noGrind_zero (noGrind_commit (noGrind_ret _)))
    (Spec.commitP (Post := fun _ h ↦ D1 (commits h)) ht wd (fun h₀ word hP _ ↦ by
      rw [commits_append_commit]
      obtain ⟨hl, wd0, Wc, hci⟩ := hP
      exact ⟨by simp [hl], ⟨wd0, Wc, by rw [List.getElem?_append_left (by omega)]; exact hci⟩,
        ⟨wd, word, by rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl⟩⟩) h0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_sep_chalE2T (reach_noGrind_zero noGrind_sep_chalE2T)
    (chalE2T.sepSpec D1 εmax 0)).bind' fun _ ↦ ?_
  refine (ASpecFam.ofNoQuery (noQuery_grp6T TO ((L.ko + 1) + L.ko)) (reach_noGrind_zero (noGrind_grp6T TO _))
    ((chalE2T.grpSpecT TO ((L.ko + 1) + L.ko) hTO D1
      (fun u cs ↦ D1 cs ∧ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
      (eOod2T L TO (jl n' A' L.d')) heO fun cs hI ↦ by
        refine le_trans (grpTE_mono E2 (Q := fun u ↦ ¬ OodOK2 L (ood2Split L u).1 (ood2Split L u).2 (nxt cs) A')
          fun u hu h ↦ hu ⟨hI, h⟩) ?_
        rw [grpTE_eq]; exact ood2_escape_le L TO (nxt cs) A' hgap).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) heOT le_rfl le_rfl)).bind' fun zv ↦ ?_
  set zz := ood2Split L (gv (k := (L.ko + 1) + (L.ko + 1)) zv)
  refine (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    ((readFSpec chalE2 (Inv := fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun y ↦ ?_
  refine (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    ((readFSpec chalE2 (Inv := fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') h0).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun y' ↦ ?_
  refine tailQryASpecθ_core L i TQ c hTQ hc hch ht_le hc_eq hpos_eq vals hi y y' zz.1 zz.2 cur nxt W σv A A' hA
    hgap (fun h₀ => D1 (commits h₀) ∧ OodOK2 L zz.1 zz.2 (nxt (commits h₀)) A')
    (fun h₀ hp => by
      obtain ⟨wd0, Wc, hc0⟩ := hp.1.2.1
      exact ⟨wd0, Wc, hc0, fun ps rows r hr heq => hcom (commits h₀) wd0 Wc hp.1.1 hc0 hi ps rows r hr heq⟩)
    (fun h₀ qv rows => TailBackP2 L (cur (commits h₀)) (nxt (commits h₀)) W σv y y' A A' hi zz.1 zz.2
      (qPos L qv) (qLam L qv) (∑ k : Fin L.t, (qLam L qv) ^ ((k : ℕ) + 3) * vals hi (qPos L qv) rows k))
    (fun h₀ hp => by
      set Ls := tupleList L.dom' (nxt (commits h₀)) A' L.d'
      set f := cur (commits h₀)
      by_cases h0u : ∃ U₀ ∈ Ls, W (L.φ U₀) = σv ∧ L.ood zz.1 U₀ = y ∧ L.ood zz.2 U₀ = y' ∧ (agree L.dom (L.cand hi U₀) f).card < A
      · obtain ⟨U₀, hU₀, hW₀, hy₀, hy₀', hlt₀⟩ := h0u
        refine ⟨agree L.dom (L.cand hi U₀) f, by omega, fun qv rows _ _ hng => ?_⟩
        simp only [TailBackP2, not_forall, exists_prop] at hng
        obtain ⟨U, hUmem, hgl, hnot⟩ := hng
        rw [gluedCSum_eq] at hgl
        refine ⟨U, hUmem, hgl, fun hco0 r hvalr => ?_⟩
        have hkey : L.key U = L.key U₀ := by
          by_contra hk
          have e1 := congrFun hco0 (Fin.succ 0)
          have e2 := congrFun hco0 (Fin.succ (Fin.succ 0))
          simp only [coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at e1 e2
          rcases hp.2 U hUmem U₀ hU₀ hk with h1 | h2
          · exact h1 (e1.trans hy₀.symm)
          · exact h2 (e2.trans hy₀'.symm)
        have hφ := L.φ_key U U₀ hkey
        have er := congrFun hco0 r.succ.succ.succ
        simp only [coefQ2, Fin.cons_succ, Pi.zero_apply, sub_eq_zero, evx, LinearMap.coe_mk, AddHom.coe_mk] at er
        rw [hvalr, qVals] at er
        rw [mem_agree0]
        simp only [TailIface.cand, Pi.add_apply, Polynomial.eval_add, ← hφ, er]
        ring
      · refine ⟨∅, by simp, fun qv rows _ _ hng => ?_⟩
        simp only [TailBackP2, not_forall, exists_prop] at hng
        obtain ⟨U, hUmem, hgl, hnot⟩ := hng
        rw [gluedCSum_eq] at hgl
        refine ⟨U, hUmem, hgl, fun hco0 => False.elim (h0u ⟨U, hUmem, ?_, ?_, ?_, ?_⟩)⟩
        · simpa [coefQ2, sub_eq_zero] using congrFun hco0 0
        · simpa [coefQ2, sub_eq_zero] using congrFun hco0 (Fin.succ 0)
        · simpa only [coefQ2, Fin.cons_succ, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] using
            congrFun hco0 (Fin.succ (Fin.succ 0))
        · have hW0 : W (L.φ U) = σv := by simpa [coefQ2, sub_eq_zero] using congrFun hco0 0
          by_contra hge; exact hnot ⟨hW0, by omega⟩)
    (fun qr h₀ => ((commits h₀).length = i + 2 ∧ ∃ wd1 Wc1, (commits h₀)[i + 1]? = some (ht, wd1, Wc1)) ∧
      OodOK2 L zz.1 zz.2 (nxt (commits h₀)) A' ∧
      TailBackP2 L (cur (commits h₀)) (nxt (commits h₀)) W σv y y' A A' hi zz.1 zz.2 (qPos L qr.1) (qLam L qr.1)
        (∑ k : Fin L.t, (qLam L qr.1) ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k))
    (fun h₀ qv rows l hp hgd hcm => by
      have hc_eq' : commits (h₀ ++ l) = commits h₀ := by rw [VerifierProgram.commits_app, hcm, List.append_nil]
      rw [hc_eq']
      exact ⟨⟨hp.1.1, hp.1.2.2⟩, hp.2, hgd⟩)
    εmax heQT hX hM1 hM2 |>.bind' fun qr ↦
  (ASpecFam.ofNoQuery noQuery_readF_chalE2 (reach_noGrind_zero noGrind_readF_chalE2)
    ((readFSpec chalE2 (Inv := fun cs ↦ (cs.length = i + 2 ∧ ∃ wd1 Wc1, cs[i + 1]? = some (ht, wd1, Wc1)) ∧
      OodOK2 L zz.1 zz.2 (nxt cs) A' ∧
      TailBackP2 L (cur cs) (nxt cs) W σv y y' A A' hi zz.1 zz.2 (qPos L qr.1) (qLam L qr.1)
        (∑ k : Fin L.t, (qLam L qr.1) ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k)) h0).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun cSum ↦
  (ASpecFam.require (c := cSum = ∑ k : Fin L.t, (qLam L qr.1) ^ ((k : ℕ) + 3) * vals hi (qPos L qr.1) qr.2 k)
    (Post := fun _ h₀ ↦ ((commits h₀).length = i + 2 ∧ ∃ wd1 Wc1, (commits h₀)[i + 1]? = some (ht, wd1, Wc1)) ∧
      TailFacts2 L (cur (commits h₀)) (nxt (commits h₀)) W σv A A'
        ⟨hi, zz.1, zz.2, y, y', qPos L qr.1, qLam L qr.1, cSum⟩)
    fun _ hp hEq ↦ ⟨hp.1, hp.2.1, by simp only [hEq]; exact hp.2.2⟩).bind' fun _ ↦
  ASpecFam.ret (Post := fun o h₀ ↦ ((commits h₀).length = i + 2 ∧ ∃ wd1 Wc1, (commits h₀)[i + 1]? = some (ht, wd1, Wc1)) ∧
    TailFacts2 L (cur (commits h₀)) (nxt (commits h₀)) W σv A A' o)
    ⟨hi, zz.1, zz.2, y, y', qPos L qr.1, qLam L qr.1, cSum⟩

/-- The first-term multiplier after `s` more ambiguous positions is at most the old one times the hit factor
`((A − 1 + s)/(A − 1))^w` of the β₁ row, because `(a + x + s)·a ≤ (a + x)·(a + s)`. -/
theorem mchgW1_add_le {i : ℕ} (hi : i < 3) (x s : ℕ) :
    mchgW1 i (x + s) ≤ mchgW1 i x * (((treeA i - 1 + s : ℕ) : ℝ≥0∞) / (treeA i - 1 : ℕ)) ^ treeW i := by
  unfold mchgW1
  rw [← mul_pow]
  have ha := treeA_cast_ne_zero hi
  have hapos : (0 : ℝ) < ((treeA i - 1 : ℕ) : ℝ) := by exact_mod_cast treeA_sub_one_pos hi
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hf : ∀ n : ℕ, ((n : ℝ≥0∞) / ((treeA i - 1 : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
    fun n => ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ha
  rw [← ENNReal.toReal_le_toReal (hf _) (ENNReal.mul_ne_top (hf _) (hf _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast]
  push_cast
  generalize ((treeA i - 1 : ℕ) : ℝ) = a at hapos ⊢
  rw [div_mul_div_comm, div_le_div_iff₀ hapos (mul_pos hapos hapos)]
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg hapos.le hx) hs]

/-- The row-term multiplier after `s` more excess rows is at most the old one times the hit factor
`((2^H + s)/2^H)^w` of the β₂ row. -/
theorem mchgP2_add_le (i y s : ℕ) :
    mchgP2 i (y + s) ≤ mchgP2 i y * (((2 ^ treeH i + s : ℕ) : ℝ≥0∞) / (2 ^ treeH i : ℕ)) ^ treeW i := by
  unfold mchgP2
  rw [← mul_pow]
  have ha := pow_treeH_cast_ne_zero i
  have hapos : (0 : ℝ) < (2 : ℝ) ^ treeH i := pow_pos (by norm_num) _
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hf : ∀ n : ℕ, ((n : ℝ≥0∞) / ((2 ^ treeH i : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
    fun n => ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ha
  rw [← ENNReal.toReal_le_toReal (hf _) (ENNReal.mul_ne_top (hf _) (hf _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast]
  push_cast
  generalize (2 : ℝ) ^ treeH i = a at hapos ⊢
  rw [div_mul_div_comm, div_le_div_iff₀ hapos (mul_pos hapos hapos)]
  have hx : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg hapos.le hx) hs]

/-- `mchgM` and `mchgX` move in the row component too: one excess row of tree `0` raises both strictly. -/
theorem mchgM_ctl_row : 1 < mchgM (Function.update (fun _ => (0, 0)) 0 (0, 1)) ∧
    0 < mchgX (Function.update (fun _ => (0, 0)) 0 (0, 1)) := by
  have h0 := mchgW1_zero (show 0 < 3 by decide)
  have h1 := mchgW1_zero (show 1 < 3 by decide)
  have h2 := mchgW1_zero (show 2 < 3 by decide)
  have hP : 1 < mchgP2 0 1 := by
    unfold mchgP2
    have hh : treeH 0 = 25 := by decide
    have hw : treeW 0 = 24 := by decide
    rw [hh, hw]
    refine one_lt_pow₀ ?_ (by norm_num)
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast (by norm_num : 2 ^ 25 < 2 ^ 25 + 1)
  refine ⟨?_, ?_⟩
  · have : mchgM (Function.update (fun _ => (0, 0)) 0 (0, 1)) = mchgP2 0 1 := by
      simp [mchgM, Finset.prod_range_succ, Function.update_apply, h0, h1, h2, mchgP2_zero]
    rw [this]; exact hP
  · rw [mchgX_update (by decide), h0, tsub_self, mul_zero, zero_add]
    have hT : mchgQT.getD 0 0 ≠ 0 := by decide
    have hN : (treeW 0 + 2) * nextList 0 ≠ 0 := by decide
    refine ENNReal.mul_pos ?_ (tsub_pos_of_lt hP).ne'
    unfold mchgEps2 thrP
    refine ENNReal.div_ne_zero.mpr ⟨mul_ne_zero (ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hT, by simp⟩)
      (by exact_mod_cast hN), by simp⟩

/-- Negative control of the cores' `hM1`: the ratio law of tree `0` fails at agreement `treeA 0 − 1` in place of
`treeA 0` (at `θ = 0`, `θ' = (1, 0)` it would say `(A − 1)² ≤ A·(A − 2)`). -/
theorem hM1_neg : ¬ ∀ θ θ' : Amb, θ ≤ θ' →
    mchgM θ * ((treeA 0 - 1 - 1 + (θ' 0).1 : ℕ) : ℝ≥0∞) ^ treeW 0 ≤
      mchgM θ' * ((treeA 0 - 1 - 1 + (θ 0).1 : ℕ) : ℝ≥0∞) ^ treeW 0 := by
  intro h
  have hle : (fun _ => (0, 0) : Amb) ≤ Function.update (fun _ => (0, 0)) 0 (1, 0) := fun j => by
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  have h' := h _ _ hle
  have h1 := mchgW1_zero (show 1 < 3 by decide)
  have h2 := mchgW1_zero (show 2 < 3 by decide)
  have hM' : mchgM (Function.update (fun _ => (0, 0)) 0 (1, 0)) = mchgW1 0 1 := by
    simp [mchgM, Finset.prod_range_succ, Function.update_apply, h1, h2, mchgP2_zero]
  rw [mchgM_ctl.1, hM'] at h'
  simp only [Function.update_self] at h'
  unfold mchgW1 at h'
  have ha : treeA 0 = 1498785 := by decide
  have hw : treeW 0 = 24 := by decide
  rw [ha, hw] at h'
  norm_num at h'
  rw [← ENNReal.toReal_le_toReal (by simp) (by finiteness)] at h'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h'
  norm_num at h'

end

end Adaptive

end Lvm6.Whir
