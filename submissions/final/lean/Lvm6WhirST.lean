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
  c : Fin t → F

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

/-- `TailBack2` at the positions `ps` and `λ`. -/
def TailBackP2 (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ y y' : F) (A A' : ℕ) (hi : List F)
    (z z' : Fin (L.ko + 1) → F) (ps : Fin L.t → Fin n) (lam : F) : Prop :=
  ∀ U ∈ tupleList L.dom' g A' L.d', glued2 L W z z' lam ps U = gluedC2 σ y y' lam (qVals L f hi ps) →
    coefQ2 L W σ y y' z z' ps (qVals L f hi ps) U = 0 ∧ A ≤ (agree L.dom (L.cand hi U) f).card

/-- **A two-point transition's facts** on the tail's output: two-point OOD separation of the next list,
`TailBackP2`, and the verifier's values are the folded word minus the high part at the positions. -/
def TailFacts2 (f : Wd F n 0) (g : Wd F n' m') (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ)
    (o : TailOut2 F L.ko L.t n) : Prop :=
  OodOK2 L o.z o.z' g A' ∧ TailBackP2 L f g W σ o.y o.y' A A' o.hi o.z o.z' o.ps o.lam ∧ o.c = qVals L f o.hi o.ps

end Trans

section Prog

variable {n n' m' : ℕ} (L : TailIface F n n' m') (I : ChalIfaceT F)

/-- **A level's interface with two OOD points** (the prover's `opening_level_b` under B_OOD2): the high part, the
next commitment `(ht, wd)`, a bind, the pair group at threshold `TO` (`2(ko + 1)` values: `z`, then `z'`), both
values, the query message at threshold `TQ` (positions, then `λ`), the openings of commitment `i`, and the values
`vals` the verifier derives from the opened rows. -/
def tailP2 (ht wd i TO TQ : ℕ) (vals : List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F) :
    VerifierProgram (TailOut2 F L.ko L.t n) :=
  readFs I.toChalIface L.nh >>= fun hi ↦ VerifierProgram.readCommitment ht wd >>= fun _ ↦ I.sep >>= fun _ ↦
  I.grpT TO ((L.ko + 1) + L.ko) >>= fun zv ↦ readF I.toChalIface >>= fun y ↦ readF I.toChalIface >>= fun y' ↦
  I.grpT TQ (L.kq + 1) >>= fun qv ↦
  queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)) >>= fun rows ↦
  pure ⟨hi, (ood2Split L (gv zv)).1, (ood2Split L (gv zv)).2, y, y', qPos L qv, qLam L qv,
    vals hi (qPos L qv) rows⟩

/-- The doom at the end of the interface: the next level's, with the two-point glue. -/
def tailPost2 (cur : List (ℕ × ℕ × Word) → Wd F n 0) (nxt : List (ℕ × ℕ × Word) → Wd F n' m')
    (W : Tup F 0 →ₗ[F] F) (σ : F) (A A' : ℕ) (B : List (ℕ × ℕ × Word) → Tup F 0 → Prop)
    (o : TailOut2 F L.ko L.t n) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViol L.dom' (nxt cs) (glued2 L W o.z o.z' o.lam o.ps) (gluedC2 σ o.y o.y' o.lam o.c) A' L.d'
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
  -- the query message
  refine ((I.grpSpecT TQ (L.kq + 1) hTQ (fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A')
    (fun u cs ↦ D1 cs ∧ ¬ QBad2 L (cur cs) (nxt cs) W σ y y' A A' (B cs) hi zz.1 zz.2 (Fin.init u)
      (u (Fin.last (L.kq + 1)))) (eQry2T L TQ (jl n' A' L.d') A) heQ fun cs hI ↦ ?_).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) heQT le_rfl le_rfl).bind' fun qv ↦ ?_
  · refine le_trans (grpTE_mono F (Q := fun u ↦ QBad2 L (cur cs) (nxt cs) W σ y y' A A' (B cs) hi zz.1 zz.2
      (Fin.init u) (u (Fin.last (L.kq + 1)))) fun u hu ↦ ?_) ?_
    · by_contra hn
      exact hu ⟨hI.1, hn⟩
    · exact qry2_escape_le L TQ (cur cs) (nxt cs) W hWH σ y y' A A' (B cs) hi zz.1 zz.2 hI.1.2.2 hI.2 hgap
  -- the openings
  let o : List (List K) → TailOut2 F L.ko L.t n := fun rows ↦
    ⟨hi, zz.1, zz.2, y, y', qPos L qv, qLam L qv, vals hi (qPos L qv) rows⟩
  refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)))
    (Pre := fun h ↦ D1 (commits h) ∧ ¬ QBad2 L (cur (commits h)) (nxt (commits h)) W σ y y' A A'
      (B (commits h)) hi zz.1 zz.2 (Fin.init (gv (k := L.kq + 2) qv)) (gv (k := L.kq + 2) qv (Fin.last (L.kq + 1))))
    (Post := fun rows h ↦ ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
      tailPost2 L cur nxt W σ A A' B (o rows) (commits h)) (T := 0)
    (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h)
    (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hread h₀ hP.1.1 hP.1.2.1 (qPos L qv) rows hans hi
      have hpost : ((commits (h₀ ++ [] ++ [Ev.query rows])).length = i + 2 ∧
          Rd (commits (h₀ ++ [] ++ [Ev.query rows]))) ∧
          tailPost2 L cur nxt W σ A A' B (o rows) (commits (h₀ ++ [] ++ [Ev.query rows])) := by
        rw [List.append_nil, commits_append_query]
        refine ⟨⟨hP.1.1, hP.1.2.1⟩, ?_⟩
        have hq := hP.2
        simp only [QBad2, not_not] at hq
        simp only [tailPost2, o, hv]
        exact hq
      simp only [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  · exact Spec.ret (Post := fun o h ↦ ((commits h).length = i + 2 ∧ Rd (commits h)) ∧
      tailPost2 L cur nxt W σ A A' B o (commits h)) (o rows)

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
  refine ((I.grpSpecT TQ (L.kq + 1) hTQ (fun cs ↦ D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A')
    (fun u cs ↦ (D1 cs ∧ OodOK2 L zz.1 zz.2 (nxt cs) A') ∧ TailBack2 L (cur cs) (nxt cs) W σ y y' A A' hi
      zz.1 zz.2 (Fin.init u) (u (Fin.last (L.kq + 1)))) (eQry2T L TQ (jl n' A' L.d') A) heQ fun cs hI ↦ ?_).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) heQT le_rfl le_rfl).bind' fun qv ↦ ?_
  · refine le_trans (grpTE_mono F (Q := fun u ↦ ¬ TailBack2 L (cur cs) (nxt cs) W σ y y' A A' hi zz.1 zz.2
      (Fin.init u) (u (Fin.last (L.kq + 1)))) fun u hu h ↦ hu ⟨hI, h⟩) ?_
    rw [grpTE_eq]
    exact qry2b_escape_le L TQ (cur cs) (nxt cs) W σ y y' A A' hi zz.1 zz.2 hI.2 hgap
  let o : List (List K) → TailOut2 F L.ko L.t n := fun rows ↦
    ⟨hi, zz.1, zz.2, y, y', qPos L qv, qLam L qv, vals hi (qPos L qv) rows⟩
  refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (qPos L qv k : ℕ)))
    (Pre := fun h ↦ (D1 (commits h) ∧ OodOK2 L zz.1 zz.2 (nxt (commits h)) A') ∧
      TailBack2 L (cur (commits h)) (nxt (commits h)) W σ y y' A A' hi zz.1 zz.2
        (Fin.init (gv (k := L.kq + 2) qv)) (gv (k := L.kq + 2) qv (Fin.last (L.kq + 1))))
    (Post := fun rows h ↦ (commits h).length = i + 2 ∧
      TailFacts2 L (cur (commits h)) (nxt (commits h)) W σ A A' (o rows)) (T := 0)
    (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono (fun _ h ↦ h)
    (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hread h₀ hP.1.1 (qPos L qv) rows hans hi
      have hpost : (commits (h₀ ++ [] ++ [Ev.query rows])).length = i + 2 ∧
          TailFacts2 L (cur (commits (h₀ ++ [] ++ [Ev.query rows])))
            (nxt (commits (h₀ ++ [] ++ [Ev.query rows]))) W σ A A' (o rows) := by
        rw [List.append_nil, commits_append_query]
        exact ⟨hP.1.1, hP.1.2, hP.2, hv⟩
      simp only [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  · exact Spec.ret (Post := fun o h ↦ (commits h).length = i + 2 ∧
      TailFacts2 L (cur (commits h)) (nxt (commits h)) W σ A A' o) (o rows)

end Prog

end Lvm6.Whir
