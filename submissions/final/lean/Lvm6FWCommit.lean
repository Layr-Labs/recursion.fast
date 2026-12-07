-- New for P17F (LEAN stream, W): T3a `commitSpec6` for the two-shape seam `I6U` (twin of `Lvm6WhirCommit` at the
-- final shape `P17H`): the same §6.1 program (`P17H`'s OOD grind is 18, `M = 24`), its ball the `P17H` ball (at most
-- `136` members), the pin's collision `C(136, 2)·24` points per `|E2|^23`, admitted at grind 18.
import Lvm6WhirCommit
import Lvm6FWOpen

/-!
# `commitSpec6` for `I6U`

* `ballCG`, `GoodWG`, `card_collide_leG`, `eOodG` (`≤ εI`), `grpE_good_leG`: the pin at `P17H`.
* `commitSpecKeyG`: §6.1 at a `P17H`-keyed shape is pinned, one commitment, claim 0 tied (seam `IDG`).
* **`commitSpec6_U : Stmt.commitSpec6 I6U commit6`**.
-/

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal

/-- The level-0 ball of a list of commitments. -/
noncomputable def ballCG (cs : List (ℕ × ℕ × Word)) : Set Stack :=
  decD '' ↑(tupleList (domE 22 (by norm_num)) (wordE true 0 (0 + 6) 22 cs) (1060198 - 6)
    (2 ^ 18 - 1 + 6))

/-- The `P17H` twin of the namesake in `Lvm6WhirCommit`. -/
theorem ballDG_ballCG (h : List Ev) : ballDG h = ballCG (commits h) := ballDG_eq h

/-- No two distinct ball members have the same value under `w`. -/
def GoodWG (w : List E2 → E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∀ q ∈ ballCG cs, ∀ q' ∈ ballCG cs, q ≠ q' → evalS w q ≠ evalS w q'

/-- The `P17H` twin of the namesake in `Lvm6WhirCommit`. -/
theorem tabQ_neG {cs : List (ℕ × ℕ × Word)} {q q' : Stack} (hq : q ∈ ballCG cs) (hq' : q' ∈ ballCG cs)
    (hne : q ≠ q') : tabQ q ≠ tabQ q' := by
  obtain ⟨U, -, rfl⟩ := hq
  obtain ⟨U', -, rfl⟩ := hq'
  intro ht
  apply hne
  funext x
  rw [decD_periodic U x, decD_periodic U' x]
  exact (algebraMap K E2).injective (congrFun ht _)

/-- The `P17H` twin of the namesake in `Lvm6WhirCommit`. -/
theorem ballCG_finite (cs : List (ℕ × ℕ × Word)) : (ballCG cs).Finite :=
  Set.Finite.image _ (Finset.finite_toSet _)

/-- The `P17H` twin of the namesake in `Lvm6WhirCommit`. -/
theorem ballCG_card (cs : List (ℕ × ℕ × Word)) : (ballCG_finite cs).toFinset.card ≤ 136 := by
  rw [← Set.ncard_eq_toFinset_card _ (ballCG_finite cs)]
  have := ballDG_card ([Ev.commit 0 0 fun _ ↦ []] ++ [])
  unfold ballCG
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

open Classical in
/-- **The pin's bad points**: at most `C(136, 2)·24·|E2|^23`. -/
theorem card_collide_leG (cs : List (ℕ × ℕ × Word)) :
    (univ.filter fun u : Fin 24 → E2 ↦ ¬ GoodWG (fun pt ↦ eqPt (List.ofFn u) pt) cs).card ≤
      Nat.choose 136 2 * 24 * Fintype.card E2 ^ 23 := by
  set B := (ballCG_finite cs).toFinset
  let bad : Finset Stack → Finset (Fin 24 → E2) := fun s ↦
    univ.filter fun u ↦ ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧ mleEval u (tabQ q) = mleEval u (tabQ q')
  have hsub : (univ.filter fun u : Fin 24 → E2 ↦ ¬ GoodWG (fun pt ↦ eqPt (List.ofFn u) pt) cs) ⊆
      (B.powersetCard 2).biUnion bad := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodWG, not_forall, not_not,
      exists_prop] at hu
    obtain ⟨q, hq, q', hq', hne, he⟩ := hu
    refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (ballCG_finite cs).mem_toFinset.mpr hq
      · rw [Finset.mem_singleton.mp hr]; exact (ballCG_finite cs).mem_toFinset.mpr hq'
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, by simp, q', by simp, hne, ?_⟩
      rwa [evalS_eq_mle, evalS_eq_mle] at he
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ 24 * Fintype.card E2 ^ 23 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (ballCG_finite cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (ballCG_finite cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    refine le_trans (Finset.card_le_card fun u hu ↦ ?_) (card_mle_eq_le (tabQ_neG hq hq' hne))
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨a, ha, b, hb, hab, he⟩ := hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact he
    · exact he.symm
    · exact absurd rfl hab
  calc _ ≤ ((B.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B.powersetCard 2, 24 * Fintype.card E2 ^ 23 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (24 * Fintype.card E2 ^ 23) := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose 136 2 * (24 * Fintype.card E2 ^ 23) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (ballCG_card cs))
    _ = _ := by ring

/-- The OOD group's escape at `P17H`. -/
noncomputable def eOodG : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ 18 * ((Nat.choose 136 2 * 24 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)

/-- The `P17H` twin of the namesake in `Lvm6WhirCommit`. -/
theorem eOodG_le : eOodG ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 := by
  unfold eOodG
  rw [card_E2]
  exact adm_le (by decide +kernel)

open Classical in
/-- The `P17H` twin of the namesake in `Lvm6WhirCommit`. -/
theorem grpE_good_leG (cs : List (ℕ × ℕ × Word)) :
    grpE E2 18 23 (fun u ↦ ¬ (cs.length = 1 ∧ GoodWG (fun pt ↦ eqPt (List.ofFn u) pt) cs)) ≤
      eOodG ∨ cs.length ≠ 1 := by
  by_cases hl : cs.length = 1
  · left
    unfold grpE eOodG
    have hq : Fintype.card E2 ≠ 0 := Fintype.card_ne_zero
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 18 * (((Nat.choose 136 2 * 24 : ℕ) : ℝ≥0∞) *
            (Fintype.card E2 : ℝ≥0∞) ^ 23) / (Fintype.card E2 : ℝ≥0∞) ^ (23 + 1) := by
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := univ.filter fun u ↦
            ¬ GoodWG (fun pt ↦ eqPt (List.ofFn u) pt) cs) fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact fun h ↦ hu ⟨hl, h⟩
          · exact_mod_cast card_collide_leG cs
      _ = _ := by rw [← mul_assoc, ennr_div_pow _ hq]
  · exact Or.inr hl

/-- The `P17H` twin of the namesake in `Lvm6WhirCommit`. -/
noncomputable def cGrp0G : Spec (grp6 18 23) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ ((commits h).length = 1 ∧ GoodWG (fun pt ↦ eqPt (List.ofFn (gv (k := 24) z)) pt)
      (commits h)) ∧ z.length = 24) Lvm6.εI 0 0 :=
  ((chalE2.grpSpec 18 23 (by show 18 ≤ 64; norm_num) (fun cs ↦ cs.length = 1)
      (fun u cs ↦ cs.length = 1 ∧ GoodWG (fun pt ↦ eqPt (List.ofFn u) pt) cs) eOodG
      (eOodG_le.trans_lt εI_lt_one)
      (fun cs hl ↦ (grpE_good_leG cs).resolve_right fun h ↦ h hl)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) eOodG_le le_rfl le_rfl).traceAnd (fun z _ ↦ z.length = 24)
    (fun _ _ _ _ _ ha ↦ by
      obtain ⟨x, c, cs, -, hl, rfl⟩ := grp6_run ha
      simp [hl])

/-- The `P17H` twin of the namesake in `Lvm6WhirCommit`. -/
noncomputable def cGrpG : Spec (grp6 18 23) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ (commits h).length = 1 ∧ GoodWG (fun pt ↦ eqPt z pt) (commits h)) Lvm6.εI 0 0 :=
  cGrp0G.mono (fun _ h ↦ h) (fun z h hp ↦ by
      obtain ⟨⟨hl, hg⟩, hz⟩ := hp
      rw [ofFn_gv hz] at hg
      exact ⟨hl, hg⟩) le_rfl le_rfl le_rfl

/-- The `P17H` twin of the namesake in `Lvm6WhirCommit`. -/
noncomputable def cReadG (z : List E2) : Spec e2Read
    (fun h ↦ (commits h).length = 1 ∧ GoodWG (fun pt ↦ eqPt z pt) (commits h))
    (fun _ h ↦ (commits h).length = 1 ∧ GoodWG (fun pt ↦ eqPt z pt) (commits h)) Lvm6.εI 0 0 :=
  readFSpec chalE2 (εmax := Lvm6.εI)
    (Inv := fun cs ↦ cs.length = 1 ∧ GoodWG (fun pt ↦ eqPt z pt) cs) (by positivity)

/-- The core's postcondition: one commitment, and claim 0's weight separates the ball. -/
def CorePostG (c₀ : StackClaim6) (h : List Ev) : Prop :=
  (commits h).length = 1 ∧ ∃ z : List E2, ∃ y : E2, c₀ = (fun pt ↦ eqPt z pt, y) ∧
    GoodWG (fun pt ↦ eqPt z pt) (commits h)

/-- The §6.1 program with `P17H`'s OOD constants (grind 18). H7: `Lvm6WhirCommit.commitPD` is at P17S (C4″)'s grind
16, so `P17H`'s keeps its own copy (the old `commitPD`). -/
noncomputable def commitPDG (ht wd : ℕ) : VerifierProgram StackClaim6 :=
  VerifierProgram.readCommitment ht wd >>= fun _ ↦ e2Sep >>= fun _ ↦ grp6 18 23 >>= fun z ↦
    e2Read >>= fun y ↦ pure (fun pt ↦ eqPt z pt, y)

/-- The core: one commitment, and no two ball members with the same value of claim 0. -/
noncomputable def commitCoreG (ht wd : ℕ) :
    Spec (commitPDG ht wd) (fun h ↦ h = []) CorePostG Lvm6.εI 0 0 :=
  (cCommit ht wd).bind' fun _ ↦ cSep.bind' fun _ ↦ cGrpG.bind' fun z ↦ (cReadG z).bind' fun y ↦
    (Spec.ret (Post := CorePostG) (fun pt ↦ eqPt z pt, y)).mono
      (fun _ hp ↦ ⟨hp.1, z, y, rfl, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **§6.1 at a keyed shape**: pinned, one commitment, claim 0 tied. -/
noncomputable def commitSpecKeyG (ht wd : ℕ) :
    Spec (commitPDG ht wd) (fun h ↦ h = [])
      (fun c₀ h ↦ IDG.pinned h ∧ (commits h).length = 1 ∧ IDG.Tied 24 c₀ h) Lvm6.εI 0 0 :=
  ((commitCoreG ht wd).traceAnd (fun c₀ h ↦ c₀ = claim0 h ∧ HasOod h)
    (fun h₀ l c₀ hp _ ha ↦ by
      subst hp
      obtain ⟨W, b, x, c, cs, y, rfl, hcs, rfl⟩ := commit6_run ha
      obtain ⟨h1, h2⟩ := claim0_run (ht := ht) (wd := wd) W b x c y cs hcs
      simpa using ⟨h1.symm, h2⟩)).mono (fun _ h ↦ h)
    (fun c₀ h hp ↦ by
      obtain ⟨⟨hl, z, y, hc0, hg⟩, hcl, hood⟩ := hp
      have h1 : (claim0 h).1 = fun pt ↦ eqPt z pt := by rw [← hcl, hc0]
      refine ⟨⟨hood, fun q hq q' hq' ↦ ?_⟩, hl, fun q hqb ↦ ?_⟩
      · by_contra hne
        have hb := ballDG_ballCG h
        have e1 := (holds_iff _ _).mp hq.2
        have e2 := (holds_iff _ _).mp hq'.2
        rw [h1] at e1 e2
        exact hg q (hb ▸ hq.1) q' (hb ▸ hq'.1) hne (e1.trans e2.symm)
      · rw [hcl]
        exact ⟨fun hh ↦ ⟨hqb, hh⟩, fun hh ↦ hh.2⟩) le_rfl le_rfl le_rfl


/-- §6.1 at a shape with `P17H`'s opening constants is `commitPDG` (OOD grind 18, `M = 24`). -/
theorem commit6_keyG {sh : Shape} (hk : openKeyG sh = true) :
    commit6 sh = commitPDG (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd := by
  have hk' := openKeyAt_iff.mp hk
  have hM : sh.M = 24 := by rw [hk'.1]; rfl
  have hg : (sh.lvl 0).gOod = 18 := by
    simp only [Shape.lvl, hk'.2.2.1]
    rfl
  unfold commit6 commitPDG
  rw [hM, hg]

/-- **T3a `commitSpec6` for the two-shape seam**: ASM's §6.1 program meets `commitSpec6` with `I6U`. -/
theorem commitSpec6_U : Stmt.commitSpec6 I6U commit6 := fun sh ↦ by
  by_cases hk : openKey sh = true
  · have h6 := commitSpec6_W1 sh
    rw [show I6 sh = ID from if_pos hk] at h6
    rw [I6U_key hk]
    exact h6
  · by_cases hg : openKeyG sh = true
    · rw [I6U_keyG hk hg, openKeyG_M hg, commit6_keyG hg]
      exact ⟨commitSpecKeyG _ _⟩
    · rw [I6U_triv hk hg]
      exact ⟨commitSpecTriv sh⟩

end Lvm6.Whir
