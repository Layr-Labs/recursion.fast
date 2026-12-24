import LvmSpecRulesBasic

section ScopeLvmSpecRulesBind
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Compile/SpecRules/Bind.lean` (formal rev 40f877dc) as `LvmSpecRulesBind` for lvm (WP-2).
/-
  LeanVM.Protocol.Compile.SpecRules.Bind

  The structural rules of the specification calculus: consequence, sequencing (`Spec.bind`),
  and case splits on values.
-/




/-!
# Structural rules for specifications

* `Spec.mono`: strengthen the precondition, weaken the postcondition, raise `εmax` and the
  lead, lower the follower's allowance.
* `Spec.bind`: from `S : Spec p Pre Post εmax Lp Lf` and `F : ∀ a, Spec (f a) (Post a) Q εmax
  Lf T`, a specification `Spec (p.bind f) Pre Q εmax Lp T`. Its doom (`Spec.bindD`) and potential
  (`Spec.bindV`) are `p`'s strictly inside `p`; at a return of `p` at `l₁` the doom is `p`'s and
  `f a`'s start's, the potential `f a`'s start's in `p`'s doom and `1` outside it; after the
  return, `f a`'s. The potential at a return in doom is at most `Lf` (`f`'s lead) and so at most
  `p`'s (`retDoom` of `S`), which is what makes `p`'s supermartingale and bound carry over.
* `Spec.bind'`: the same for `p >>= f`; `Spec.ite`, `Spec.congr`: case splits; `Spec.dead`: any
  program from an unsatisfiable precondition.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters VerifierProgram

section

variable {α β : Type}

/-- The average of a function into `[0, 1]` over the challenges is at most `1`. -/
theorem avg_le_one (g : E → ENNReal) (hg : ∀ c, g c ≤ 1) :
    (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g c ≤ 1 := by
  calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g c
      ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ _c : E, (1 : ENNReal) := by gcongr with c; exact hg c
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (by simp) (by simp)

namespace VerifierProgram

/-- A local run of `p.bind f` is strictly inside `p`, at `p`'s node followed by `f`, or at or
after a return of `p`, in a run of `f a`. -/
theorem reach_bind_pos {p : VerifierProgram α} {f : α → VerifierProgram β} {h₀ l : List Ev}
    (hl : (p.bind f).Reach h₀ l) :
    (p.retSplit l = none ∧ p.Reach h₀ l ∧ ∃ q, p.after l = some q ∧ (∀ a, q ≠ ret a) ∧
        (p.bind f).after l = some (q.bind f)) ∨
      ∃ a l₁ l₂, p.retSplit l = some (a, l₁, l₂) ∧ l = l₁ ++ l₂ ∧ p.Reach h₀ l₁ ∧
        p.after l₁ = some (ret a) ∧ (f a).Reach (h₀ ++ l₁) l₂ ∧
        (p.bind f).after l = (f a).after l₂ := by
  rcases hs : p.retSplit l with _ | ⟨a, l₁, l₂⟩
  · have hr := reach_of_reach_bind hl hs
    obtain ⟨q, hq⟩ := hr.after_isSome
    refine .inl ⟨rfl, hr, q, hq, fun a h ↦ after_ne_ret_of_retSplit_eq_none hs a (h ▸ hq), ?_⟩
    rw [after_bind_of_retSplit_eq_none f p l hs, hq]
    rfl
  · obtain ⟨h1, h2⟩ := reach_of_reach_bind_of_retSplit hl hs
    obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
    exact .inr ⟨a, l₁, l₂, rfl, he, h1, ha, h2, after_bind_of_retSplit_eq_some f hs⟩

/-- `p` at a return is found by `retSplit` there. -/
theorem retSplit_self {p : VerifierProgram α} {l : List Ev} {a : α} (h : p.after l = some (ret a)) :
    p.retSplit l = some (a, l, []) := by
  simpa using retSplit_of_after p l [] h

end VerifierProgram

namespace Spec

variable {p : VerifierProgram α} {Pre Pre' : List Ev → Prop} {Post Post' : α → List Ev → Prop}
  {εmax εmax' L L' T T' : ENNReal}

/-! ## Consequence -/

/-- **Consequence**: a stronger precondition, a weaker postcondition, a larger `εmax` and lead,
a smaller follower's allowance. -/
def mono (S : Spec p Pre Post εmax L T) (hPre : ∀ h, Pre' h → Pre h)
    (hPost : ∀ a h, Post a h → Post' a h) (hε : εmax ≤ εmax') (hL : L ≤ L') (hT : T' ≤ T) :
    Spec p Pre' Post' εmax' L' T' where
  D := S.D
  V := S.V
  le_one := S.le_one
  start_D h hp := S.start_D h (hPre h hp)
  start_V h hp := (S.start_V h (hPre h hp)).trans hL
  read := S.read
  grind := S.grind
  commit := S.commit
  sample := S.sample
  query := S.query
  moveEnd := S.moveEnd
  retEnd := S.retEnd
  retDoom hl ha hD := le_trans (min_le_min_left 1 hT) (S.retDoom hl ha hD)
  post hl ha hD := hPost _ _ (S.post hl ha hD)
  bound hl hne hm hD := (S.bound hl hne hm hD).trans hε

/-- **A dead branch**: any program from an unsatisfiable precondition, with any lead (doom never
holds and the potential is `1`). -/
def dead : Spec p (fun _ ↦ False) Post εmax L T where
  D _ _ := False
  V _ _ := 1
  le_one _ _ := le_rfl
  start_D _ h := h
  start_V _ h := h.elim
  read := by intros; contradiction
  grind := by intros; contradiction
  commit := by intros; contradiction
  sample := by intros; exact avg_le_one _ fun _ ↦ le_rfl
  query := by intros; exact le_rfl
  moveEnd := by intros; exact le_rfl
  retEnd := by intros; exact le_rfl
  retDoom := by intros; contradiction
  post := by intros; contradiction
  bound := by intros; contradiction

open Classical in
/-- **An existential precondition**: a family of specifications, one per witness `i` of the
precondition, is a specification from `∃ i, Pre i`, the witness chosen from the start history
(doom and potential depend on the start history only through it). -/
noncomputable def exPre {ι : Type} {Pre : ι → List Ev → Prop}
    (S : ∀ i, Spec p (Pre i) Post εmax L T) : Spec p (fun h ↦ ∃ i, Pre i h) Post εmax L T where
  D h₀ l := if h : ∃ i, Pre i h₀ then (S h.choose).D h₀ l else False
  V h₀ l := if h : ∃ i, Pre i h₀ then (S h.choose).V h₀ l else 1
  le_one h₀ l := by split_ifs <;> first | exact (S _).le_one _ _ | exact le_rfl
  start_D h₀ h := by rw [dite_eq_left h]; exact (S _).start_D h₀ h.choose_spec
  start_V h₀ h := by rw [dite_eq_left h]; exact (S _).start_V h₀ h.choose_spec
  read x hl ha hD := by
    split_ifs at hD ⊢ with h
    exact (S _).read x hl ha hD
  grind hl ha hD := by
    split_ifs at hD ⊢ with h
    exact (S _).grind hl ha hD
  commit word hl ha hw hD := by
    split_ifs at hD ⊢ with h
    exact (S _).commit word hl ha hw hD
  sample hl ha := by
    split_ifs with h
    · exact (S _).sample hl ha
    · exact avg_le_one _ fun _ ↦ le_rfl
  query hl ha hq := by
    split_ifs with h
    · exact (S _).query hl ha hq
    · exact le_rfl
  moveEnd hl ha hm hD := by
    split_ifs at hD ⊢ with h
    · exact (S _).moveEnd hl ha hm hD
    · exact le_rfl
  retEnd hl ha hD := by
    split_ifs at hD ⊢ with h
    · exact (S _).retEnd hl ha hD
    · exact le_rfl
  retDoom hl ha hD := by
    split_ifs at hD ⊢ with h
    exact (S _).retDoom hl ha hD
  post hl ha hD := by
    split_ifs at hD with h
    exact (S _).post hl ha hD
  bound hl hne hm hD := by
    split_ifs at hD ⊢ with h
    exact (S _).bound hl hne hm hD

/-- Transport along an equality of programs (for a `match` or a definitional unfolding). -/
def congr {p' : VerifierProgram α} (h : p = p') (S : Spec p Pre Post εmax L T) :
    Spec p' Pre Post εmax L T := h ▸ S

/-- **Case split** on a decidable proposition. -/
def ite {c : Prop} [Decidable c] {p₁ p₂ : VerifierProgram α} (S₁ : c → Spec p₁ Pre Post εmax L T)
    (S₂ : ¬ c → Spec p₂ Pre Post εmax L T) : Spec (if c then p₁ else p₂) Pre Post εmax L T :=
  if h : c then (S₁ h).congr (by simp [h]) else (S₂ h).congr (by simp [h])

/-! ## Sequencing -/

section Bind

variable {f : α → VerifierProgram β} {Q : β → List Ev → Prop} {Lp Lf : ENNReal}
  (S : Spec p Pre Post εmax Lp Lf) (F : ∀ a, Spec (f a) (Post a) Q εmax Lf T)

/-- Doom of `p.bind f`: `p`'s strictly inside `p`; at a return of `p`, `p`'s and the start doom
of `f a`; after it, `f a`'s. -/
def bindD (h₀ l : List Ev) : Prop :=
  match p.retSplit l with
  | none => S.D h₀ l
  | some (a, l₁, l₂) => (l₂ = [] → S.D h₀ l₁) ∧ (F a).D (h₀ ++ l₁) l₂

open Classical in
/-- The potential of `p.bind f`: `p`'s strictly inside `p`; at a return of `p`, the start
potential of `f a` in `p`'s doom and `1` outside it; after it, `f a`'s. -/
noncomputable def bindV (h₀ l : List Ev) : ENNReal :=
  match p.retSplit l with
  | none => S.V h₀ l
  | some (a, l₁, l₂) => if l₂ = [] ∧ ¬ S.D h₀ l₁ then 1 else (F a).V (h₀ ++ l₁) l₂

variable {S F}

theorem bindD_none {h₀ l : List Ev} (hs : p.retSplit l = none) :
    bindD S F h₀ l ↔ S.D h₀ l := by
  unfold bindD; rw [hs]

theorem bindD_some {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) :
    bindD S F h₀ l ↔ (l₂ = [] → S.D h₀ l₁) ∧ (F a).D (h₀ ++ l₁) l₂ := by
  unfold bindD; rw [hs]

theorem bindV_none {h₀ l : List Ev} (hs : p.retSplit l = none) :
    bindV S F h₀ l = S.V h₀ l := by
  unfold bindV; rw [hs]

open Classical in
theorem bindV_some {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) :
    bindV S F h₀ l = if l₂ = [] ∧ ¬ S.D h₀ l₁ then 1 else (F a).V (h₀ ++ l₁) l₂ := by
  unfold bindV; rw [hs]

theorem bindD_after {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hne : l₂ ≠ []) :
    bindD S F h₀ l ↔ (F a).D (h₀ ++ l₁) l₂ := by
  rw [bindD_some hs]; simp [hne]

theorem bindV_after {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hne : l₂ ≠ []) :
    bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ := by
  rw [bindV_some hs]; simp [hne]

/-- At a return of `p` in doom, `f a` starts in doom with a potential at most `p`'s. -/
theorem ret_doom {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) (hD : S.D h₀ l₁) :
    (F a).D (h₀ ++ l₁) [] ∧ (F a).V (h₀ ++ l₁) [] ≤ S.V h₀ l₁ := by
  have hpost := S.post hp ha hD
  exact ⟨(F a).start_D _ hpost,
    le_trans (le_min ((F a).le_one _ _) ((F a).start_V _ hpost)) (S.retDoom hp ha hD)⟩

/-- At a return of `p`, the potential of the composite is at most `p`'s. -/
theorem bindV_le_at_ret {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) : bindV S F h₀ l₁ ≤ S.V h₀ l₁ := by
  rw [bindV_some (retSplit_self ha)]
  by_cases hD : S.D h₀ l₁
  · simpa [hD] using (ret_doom hp ha hD).2
  · simpa [hD] using S.retEnd hp ha hD

/-- At a return of `p` in doom, the composite is in doom. -/
theorem bindD_at_ret {h₀ l₁ : List Ev} {a : α} (hp : p.Reach h₀ l₁)
    (ha : p.after l₁ = some (ret a)) (hD : S.D h₀ l₁) : bindD S F h₀ l₁ :=
  (bindD_some (retSplit_self ha)).2 ⟨fun _ ↦ hD, (ret_doom hp ha hD).1⟩

/-- One event past a history strictly inside `p`: the composite's potential is at most `p`'s. -/
theorem bindV_le_child {h₀ l : List Ev} {e : Ev} (hs : p.retSplit l = none)
    (hp : p.Reach h₀ (l ++ [e])) : bindV S F h₀ (l ++ [e]) ≤ S.V h₀ (l ++ [e]) := by
  rcases hs' : p.retSplit (l ++ [e]) with _ | ⟨a, l₁, l₂⟩
  · rw [bindV_none hs']
  · obtain ⟨rfl, rfl⟩ := retSplit_concat hs hs'
    exact bindV_le_at_ret hp (by simpa using (retSplit_eq_some_iff.1 hs').2)

/-- One event past a history strictly inside `p`: `p`'s doom gives the composite's. -/
theorem bindD_child {h₀ l : List Ev} {e : Ev} (hs : p.retSplit l = none)
    (hp : p.Reach h₀ (l ++ [e])) (hD : S.D h₀ (l ++ [e])) : bindD S F h₀ (l ++ [e]) := by
  rcases hs' : p.retSplit (l ++ [e]) with _ | ⟨a, l₁, l₂⟩
  · exact (bindD_none hs').2 hD
  · obtain ⟨rfl, rfl⟩ := retSplit_concat hs hs'
    exact bindD_at_ret hp (by simpa using (retSplit_eq_some_iff.1 hs').2) hD

/-- A prover move keeps the composite's doom, given that it keeps `p`'s and `f a`'s. -/
theorem bindD_keep {h₀ l : List Ev} (e : Ev) (hl : (p.bind f).Reach h₀ l) (hD : bindD S F h₀ l)
    (hp : ∀ q, p.Reach h₀ l → p.after l = some q → (∀ a, q ≠ ret a) →
      (p.bind f).after l = some (q.bind f) → S.D h₀ l →
        p.Reach h₀ (l ++ [e]) ∧ S.D h₀ (l ++ [e]))
    (hf : ∀ a l₁ l₂, (f a).Reach (h₀ ++ l₁) l₂ → (f a).after l₂ = (p.bind f).after l →
      (F a).D (h₀ ++ l₁) l₂ → (F a).D (h₀ ++ l₁) (l₂ ++ [e])) :
    bindD S F h₀ (l ++ [e]) := by
  rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
  · obtain ⟨hr', hD'⟩ := hp q hr hq hnr hb ((bindD_none hs).1 hD)
    exact bindD_child hs hr' hD'
  · rw [bindD_after (retSplit_append [e] hs) (by simp)]
    exact hf a l₁ l₂ h2 hb.symm ((bindD_some hs).1 hD).2

/-- Outside the composite's doom past a return of `p`: the potential is `1`, or `f a`'s outside
`f a`'s doom. -/
theorem bindV_of_not_bindD {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hD : ¬ bindD S F h₀ l) :
    1 ≤ bindV S F h₀ l ∨ (bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ ∧ ¬ (F a).D (h₀ ++ l₁) l₂) := by
  rw [bindD_some hs] at hD
  rw [bindV_some hs]
  by_cases hc : l₂ = [] ∧ ¬ S.D h₀ l₁
  · exact .inl (by simp [hc])
  · refine .inr ⟨by simp [hc], fun hF ↦ hD ⟨fun h ↦ ?_, hF⟩⟩
    by_contra hn
    exact hc ⟨h, hn⟩

/-- In the composite's doom past a return of `p`, the potential is `f a`'s. -/
theorem bindV_of_bindD {h₀ l : List Ev} {a : α} {l₁ l₂ : List Ev}
    (hs : p.retSplit l = some (a, l₁, l₂)) (hD : bindD S F h₀ l) :
    bindV S F h₀ l = (F a).V (h₀ ++ l₁) l₂ ∧ (F a).D (h₀ ++ l₁) l₂ := by
  rw [bindD_some hs] at hD
  rw [bindV_some hs]
  refine ⟨?_, hD.2⟩
  have : ¬ (l₂ = [] ∧ ¬ S.D h₀ l₁) := fun ⟨h1, h2⟩ ↦ h2 (hD.1 h1)
  simp only [this, ite_false]

variable (S F)

/-- **Sequencing.** `p` specified with the follower's allowance `Lf`, `f a` from `Post a` with
lead `Lf`, give `p.bind f` from `Pre` with `p`'s lead. -/
noncomputable def bind : Spec (p.bind f) Pre Q εmax Lp T where
  D := bindD S F
  V := bindV S F
  le_one h₀ l := by
    unfold bindV
    split
    · exact S.le_one _ _
    · split_ifs
      · exact le_rfl
      · exact (F _).le_one _ _
  start_D h₀ hPre := by
    rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
    · exact (bindD_none hs).2 (S.start_D h₀ hPre)
    · obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
      exact bindD_at_ret .nil ha (S.start_D h₀ hPre)
  start_V h₀ hPre := by
    rcases hs : p.retSplit [] with _ | ⟨a, l₁, l₂⟩
    · rw [bindV_none hs]; exact S.start_V h₀ hPre
    · obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 he.symm
      exact (bindV_le_at_ret .nil ha).trans (S.start_V h₀ hPre)
  read := by
    intro h₀ l k x hl ha hD
    refine bindD_keep _ hl hD (fun q hr hq hnr hb hD ↦ ?_)
      (fun a _ _ hr he hD ↦ (F a).read x hr (he.trans ha) hD)
    rw [ha] at hb
    cases q with
    | ret a => exact absurd rfl (hnr a)
    | read k' => exact ⟨.read x hr hq, S.read x hr hq hD⟩
    | _ => simp [VerifierProgram.bind] at hb
  grind := by
    intro h₀ l b k hl ha hD
    refine bindD_keep _ hl hD (fun q hr hq hnr hb hD ↦ ?_)
      (fun a _ _ hr he hD ↦ (F a).grind hr (he.trans ha) hD)
    rw [ha] at hb
    cases q with
    | ret a => exact absurd rfl (hnr a)
    | grind b' k' =>
      simp only [VerifierProgram.bind, Option.some.injEq, VerifierProgram.grind.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact ⟨.grind hr hq, S.grind hr hq hD⟩
    | _ => simp [VerifierProgram.bind] at hb
  commit := by
    intro h₀ l ht w k word hl ha hw hD
    refine bindD_keep _ hl hD (fun q hr hq hnr hb hD ↦ ?_)
      (fun a _ _ hr he hD ↦ (F a).commit word hr (he.trans ha) hw hD)
    rw [ha] at hb
    cases q with
    | ret a => exact absurd rfl (hnr a)
    | commit ht' w' k' =>
      simp only [VerifierProgram.bind, Option.some.injEq, VerifierProgram.commit.injEq] at hb
      obtain ⟨rfl, rfl, -⟩ := hb
      exact ⟨.commit word hr hq hw, S.commit word hr hq hw hD⟩
    | _ => simp [VerifierProgram.bind] at hb
  sample := by
    intro h₀ l k hl ha
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | sample k' =>
        rw [bindV_none hs]
        calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, bindV S F h₀ (l ++ [Ev.sample c])
            ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V h₀ (l ++ [Ev.sample c]) := by
              gcongr with c
              exact bindV_le_child hs (.sample c hr hq)
          _ ≤ S.V h₀ l := S.sample hr hq
      | _ => simp [VerifierProgram.bind] at hb
    · have hfa : (f a).after l₂ = some (.sample k) := hb.symm.trans ha
      have hc : ∀ c, bindV S F h₀ (l ++ [Ev.sample c]) = (F a).V (h₀ ++ l₁) (l₂ ++ [Ev.sample c]) :=
        fun c ↦ bindV_after (retSplit_append [Ev.sample c] hs) (by simp)
      simp only [hc]
      rw [bindV_some hs]
      split_ifs
      · exact avg_le_one _ fun c ↦ (F a).le_one _ _
      · exact (F a).sample h2 hfa
  query := by
    intro h₀ l i ps k rows hl ha hans
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, he, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | query i' ps' k' =>
        simp only [VerifierProgram.bind, Option.some.injEq, VerifierProgram.query.injEq] at hb
        obtain ⟨rfl, rfl, -⟩ := hb
        rw [bindV_none hs]
        exact (bindV_le_child hs (.query hr hq hans)).trans (S.query hr hq hans)
      | _ => simp [VerifierProgram.bind] at hb
    · have hfa : (f a).after l₂ = some (.query i ps k) := hb.symm.trans ha
      rw [bindV_after (retSplit_append [Ev.query rows] hs) (by simp), bindV_some hs]
      split_ifs
      · exact (F a).le_one _ _
      · exact (F a).query h2 hfa (by rw [List.append_assoc, ← he]; exact hans)
  moveEnd := by
    intro h₀ l q' hl ha hm hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha, Option.some.injEq] at hb
      subst hb
      rw [bindV_none hs]
      exact S.moveEnd hr hq ((bind_isMove hnr).1 hm) (fun h ↦ hD ((bindD_none hs).2 h))
    · rcases bindV_of_not_bindD hs hD with h | ⟨h, hn⟩
      · exact h
      · rw [h]; exact (F a).moveEnd h2 (hb.symm.trans ha) hm hn
  retEnd := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · rcases bindV_of_not_bindD hs hD with h | ⟨h, hn⟩
      · exact h
      · rw [h]; exact (F a).retEnd h2 (hb.symm.trans ha) hn
  retDoom := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, -, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · obtain ⟨h, hF⟩ := bindV_of_bindD hs hD
      rw [h]; exact (F a).retDoom h2 (hb.symm.trans ha) hF
  post := by
    intro h₀ l b hl ha hD
    rcases reach_bind_pos hl with ⟨hs, hr, q, hq, hnr, hb⟩ | ⟨a, l₁, l₂, hs, he, -, -, h2, hb⟩
    · rw [ha] at hb
      cases q with
      | ret a => exact absurd rfl (hnr a)
      | _ => simp [VerifierProgram.bind] at hb
    · have := (F a).post h2 (hb.symm.trans ha) (bindV_of_bindD hs hD).2
      rwa [List.append_assoc, ← he] at this
  bound := by
    intro h₀ l hl hne hm hD
    rcases reach_bind_pos hl with ⟨hs, hr, -, -, -, -⟩ | ⟨a, l₁, l₂, hs, he, h1, ha1, h2, hb⟩
    · rw [bindV_none hs]
      exact S.bound hr hne hm ((bindD_none hs).1 hD)
    · obtain ⟨hV, hF⟩ := bindV_of_bindD hs hD
      rw [hV]
      by_cases h₂ : l₂ = []
      · subst h₂
        simp only [List.append_nil] at he
        subst he
        have hD₁ := ((bindD_some hs).1 hD).1 rfl
        exact le_trans (by gcongr; exact (ret_doom h1 ha1 hD₁).2) (S.bound h1 hne hm hD₁)
      · subst he
        rw [grindBits_append h₂]
        exact (F a).bound h2 h₂ ((endsMove_append h₂).1 hm) hF

/-- The doom of a sequence. -/
theorem bind_D : (S.bind F).D = bindD S F := rfl

/-- **Sequencing** in `do`-notation. -/
noncomputable def bind' : Spec (p >>= f) Pre Q εmax Lp T := S.bind F

end Bind

end Spec

end
end LeanVM.Protocol.Compile

end ScopeLvmSpecRulesBind

section ScopeLvmCertSFrame
-- WP-14 (ASM). `Spec.frame`, `Spec.retInv`, `Spec.congr_D`: ported from leanVM
-- `formal/lean_vm/LeanVM/Protocol/EndToEnd/Sound/Frame.lean` (formal rev 40f877dc), unchanged
-- statements and proofs (namespace `LeanVM.Protocol.Compile`); `Spec.orStable` is new for lvm (two
-- commitments opened one after the other, BLUEPRINT A16).


/-!
# Frame rules for the assembly

* `Spec.frame` (leanVM): an invariant `J` of the history that the sub-program's runs keep is
  carried from the precondition to the postcondition.
* `Spec.retInv` (leanVM): a property of every value the program can return is added to the
  postcondition.
* **`Spec.orStable`** (new): a sub-program specified from `A` with postcondition `False` (it never
  returns in doom: a stacked opening), and a predicate `M` its runs keep (it commits nothing that
  `M` reads), give a specification from `A ∨ M` with postcondition `M`. Doom is `A`'s where `A`
  holds at the start, else `M`, kept to the return; the potential there is the follower's
  allowance. This is how `C_main`'s opening precondition is carried across `C_rec`'s opening
  (WP-7 hand-off a): the doom before the openings is "`C_rec`'s claims fail or `C_main`'s fail".
* **`Spec.or`** (new): two specifications of one program give one whose doom is the union (the
  potential is the smaller of the two). `P_S`'s certificate is the union of the statement's doom
  (`psSpec`) and the residual's doom (`LvmCertSRes`): not doomed at every boundary then gives both
  a good candidate pair and a residual that is the fold of `C_rec`'s candidate (the decoder's input).
* **`Spec.atRet`** (new): a program of prover moves only (`MovesOnly`, e.g. `readScalars n`), from no
  doom, whose doom is created at its return (`Post` there), as `Spec.commitP` creates it at a
  commitment.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters

section

variable {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
  {εmax L T : ENNReal}

namespace Spec

open Classical in
/-- **The frame rule** (leanVM): an invariant `J` of the history that every run of `p` keeps is
carried from the precondition to the postcondition. -/
noncomputable def frame (S : Spec p Pre Post εmax L T) (J : List Ev → Prop)
    (hJ : ∀ h₀ l, p.Reach h₀ l → J h₀ → J (h₀ ++ l)) :
    Spec p (fun h ↦ Pre h ∧ J h) (fun a h ↦ Post a h ∧ J h) εmax L T where
  D h₀ l := J h₀ ∧ S.D h₀ l
  V h₀ l := if J h₀ then S.V h₀ l else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, le_rfl]
  start_D h₀ h := ⟨h.2, S.start_D h₀ h.1⟩
  start_V h₀ h := by simp only [h.2, ↓reduceIte]; exact S.start_V h₀ h.1
  read x hl ha hD := ⟨hD.1, S.read x hl ha hD.2⟩
  grind hl ha hD := ⟨hD.1, S.grind hl ha hD.2⟩
  commit word hl ha hw hD := ⟨hD.1, S.commit word hl ha hw hD.2⟩
  sample {h₀ _ _} hl ha := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.sample hl ha
    · simp only [hJ0, ↓reduceIte]; exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ _ _ _ _ _} hl ha hans := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.query hl ha hans
    · simp [hJ0]
  moveEnd {h₀ _ _} hl ha hm hD := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.moveEnd hl ha hm fun h ↦ hD ⟨hJ0, h⟩
    · simp [hJ0]
  retEnd {h₀ _ _} hl ha hD := by
    by_cases hJ0 : J h₀
    · simp only [hJ0, ↓reduceIte]; exact S.retEnd hl ha fun h ↦ hD ⟨hJ0, h⟩
    · simp [hJ0]
  retDoom hl ha hD := by simp only [hD.1, ↓reduceIte]; exact S.retDoom hl ha hD.2
  post hl ha hD := ⟨S.post hl ha hD.2, hJ _ _ hl hD.1⟩
  bound hl hne hm hD := by simp only [hD.1, ↓reduceIte]; exact S.bound hl hne hm hD.2

/-- The doom of a framed specification. -/
theorem frame_D (S : Spec p Pre Post εmax L T) (J : List Ev → Prop)
    (hJ : ∀ h₀ l, p.Reach h₀ l → J h₀ → J (h₀ ++ l)) (h₀ l : List Ev) :
    (S.frame J hJ).D h₀ l ↔ J h₀ ∧ S.D h₀ l := Iff.rfl

/-- **A return invariant** (leanVM): a property of every value `p` returns is added to the
postcondition. -/
def retInv (S : Spec p Pre Post εmax L T) (Q : α → Prop)
    (hQ : ∀ l a, p.after l = some (.ret a) → Q a) :
    Spec p Pre (fun a h ↦ Post a h ∧ Q a) εmax L T where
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
  retDoom := S.retDoom
  post hl ha hD := ⟨S.post hl ha hD, hQ _ _ ha⟩
  bound := S.bound

/-- The doom of a specification transported along an equality of programs is unchanged. -/
theorem congr_D {p' : VerifierProgram α} (h : p = p') (S : Spec p Pre Post εmax L T) :
    (S.congr h).D = S.D := by
  subst h; rfl

/-- The average of a constant over the challenges is the constant. -/
theorem avg_const (k : ENNReal) : (Fintype.card E : ENNReal)⁻¹ * ∑ _c : E, k = k := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

open Classical in
/-- **Carry a stable predicate across a sub-program that never returns in doom** (new): from
`A ∨ M`, doom is `S`'s where `A` holds at the start, otherwise `M`, which every run keeps; the
postcondition is `M`. The lead is the larger of `S`'s and the follower's allowance. -/
noncomputable def orStable {A M : List Ev → Prop} (S : Spec p A (fun _ _ ↦ False) εmax L T)
    (hM : ∀ h₀ l, p.Reach h₀ l → M h₀ → M (h₀ ++ l)) (hT : T ≤ εmax) :
    Spec p (fun h ↦ A h ∨ M h) (fun _ h ↦ M h) εmax (max L T) T where
  D h₀ l := if A h₀ then S.D h₀ l else M h₀
  V h₀ l := if A h₀ then S.V h₀ l else if M h₀ then min 1 T else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, min_le_left _ _, le_rfl]
  start_D h₀ h := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.start_D h₀ hA
    · simp only [hA, ↓reduceIte]; exact h.resolve_left hA
  start_V h₀ h := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact (S.start_V h₀ hA).trans (le_max_left _ _)
    · simp only [hA, h.resolve_left hA, ↓reduceIte]
      exact (min_le_right _ _).trans (le_max_right _ _)
  read {h₀ _ _} x hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.read x hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  grind {h₀ _ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.grind hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  commit {h₀ _ _ _ _} word hl ha hw hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.commit word hl ha hw hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  sample {h₀ _ _} hl ha := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.sample hl ha
    · by_cases hM0 : M h₀
      · simp only [hA, hM0, ↓reduceIte, avg_const, le_refl]
      · simp only [hA, hM0, ↓reduceIte]; exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ _ _ _ _ _} hl ha hans := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.query hl ha hans
    · simp only [hA, ↓reduceIte]; exact le_rfl
  moveEnd {h₀ _ _} hl ha hm hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.moveEnd hl ha hm hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  retEnd {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.retEnd hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  retDoom {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.retDoom hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  post {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD; exact (S.post hl ha hD).elim
    · simp only [hA, ↓reduceIte] at hD; exact hM _ _ hl hD
  bound {h₀ _} hl hne hm hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.bound hl hne hm hD
    · simp only [hA, ↓reduceIte] at hD ⊢
      simp only [hD, ↓reduceIte]
      calc (2 : ENNReal)⁻¹ ^ grindBits _ * min 1 T ≤ 1 * min 1 T := by
            gcongr; exact pow_le_one₀ (by simp) (ENNReal.inv_le_one.2 (by norm_num))
        _ ≤ εmax := by rw [one_mul]; exact (min_le_right _ _).trans hT

open Classical in
/-- **Carry a predicate across a sub-program that never returns in doom, changing it at the
return** (new for lvm2, `orStable` with the carried predicate checked only at the returns): from
`A ∨ M`, doom is `S`'s where `A` holds at the start, otherwise `M` (of the start); the
postcondition is `M'`, which every completed run turns `M` into. `C_main`'s opening precondition
crosses `C_rec`'s two-level opening this way: that opening adds exactly one commitment. -/
noncomputable def orStableRet {A M M' : List Ev → Prop} (S : Spec p A (fun _ _ ↦ False) εmax L T)
    (hM : ∀ h₀ l a, p.Reach h₀ l → p.after l = some (.ret a) → M h₀ → M' (h₀ ++ l))
    (hT : T ≤ εmax) :
    Spec p (fun h ↦ A h ∨ M h) (fun _ h ↦ M' h) εmax (max L T) T where
  D h₀ l := if A h₀ then S.D h₀ l else M h₀
  V h₀ l := if A h₀ then S.V h₀ l else if M h₀ then min 1 T else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, min_le_left _ _, le_rfl]
  start_D h₀ h := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.start_D h₀ hA
    · simp only [hA, ↓reduceIte]; exact h.resolve_left hA
  start_V h₀ h := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact (S.start_V h₀ hA).trans (le_max_left _ _)
    · simp only [hA, h.resolve_left hA, ↓reduceIte]
      exact (min_le_right _ _).trans (le_max_right _ _)
  read {h₀ _ _} x hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.read x hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  grind {h₀ _ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.grind hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  commit {h₀ _ _ _ _} word hl ha hw hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.commit word hl ha hw hD
    · simp only [hA, ↓reduceIte] at hD ⊢; exact hD
  sample {h₀ _ _} hl ha := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.sample hl ha
    · by_cases hM0 : M h₀
      · simp only [hA, hM0, ↓reduceIte, avg_const, le_refl]
      · simp only [hA, hM0, ↓reduceIte]; exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ _ _ _ _ _} hl ha hans := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte]; exact S.query hl ha hans
    · simp only [hA, ↓reduceIte]; exact le_rfl
  moveEnd {h₀ _ _} hl ha hm hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.moveEnd hl ha hm hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  retEnd {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.retEnd hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  retDoom {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.retDoom hl ha hD
    · simp only [hA, ↓reduceIte] at hD ⊢; simp [hD]
  post {h₀ _ _} hl ha hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD; exact (S.post hl ha hD).elim
    · simp only [hA, ↓reduceIte] at hD; exact hM _ _ _ hl ha hD
  bound {h₀ _} hl hne hm hD := by
    by_cases hA : A h₀
    · simp only [hA, ↓reduceIte] at hD ⊢; exact S.bound hl hne hm hD
    · simp only [hA, ↓reduceIte] at hD ⊢
      simp only [hD, ↓reduceIte]
      calc (2 : ENNReal)⁻¹ ^ grindBits _ * min 1 T ≤ 1 * min 1 T := by
            gcongr; exact pow_le_one₀ (by simp) (ENNReal.inv_le_one.2 (by norm_num))
        _ ≤ εmax := by rw [one_mul]; exact (min_le_right _ _).trans hT

open Classical in
/-- **The union of two dooms** (new): doom is either's, the potential the smaller one. -/
noncomputable def or {Pre₁ Pre₂ : List Ev → Prop} {Post₁ Post₂ : α → List Ev → Prop}
    (S₁ : Spec p Pre₁ Post₁ εmax L T) (S₂ : Spec p Pre₂ Post₂ εmax L T) :
    Spec p (fun h ↦ Pre₁ h ∨ Pre₂ h) (fun a h ↦ Post₁ a h ∨ Post₂ a h) εmax L T where
  D h₀ l := S₁.D h₀ l ∨ S₂.D h₀ l
  V h₀ l := min (S₁.V h₀ l) (S₂.V h₀ l)
  le_one h₀ l := (min_le_left _ _).trans (S₁.le_one _ _)
  start_D h₀ h := h.imp (S₁.start_D h₀) (S₂.start_D h₀)
  start_V h₀ h := h.elim (fun h ↦ (min_le_left _ _).trans (S₁.start_V h₀ h))
    (fun h ↦ (min_le_right _ _).trans (S₂.start_V h₀ h))
  read x hl ha hD := hD.imp (S₁.read x hl ha) (S₂.read x hl ha)
  grind hl ha hD := hD.imp (S₁.grind hl ha) (S₂.grind hl ha)
  commit word hl ha hw hD := hD.imp (S₁.commit word hl ha hw) (S₂.commit word hl ha hw)
  sample {h₀ l _} hl ha := le_min
    (le_trans (by gcongr with c; exact min_le_left _ _) (S₁.sample hl ha))
    (le_trans (by gcongr with c; exact min_le_right _ _) (S₂.sample hl ha))
  query hl ha hans := min_le_min (S₁.query hl ha hans) (S₂.query hl ha hans)
  moveEnd hl ha hm hD := le_min (S₁.moveEnd hl ha hm fun h ↦ hD (.inl h))
    (S₂.moveEnd hl ha hm fun h ↦ hD (.inr h))
  retEnd hl ha hD := le_min (S₁.retEnd hl ha fun h ↦ hD (.inl h))
    (S₂.retEnd hl ha fun h ↦ hD (.inr h))
  retDoom {h₀ l _} hl ha _ := le_min
    (if h1 : S₁.D h₀ l then S₁.retDoom hl ha h1 else (min_le_left _ _).trans (S₁.retEnd hl ha h1))
    (if h2 : S₂.D h₀ l then S₂.retDoom hl ha h2 else (min_le_left _ _).trans (S₂.retEnd hl ha h2))
  post hl ha hD := hD.imp (S₁.post hl ha) (S₂.post hl ha)
  bound hl hne hm hD := hD.elim
    (fun h ↦ le_trans (by gcongr; exact min_le_left _ _) (S₁.bound hl hne hm h))
    (fun h ↦ le_trans (by gcongr; exact min_le_right _ _) (S₂.bound hl hne hm h))

/-- The doom of a union. -/
theorem or_D {Pre₁ Pre₂ : List Ev → Prop} {Post₁ Post₂ : α → List Ev → Prop}
    (S₁ : Spec p Pre₁ Post₁ εmax L T) (S₂ : Spec p Pre₂ Post₂ εmax L T) (h₀ l : List Ev) :
    (S₁.or S₂).D h₀ l ↔ S₁.D h₀ l ∨ S₂.D h₀ l := Iff.rfl

end Spec

/-! ## Programs of prover moves only -/

namespace VerifierProgram

/-- **`p` has no challenge and no opening** (only prover moves, returns and rejections). -/
def MovesOnly : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, MovesOnly (k x)
  | .sample _ => False
  | .grind _ k => MovesOnly k
  | .commit _ _ k => MovesOnly k
  | .query _ _ _ => False

variable {β : Type}

theorem MovesOnly.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : p.MovesOnly)
    (hf : ∀ a, (f a).MovesOnly) : (p.bind f).MovesOnly := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact hp.elim
  | grind b k ih => exact ih hp
  | commit ht w k ih => exact ih hp
  | query i ps k ih => exact hp.elim

theorem MovesOnly.after {p q : VerifierProgram α} (hp : p.MovesOnly) {l : List Ev}
    (h : p.after l = some q) : q.MovesOnly := by
  induction l generalizing p with
  | nil => cases p <;> (cases h; exact hp)
  | cons e es ih =>
    cases p <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    all_goals first
      | exact ih (hp _) h
      | exact hp.elim
      | (refine ih ?_ h; exact hp)
      | (split_ifs at h; refine ih ?_ h; exact hp)

theorem movesOnly_readScalars : ∀ n, (readScalars n).MovesOnly
  | 0 => trivial
  | n + 1 => MovesOnly.bind (p := readScalar) (fun _ ↦ trivial) fun _ ↦
      MovesOnly.bind (movesOnly_readScalars n) fun _ ↦ trivial

end VerifierProgram

namespace Spec

open Classical in
/-- **Doom created at the return** of a program of prover moves only (new): from no doom, doom is
`Post` at the return; the boundary there carries the follower's allowance. -/
noncomputable def atRet {Post : α → List Ev → Prop} (hp : p.MovesOnly) (hT : T ≤ εmax) :
    Spec p (fun _ ↦ False) Post εmax 0 T where
  D h₀ l := ∃ a, p.after l = some (.ret a) ∧ Post a (h₀ ++ l)
  V h₀ l := if ∃ a, p.after l = some (.ret a) ∧ Post a (h₀ ++ l) then min 1 T else 1
  le_one h₀ l := by split_ifs <;> simp
  start_D _ h := h.elim
  start_V _ h := h.elim
  read := by
    rintro _ _ _ _ - ha ⟨a, ha', -⟩; rw [ha] at ha'; cases ha'
  grind := by
    rintro _ _ _ _ - ha ⟨a, ha', -⟩; rw [ha] at ha'; cases ha'
  commit := by
    rintro _ _ _ _ _ _ - ha - ⟨a, ha', -⟩; rw [ha] at ha'; cases ha'
  sample := by
    intro _ _ _ _ ha; exact ((hp.after ha : VerifierProgram.MovesOnly (.sample _)) : False).elim
  query := by
    intro _ _ _ _ _ _ _ ha; exact ((hp.after ha : VerifierProgram.MovesOnly (.query _ _ _)) : False).elim
  moveEnd := by intro _ _ _ _ _ _ hD; simp [hD]
  retEnd := by intro _ _ _ _ _ hD; simp [hD]
  retDoom := by intro _ _ _ _ _ hD; simp [hD]
  post := by
    rintro _ _ a - ha ⟨a', ha', hP⟩
    rw [ha] at ha'; cases ha'; exact hP
  bound := by
    intro _ _ _ _ _ hD
    simp only [hD, ↓reduceIte]
    calc (2 : ENNReal)⁻¹ ^ grindBits _ * min 1 T ≤ 1 * min 1 T := by
          gcongr; exact pow_le_one₀ (by simp) (ENNReal.inv_le_one.2 (by norm_num))
      _ ≤ εmax := by rw [one_mul]; exact (min_le_right _ _).trans hT

/-- The doom of `atRet`. -/
theorem atRet_D {Post : α → List Ev → Prop} (hp : p.MovesOnly) (hT : T ≤ εmax) (h₀ l : List Ev) :
    (atRet (Post := Post) hp hT).D h₀ l ↔ ∃ a, p.after l = some (.ret a) ∧ Post a (h₀ ++ l) :=
  Iff.rfl

end Spec

/-! ## Programs with no commitment and no proof of work -/

namespace VerifierProgram

/-- **`p` commits nothing** (every node reachable in `p` is not a commitment). -/
def NoCommit : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoCommit (k x)
  | .sample k => ∀ c, NoCommit (k c)
  | .grind _ k => NoCommit k
  | .commit _ _ _ => False
  | .query _ _ k => ∀ r, NoCommit (k r)

/-- **`p` asks no proof of work.** -/
def NoGrind : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoGrind (k x)
  | .sample k => ∀ c, NoGrind (k c)
  | .grind _ _ => False
  | .commit _ _ k => NoGrind k
  | .query _ _ k => ∀ r, NoGrind (k r)

variable {β : Type}

theorem commits_app (h l : List Ev) : commits (h ++ l) = commits h ++ commits l := by
  induction h with
  | nil => rfl
  | cons e es ih => cases e <;> simp [commits, ih]

theorem NoCommit.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : p.NoCommit)
    (hf : ∀ a, (f a).NoCommit) : (p.bind f).NoCommit := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit ht w k ih => exact hp.elim
  | query i ps k ih => exact fun r ↦ ih r (hp r)

theorem NoGrind.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : p.NoGrind)
    (hf : ∀ a, (f a).NoGrind) : (p.bind f).NoGrind := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact hp.elim
  | commit ht w k ih => exact ih hp
  | query i ps k ih => exact fun r ↦ ih r (hp r)

theorem NoCommit.after {p q : VerifierProgram α} (hp : p.NoCommit) {l : List Ev}
    (h : p.after l = some q) : q.NoCommit := by
  induction l generalizing p with
  | nil => cases p <;> (cases h; exact hp)
  | cons e es ih =>
    cases p <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    all_goals first
      | exact ih (hp _) h
      | exact hp.elim
      | (refine ih ?_ h; exact hp)
      | (split_ifs at h; refine ih ?_ h; exact hp)

theorem NoGrind.after {p q : VerifierProgram α} (hp : p.NoGrind) {l : List Ev}
    (h : p.after l = some q) : q.NoGrind := by
  induction l generalizing p with
  | nil => cases p <;> (cases h; exact hp)
  | cons e es ih =>
    cases p <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    all_goals first
      | exact ih (hp _) h
      | exact hp.elim
      | (refine ih ?_ h; exact hp)
      | (split_ifs at h; refine ih ?_ h; exact hp)

/-- **The runs of a program that commits nothing have no commitment.** -/
theorem NoCommit.reach_commits {p : VerifierProgram α} (hp : p.NoCommit) {h₀ l : List Ev}
    (hl : p.Reach h₀ l) : commits l = [] := by
  induction hl with
  | nil => rfl
  | read x _ _ ih | sample x _ _ ih => simp [commits_app, ih, commits]
  | grind _ _ ih => simp [commits_app, ih, commits]
  | query _ _ _ ih => simp [commits_app, ih, commits]
  | commit word _ ha _ ih => exact ((hp.after ha) : False).elim

end VerifierProgram

end
end LeanVM.Protocol.Compile

end ScopeLvmCertSFrame

section ScopeLvmCertSNoGen
-- lvm6 A2: the generic part of `LvmCertSNo` (season 1's `P_S` group error `εS = 7·2^-131` and the commitment
-- count `CommitsN`), cut verbatim out of it so that the Keccak GKR caller specs (`LvmE2VGkrSpec`, `LvmE2VSpecTape`)
-- build without season 1's `P_S` (whose `LvmCertS` half is parked).


set_option autoImplicit false

namespace Lvm.ASM

open scoped NNReal ENNReal

/-- The per-group error of `P_S` (lvm2 JB-VQP, J1: the exact budget, JB-L §1): `7·2^-131 = 2^-128 − 2^-131`.
`C_main`'s Johnson query groups reach `2^-128.30`; the luck (`2^-132`) and the hash term (`2^-139`) fit the
margin `2^-131`. Every other group is at most `2^-129` (`pow129_le_εS`). -/
noncomputable abbrev εS : ℝ≥0∞ := 25 * (2 : ℝ≥0∞)⁻¹ ^ 133

theorem inv_pow_133_ne_top : (2 : ℝ≥0∞)⁻¹ ^ 133 ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)

theorem inv_pow_131_ne_top : (2 : ℝ≥0∞)⁻¹ ^ 131 ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)

theorem inv_pow_add2 (k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ k = (2 : ℝ≥0∞)⁻¹ ^ (k + 2) * 4 := by
  rw [pow_add, mul_assoc, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← mul_pow,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]

/-- Every group bounded by `2^-129` is within `εS`. -/
theorem pow129_le_εS : (2 : ℝ≥0∞)⁻¹ ^ 129 ≤ εS := by
  rw [inv_pow_add2 129, inv_pow_add2 131]
  show (2 : ℝ≥0∞)⁻¹ ^ 133 * 4 * 4 ≤ 25 * (2 : ℝ≥0∞)⁻¹ ^ 133
  rw [show (2 : ℝ≥0∞)⁻¹ ^ 133 * 4 * 4 = 16 * (2 : ℝ≥0∞)⁻¹ ^ 133 by ring]
  exact mul_le_mul' (by norm_num) le_rfl

/-- `2^-128 = 25·2^-133 + 7·2^-133`. -/
theorem inv_pow_128_eq : (2 : ℝ≥0∞)⁻¹ ^ 128 = 25 * (2 : ℝ≥0∞)⁻¹ ^ 133 + 7 * (2 : ℝ≥0∞)⁻¹ ^ 133 := by
  rw [inv_pow_add2 128, inv_pow_add2 130, inv_pow_add2 132, show 128 + 2 + 2 + 2 = 133 + 1 from rfl]
  rw [show (2 : ℝ≥0∞)⁻¹ ^ (133 + 1) * 4 * 4 * 4 = (2 : ℝ≥0∞)⁻¹ ^ (133 + 1) * 2 * 32 by ring,
    pow_succ, mul_assoc ((2 : ℝ≥0∞)⁻¹ ^ 133), ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  ring

/-- `x + 7·2^-133 ≤ 2^-128` gives `x ≤ εS`. -/
theorem le_εS_of_margin {x : ℝ≥0∞} (h : x + 7 * (2 : ℝ≥0∞)⁻¹ ^ 133 ≤ (2 : ℝ≥0∞)⁻¹ ^ 128) : x ≤ εS := by
  rw [inv_pow_128_eq] at h
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by norm_num) inv_pow_133_ne_top)).1 h

theorem εS_le_128 : εS ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := le_self_add.trans_eq inv_pow_128_eq.symm

end Lvm.ASM

namespace LeanVM.Protocol.Compile.VerifierProgram

variable {α β : Type}

/-- **Every completed run of `p` commits exactly `n` words.** -/
def CommitsN : VerifierProgram α → ℕ → Prop
  | .ret _, n => n = 0
  | .fail, _ => True
  | .read k, n => ∀ x, CommitsN (k x) n
  | .sample k, n => ∀ c, CommitsN (k c) n
  | .grind _ k, n => CommitsN k n
  | .commit _ _ _, 0 => False
  | .commit _ _ k, n + 1 => CommitsN k n
  | .query _ _ k, n => ∀ r, CommitsN (k r) n

theorem CommitsN.bind {p : VerifierProgram α} {f : α → VerifierProgram β} {m n : ℕ}
    (hp : p.CommitsN m) (hf : ∀ a, (f a).CommitsN n) : (p.bind f).CommitsN (m + n) := by
  induction p generalizing m with
  | ret a =>
    have hm : m = 0 := hp
    subst hm; rw [Nat.zero_add]; exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit ht w k ih =>
    cases m with
    | zero => exact hp.elim
    | succ m =>
      rw [show m + 1 + n = (m + n) + 1 by omega]
      exact ih hp
  | query i ps k ih => exact fun r ↦ ih r (hp r)

theorem CommitsN.bind' {p : VerifierProgram α} {f : α → VerifierProgram β} {m n k : ℕ}
    (hp : p.CommitsN m) (hf : ∀ a, (f a).CommitsN n) (hk : m + n = k) : (p.bind f).CommitsN k :=
  hk ▸ CommitsN.bind hp hf

theorem CommitsN.of_noCommit {p : VerifierProgram α} (hp : p.NoCommit) : p.CommitsN 0 := by
  induction p with
  | ret a => rfl
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit ht w k ih => exact (hp : False).elim
  | query i ps k ih => exact fun r ↦ ih r (hp r)

/-- **A completed run of `p` commits `n` words.** -/
theorem CommitsN.after_ret {p : VerifierProgram α} {n : ℕ} {l : List Ev} {a : α}
    (hp : p.CommitsN n) (h : p.after l = some (.ret a)) : (commits l).length = n := by
  induction l generalizing p n with
  | nil =>
    simp only [VerifierProgram.after, Option.some.injEq] at h
    subst h
    exact (hp : n = 0).symm
  | cons e es ih =>
    cases p <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    · exact ih (hp _) h
    · exact ih (hp _) h
    · split_ifs at h
      refine ih ?_ h; exact hp
    · split_ifs at h
      cases n with
      | zero => exact (hp : False).elim
      | succ n =>
        simp only [commits, List.length_cons, Nat.add_right_cancel_iff]
        refine ih ?_ h; exact hp
    · exact ih (hp _) h

end LeanVM.Protocol.Compile.VerifierProgram

end ScopeLvmCertSNoGen
