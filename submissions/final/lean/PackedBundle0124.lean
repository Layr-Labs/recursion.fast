import LvmCompileCert
import LvmFrontMech

section ScopeLvmPotential
-- WP-5 (FS). New for lvm (BLUEPRINT §7.3): the potential of the compiled verifier and its `step`
-- law. The shape (`1` on a bad log, else a sum over the forest's frontier) follows FR's `muG`
-- (`FRSoundnessDefs`); the per-node charge is leanVM's `esc` of the node's open group.

/-!
# The potential

For a knowledge certificate `K` and a node `I` (its group started at `I.st.hb`), the **group
term** is the escape probability of the open group from the node, for doom (charged when the group
started in doom) and for luck (charged when it started not lucky):

`gterm I = [D hb]·esc_D(h, p) + [¬B hb]·esc_{¬B}(h, p)`.

A node **leaves the frontier** when it continues its group (`Cont`: openings reach a challenge)
and its continuation, the query of its own answer, has been asked: its charge has passed to the
child. **`μ L = 1`** on a bad log, else **`S L = Σ_j term L j`**, the charge of each node.

**`mu_step`** (the `step` law at `ε + εB + badCount/2^256`): a fresh query is
* the continuation of a frontier node: its charge `g` moves to the child, whose average over the
  answer is `g` (a martingale: `esc` at a challenge is the average, `chal_sum`);
* a seed or a child with a message: a new group starts at a boundary, average at most `ε + εB`
  (`Cert.group`, `B_group`);
* anything else: no change;
and at most `badCount` answers make the log bad (charge `1`).
-/

namespace Lvm.FS

open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal

namespace Scheme

variable {S : Scheme} {R : Digest → Wit → Prop}

/-! ## Programs after histories -/

theorem after_append {α : Type} (p : VerifierProgram α) (h l : List Ev) :
    p.after (h ++ l) = (p.after h).bind fun p' => p'.after l := by
  induction h generalizing p with
  | nil => simp [VerifierProgram.after]
  | cons e h ih =>
    cases p <;> cases e <;> simp only [List.cons_append, VerifierProgram.after, ih,
      Option.bind_none] <;> split_ifs <;> simp

theorem after_nil {α : Type} (p : VerifierProgram α) : p.after [] = some p := by
  cases p <;> rfl

theorem after_snoc {P p : VerifierProgram Bool} {h : List Ev} (hp : P.after h = some p) (e : Ev) :
    P.after (h ++ [e]) = p.after [e] := by
  rw [after_append, hp, Option.bind_some]

theorem boundary_snoc_read (h : List Ev) (x : E) : Boundary (h ++ [Ev.read x]) := by
  cases h with
  | nil => simp [Boundary]
  | cons a t =>
    unfold Boundary
    simp only [List.cons_append]
    rw [← List.cons_append, List.getLast?_concat]
    trivial

theorem boundary_snoc_commit (h : List Ev) (ht w : ℕ) (word : Word) :
    Boundary (h ++ [Ev.commit ht w word]) := by
  cases h with
  | nil => simp [Boundary]
  | cons a t =>
    unfold Boundary
    simp only [List.cons_append]
    rw [← List.cons_append, List.getLast?_concat]
    trivial

/-! ## Group bounds -/

theorem card_E_nnreal : (Fintype.card E : ℝ≥0) = 2 ^ 192 := by
  rw [BF64.card_ext3]; norm_num

/-! ## The laws -/

end Scheme

end Lvm.FS

end ScopeLvmPotential

section ScopeLvmInvCert
-- New for lvm2 (J2C, J2′ at G0): a knowledge certificate from an invariant (J2C-DES §0, D3 "INV": no doom,
-- luck = "the invariant broke, or the extractor's luck"). J2C-DES's Lean probe,
-- as is.

-- (GOLF2 import pruning: dropped LvmSpecRulesCert: unused by this module.)

-- (GOLF2: 1 declarations that `certified` does not use moved verbatim to `LvmInvCertOff`, outside its import closure.)

set_option autoImplicit false
open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast VerifierProgram
open scoped NNReal ENNReal

namespace LeanVM.Protocol.Compile

namespace Spec
variable {P : VerifierProgram Bool} {Post : Bool → List Ev → Prop} {εmax L : ENNReal}

/-- `Spec.esc_le` for any postcondition, from the empty history. -/
theorem esc_le_inv (S : Spec P (fun h ↦ h = []) Post εmax L 0) :
    ∀ (q : VerifierProgram Bool) {l : List Ev}, P.Reachable l → P.after l = some q →
      esc (S.D []) l q ≤ S.V [] l
  | .ret true, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.retEnd (reach_nil_iff.2 hl) ha hD
  | .ret false, l, _, _ => by simp [esc]
  | .fail, l, _, _ => by simp [esc]
  | .read k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .grind b k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .commit ht w k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .sample k, l, hl, ha => by
    simp only [esc]
    calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, esc (S.D []) (l ++ [Ev.sample c]) (k c)
        ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V [] (l ++ [Ev.sample c]) := by
          gcongr with c
          exact esc_le_inv S (k c) (.sample c hl ha) (by rw [after_snoc _ ha]; simp [after])
      _ ≤ S.V [] l := S.sample (reach_nil_iff.2 hl) ha
  | .query i ps k, l, hl, ha => by
    simp only [esc]
    split
    · rename_i rows hans
      exact (esc_le_inv S (k rows) (.query hl ha hans) (by rw [after_snoc _ ha]; simp [after])).trans
        (S.query (reach_nil_iff.2 hl) ha (by simpa using hans))
    · exact zero_le

/-- The invariant's group bound. -/
theorem inv_group (S : Spec P (fun h ↦ h = []) Post εmax L 0) (hL : L ≤ εmax)
    (hng : ∀ h, P.Reachable h → grindBits h = 0) {h : List Ev} {p : VerifierProgram Bool}
    (hr : P.Reachable h) (hb : Boundary h) (ha : P.after h = some p) (hD : S.D [] h) :
    esc (S.D []) h p ≤ εmax := by
  refine (esc_le_inv S p hr ha).trans ?_
  rcases eq_or_ne h [] with rfl | hne
  · exact (S.start_V [] rfl).trans hL
  · have := S.bound (reach_nil_iff.2 hr) hne ((endsMove_iff_boundary hne).2 hb) hD
    rwa [hng h hr, pow_zero, one_mul] at this

end Spec

end LeanVM.Protocol.Compile

namespace Lvm.FS

end Lvm.FS

end ScopeLvmInvCert
