-- New for H6 (L2, shape B): the three-shape union scheme's congruences, generically. The union scheme `mk3 S₀ p P₂ ok₂
-- c₃ o₃ r₃` is the two-shape scheme `S₀` off the predicate `p` (shape B's version byte) and the shape-B program `P₂`
-- with its header check `ok₂` on it, with merged cap levels / occupied words `c₃`, `o₃` and read widths `r₃`. Off `p`
-- its compiled verifier and specification extractor are `S₀`'s, on `p` they are the shape-B scheme's `mkB S₀ P₂ ok₂ cB
-- oB rB`, whenever the fields agree at the shapes each statement's program commits to (`Lvm6UnionCongr`).
import Lvm6UnionBCases
import Lvm6UnionCongr

/-!
# The three-shape union scheme, generically

* **`mk3 S₀ p P₂ ok₂ c₃ o₃ r₃`** `= { ifS S₀ p P₂ ok₂ with capOf := c₃, occ := o₃, rwX := r₃ }`;
  **`mkB S₀ P₂ ok₂ cB oB rB`** `= { altS S₀ P₂ ok₂ with capOf := cB, occ := oB, rwX := rB }`.
* **`V_mk3_off`**, **`Ex_mk3_off`**: on a proof whose header statement is off `p`, `mk3`'s `V` / `Ex` are `S₀`'s.
* **`V_mk3_on`**, **`Ex_mk3_on`**: on `p`, they are `mkB`'s.
* **`kcert3`**: `KCert (mk3 …) R` from `KCert S₀ R` and `KCert (mkB …) R` (by cases, `kcertIf`); `εFS_kcert3_le`.
-/

set_option autoImplicit false

namespace Lvm6.UB

open RecursionFast Lvm Lvm.FS LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

variable {R : Digest → Wit → Prop}

/-- **The three-shape union scheme** over the two-shape scheme `S₀`. -/
def mk3 (S₀ : Scheme) (p : S₀.Stmt → Bool) (P₂ : S₀.Stmt → VerifierProgram Bool) (ok₂ : Digest → S₀.Stmt → Bool)
    (c₃ o₃ : ℕ → ℕ → ℕ) (r₃ : S₀.Stmt → Option (ℕ → ℕ)) : Scheme :=
  { ifS S₀ p P₂ ok₂ with capOf := c₃, occ := o₃, rwX := r₃ }

/-- **The shape-B scheme** over `S₀`'s statement format. -/
def mkB (S₀ : Scheme) (P₂ : S₀.Stmt → VerifierProgram Bool) (ok₂ : Digest → S₀.Stmt → Bool)
    (cB oB : ℕ → ℕ → ℕ) (rB : S₀.Stmt → Option (ℕ → ℕ)) : Scheme :=
  { altS S₀ P₂ ok₂ with capOf := cB, occ := oB, rwX := rB }

/-- `KCert` reads a scheme only through `Stmt`, `P`, `ok`: the shape-B certificate is one of `altS`. -/
def kcertOfB {S₀ : Scheme} {P₂ : S₀.Stmt → VerifierProgram Bool} {ok₂ : Digest → S₀.Stmt → Bool}
    {cB oB : ℕ → ℕ → ℕ} {rB : S₀.Stmt → Option (ℕ → ℕ)} (KB : KCert (mkB S₀ P₂ ok₂ cB oB rB) R) :
    KCert (altS S₀ P₂ ok₂) R :=
  ⟨KB.cert, KB.ε, KB.cert_ε, KB.ε_lt_one, KB.B, KB.εB, KB.εB_lt_one, KB.B_nil, KB.B_read, KB.B_commit, KB.B_group,
    KB.ext, KB.extract⟩

/-- `KCert` of the dispatched scheme is one of every record update of its other fields. -/
def kcertTo3 {S₀ : Scheme} {p : S₀.Stmt → Bool} {P₂ : S₀.Stmt → VerifierProgram Bool}
    {ok₂ : Digest → S₀.Stmt → Bool} {c₃ o₃ : ℕ → ℕ → ℕ} {r₃ : S₀.Stmt → Option (ℕ → ℕ)}
    (K : KCert (ifS S₀ p P₂ ok₂) R) : KCert (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) R :=
  ⟨K.cert, K.ε, K.cert_ε, K.ε_lt_one, K.B, K.εB, K.εB_lt_one, K.B_nil, K.B_read, K.B_commit, K.B_group,
    K.ext, K.extract⟩

/-- **The knowledge certificate of the three-shape scheme**, by cases. -/
noncomputable def kcert3 {S₀ : Scheme} {p : S₀.Stmt → Bool} {P₂ : S₀.Stmt → VerifierProgram Bool}
    {ok₂ : Digest → S₀.Stmt → Bool} {c₃ o₃ cB oB : ℕ → ℕ → ℕ} {r₃ rB : S₀.Stmt → Option (ℕ → ℕ)}
    (K₀ : KCert S₀ R) (KB : KCert (mkB S₀ P₂ ok₂ cB oB rB) R) : KCert (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) R :=
  kcertTo3 (kcertIf (p := p) K₀ (kcertOfB KB))

theorem kcert3_ext {S₀ : Scheme} {p : S₀.Stmt → Bool} {P₂ : S₀.Stmt → VerifierProgram Bool}
    {ok₂ : Digest → S₀.Stmt → Bool} {c₃ o₃ cB oB : ℕ → ℕ → ℕ} {r₃ rB : S₀.Stmt → Option (ℕ → ℕ)}
    (K₀ : KCert S₀ R) (KB : KCert (mkB S₀ P₂ ok₂ cB oB rB) R) (c : Digest) (x : S₀.Stmt) (h : List Ev) :
    (kcert3 (p := p) (c₃ := c₃) (o₃ := o₃) (r₃ := r₃) K₀ KB).ext c x h =
      if p x then KB.ext c x h else K₀.ext c x h := rfl

theorem εFS_kcert3_le {S₀ : Scheme} {p : S₀.Stmt → Bool} {P₂ : S₀.Stmt → VerifierProgram Bool}
    {ok₂ : Digest → S₀.Stmt → Bool} {c₃ o₃ cB oB : ℕ → ℕ → ℕ} {r₃ rB : S₀.Stmt → Option (ℕ → ℕ)}
    (K₀ : KCert S₀ R) (KB : KCert (mkB S₀ P₂ ok₂ cB oB rB) R) {e eB : ℝ≥0}
    (h1 : K₀.ε ≤ e) (h2 : KB.ε ≤ e) (h3 : K₀.εB ≤ eB) (h4 : KB.εB ≤ eB) :
    Scheme.εFS (kcert3 (p := p) (c₃ := c₃) (o₃ := o₃) (r₃ := r₃) K₀ KB) ≤ e + eB + (badCount : ℝ≥0) / 2 ^ 256 :=
  εFS_kcertIf_le (p := p) K₀ (kcertOfB KB) h1 h2 h3 h4

/-! ## Congruence off `p` and on `p` -/

section Congr

variable {S₀ : Scheme} {p : S₀.Stmt → Bool} {P₂ : S₀.Stmt → VerifierProgram Bool} {ok₂ : Digest → S₀.Stmt → Bool}
  {c₃ o₃ cB oB : ℕ → ℕ → ℕ} {r₃ rB : S₀.Stmt → Option (ℕ → ℕ)}

theorem V_some (S : Scheme) {π : Proof} {x : S.Stmt} {body : Bytes} (h : S.hdr π = some (x, body)) (c : Digest) :
    S.V c π = if S.preOk c x then
      OProg.query (toQ S.q0) fun a₀ => OProg.query (S.seedQ a₀ x) fun st => (S.atS x).runW 0 (S.P x) st [] [] body
      else OProg.ret false := by
  unfold Scheme.V; rw [h]

theorem V_none (S : Scheme) {π : Proof} (h : S.hdr π = none) (c : Digest) : S.V c π = OProg.ret false := by
  unfold Scheme.V; rw [h]

theorem Ex_some (S : Scheme) {W' : Type} (ext : Digest → S.Stmt → List Ev → W') {π : Proof} {x : S.Stmt}
    {body : Bytes} (h : S.hdr π = some (x, body)) (c : Digest) (L : Log) : S.Ex ext c π L = if S.preOk c x then
      (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
      (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
      ((S.atS x).trun L (S.P x) e₁.2 [] [] body []).bind fun r => if r.1 then some (ext c x r.2) else none
      else none := by
  unfold Scheme.Ex; rw [h]

theorem Ex_none (S : Scheme) {W' : Type} (ext : Digest → S.Stmt → List Ev → W') {π : Proof}
    (h : S.hdr π = none) (c : Digest) (L : Log) : S.Ex ext c π L = none := by
  unfold Scheme.Ex; rw [h]

/-- **Off `p`, the three-shape scheme's compiled verifier is `S₀`'s**, when at the header's statement the merged
fields agree with `S₀`'s at the shapes `S₀`'s program commits to. -/
theorem V_mk3_off (c : Digest) (π : Proof)
    (hA : ∀ x body, S₀.hdr π = some (x, body) → p x = false ∧ ∃ K : ℕ → ℕ → Prop, CommitsIn K (S₀.P x) ∧
      Scheme.AgreeOn ((mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).atS x) (S₀.atS x) K) :
    (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).V c π = S₀.V c π := by
  rcases e : S₀.hdr π with _ | ⟨x, body⟩
  · exact (V_none (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) (π := π) e c).trans (V_none S₀ e c).symm
  · obtain ⟨hpx, K, hK, hAg⟩ := hA x body e
    rw [V_some (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) (π := π) (x := x) e, V_some S₀ e]
    have hpre : (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).preOk c x = S₀.preOk c x := by
      simp only [Scheme.preOk]
      show ((if p x = true then _ else _) && _) = _
      rw [hpx]; try rfl
    have hP : (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).P x = S₀.P x := by
      show (if p x = true then _ else _) = _
      rw [hpx]; try rfl
    rw [hpre, hP]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact Scheme.runW_congr hAg _ hK 0 st [] [] body (by simp)
    · rfl

/-- **Off `p`, the three-shape scheme's specification extractor is `S₀`'s.** -/
theorem Ex_mk3_off {W' : Type} (ext : Digest → S₀.Stmt → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hA : ∀ x body, S₀.hdr π = some (x, body) → p x = false ∧ ∃ K : ℕ → ℕ → Prop, CommitsIn K (S₀.P x) ∧
      Scheme.AgreeOn ((mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).atS x) (S₀.atS x) K) :
    (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).Ex ext c π L = S₀.Ex ext c π L := by
  rcases e : S₀.hdr π with _ | ⟨x, body⟩
  · exact (Ex_none (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) ext (π := π) e c L).trans (Ex_none S₀ ext e c L).symm
  · obtain ⟨hpx, K, hK, hAg⟩ := hA x body e
    rw [Ex_some (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) ext (π := π) (x := x) e, Ex_some S₀ ext e]
    have hpre : (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).preOk c x = S₀.preOk c x := by
      simp only [Scheme.preOk]
      show ((if p x = true then _ else _) && _) = _
      rw [hpx]; try rfl
    have hP : (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).P x = S₀.P x := by
      show (if p x = true then _ else _) = _
      rw [hpx]; try rfl
    rw [hpre, hP]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [Scheme.trun_congr hAg L _ hK e₁.2 [] [] body [] (by simp)]
      try rfl
    · rfl

/-- **On `p`, the three-shape scheme's compiled verifier is the shape-B scheme's.** -/
theorem V_mk3_on (c : Digest) (π : Proof)
    (hA : ∀ x body, S₀.hdr π = some (x, body) → p x = true ∧ ∃ K : ℕ → ℕ → Prop, CommitsIn K (P₂ x) ∧
      Scheme.AgreeOn ((mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).atS x) ((mkB S₀ P₂ ok₂ cB oB rB).atS x) K) :
    (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).V c π = (mkB S₀ P₂ ok₂ cB oB rB).V c π := by
  rcases e : S₀.hdr π with _ | ⟨x, body⟩
  · exact (V_none (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) (π := π) e c).trans
      (V_none (mkB S₀ P₂ ok₂ cB oB rB) (π := π) e c).symm
  · obtain ⟨hpx, K, hK, hAg⟩ := hA x body e
    rw [V_some (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) (π := π) (x := x) e, V_some (mkB S₀ P₂ ok₂ cB oB rB) (π := π) (x := x) e]
    have hpre : (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).preOk c x = (mkB S₀ P₂ ok₂ cB oB rB).preOk c x := by
      simp only [Scheme.preOk]
      show ((if p x = true then _ else _) && _) = _
      rw [hpx]; try rfl
    have hP : (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).P x = P₂ x := by
      show (if p x = true then _ else _) = _
      rw [hpx]; try rfl
    rw [hpre, hP]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact Scheme.runW_congr hAg _ hK 0 st [] [] body (by simp)
    · rfl

/-- **On `p`, the three-shape scheme's specification extractor is the shape-B scheme's.** -/
theorem Ex_mk3_on {W' : Type} (ext : Digest → S₀.Stmt → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hA : ∀ x body, S₀.hdr π = some (x, body) → p x = true ∧ ∃ K : ℕ → ℕ → Prop, CommitsIn K (P₂ x) ∧
      Scheme.AgreeOn ((mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).atS x) ((mkB S₀ P₂ ok₂ cB oB rB).atS x) K) :
    (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).Ex ext c π L = (mkB S₀ P₂ ok₂ cB oB rB).Ex ext c π L := by
  rcases e : S₀.hdr π with _ | ⟨x, body⟩
  · exact (Ex_none (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) ext (π := π) e c L).trans
      (Ex_none (mkB S₀ P₂ ok₂ cB oB rB) ext (π := π) e c L).symm
  · obtain ⟨hpx, K, hK, hAg⟩ := hA x body e
    rw [Ex_some (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) ext (π := π) (x := x) e,
      Ex_some (mkB S₀ P₂ ok₂ cB oB rB) ext (π := π) (x := x) e]
    have hpre : (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).preOk c x = (mkB S₀ P₂ ok₂ cB oB rB).preOk c x := by
      simp only [Scheme.preOk]
      show ((if p x = true then _ else _) && _) = _
      rw [hpx]; try rfl
    have hP : (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).P x = P₂ x := by
      show (if p x = true then _ else _) = _
      rw [hpx]; try rfl
    rw [hpre, hP]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [Scheme.trun_congr hAg L _ hK e₁.2 [] [] body [] (by simp)]
      try rfl
    · rfl

end Congr

end Lvm6.UB
