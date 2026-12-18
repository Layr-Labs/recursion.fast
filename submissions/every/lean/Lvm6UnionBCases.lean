-- New for H6 (L2, shape B): the knowledge certificate of a statement-dispatched scheme, by cases. A scheme whose
-- program and header check are `S`'s on statements outside a predicate `p` and another program's (with its own header
-- check) on `p`'s statements gets the knowledge certificate of both, with the larger of the two escape bounds and the
-- larger luck bound (P17F Stage 0 (a): a max, not a sum; the potential charges each node its own statement's group).
-- `KCert` reads a scheme only through `Stmt`, `P` and `ok`, so the certificate holds for every record update of the
-- other fields (`capOf`, `occ`, `rwX`, …) by definitional unfolding.
import LvmPotential

/-!
# `KCert` by cases

* **`ifS S p P₂ ok₂`**: `S` with `P x := if p x then P₂ x else S.P x` and the same dispatch for `ok`;
  **`altS S P₂ ok₂`**: `S` with `P := P₂`, `ok := ok₂`.
* **`certIf b c₁ c₂ : Cert (if b then P₂ else P₁)`**.
* **`kcertIf K₁ K₂ : KCert (ifS S p P₂ ok₂) R`** from `K₁ : KCert S R`, `K₂ : KCert (altS S P₂ ok₂) R`:
  `ε = max`, `εB = max`, `B`, `ext` by cases. **`kcertIf_ε`**, **`kcertIf_εB`**, **`kcertIf_ext`**,
  **`εFS_kcertIf_le`**: `εFS ≤ e + eB + badCount / 2^256` when both certificates' bounds are within `e`, `eB`.
-/

set_option autoImplicit false

namespace Lvm6.UB

open RecursionFast Lvm Lvm.FS LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

variable {R : Digest → Wit → Prop}

/-- **The dispatched scheme**: `S` off `p`, the program `P₂` with the header check `ok₂` on `p`. -/
def ifS (S : Scheme) (p : S.Stmt → Bool) (P₂ : S.Stmt → VerifierProgram Bool) (ok₂ : Digest → S.Stmt → Bool) :
    Scheme :=
  { S with P := fun x => if p x then P₂ x else S.P x, ok := fun c x => if p x then ok₂ c x else S.ok c x }

/-- **The other branch as a scheme**: `S` with the program `P₂` and the header check `ok₂`. -/
def altS (S : Scheme) (P₂ : S.Stmt → VerifierProgram Bool) (ok₂ : Digest → S.Stmt → Bool) : Scheme :=
  { S with P := P₂, ok := ok₂ }

/-- **A doom certificate by cases.** -/
def certIf {P₁ P₂ : VerifierProgram Bool} : (b : Bool) → Cert P₁ → Cert P₂ → Cert (if b then P₂ else P₁)
  | true, _, c₂ => c₂
  | false, c₁, _ => c₁

/-- **The knowledge certificate of the dispatched scheme**, by cases. -/
noncomputable def kcertIf {S : Scheme} {p : S.Stmt → Bool} {P₂ : S.Stmt → VerifierProgram Bool}
    {ok₂ : Digest → S.Stmt → Bool} (K₁ : KCert S R) (K₂ : KCert (altS S P₂ ok₂) R) : KCert (ifS S p P₂ ok₂) R where
  cert x := certIf (p x) (K₁.cert x) (K₂.cert x)
  ε := max K₁.ε K₂.ε
  cert_ε x h hr hb hd := by
    change (if p x then P₂ x else S.P x).Reachable h at hr
    change (certIf (p x) (K₁.cert x) (K₂.cert x)).D h at hd
    change (certIf (p x) (K₁.cert x) (K₂.cert x)).ε h ≤ ((max K₁.ε K₂.ε : ℝ≥0) : ℝ≥0∞)
    generalize p x = b at hr hd ⊢
    cases b
    · exact (K₁.cert_ε x h hr hb hd).trans (ENNReal.coe_le_coe.mpr (le_max_left _ _))
    · exact (K₂.cert_ε x h hr hb hd).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))
  ε_lt_one := max_lt K₁.ε_lt_one K₂.ε_lt_one
  B x h := if p x then K₂.B x h else K₁.B x h
  εB := max K₁.εB K₂.εB
  εB_lt_one := max_lt K₁.εB_lt_one K₂.εB_lt_one
  B_nil x := by
    show ¬ (if p x then K₂.B x [] else K₁.B x [])
    cases p x
    · exact K₁.B_nil x
    · exact K₂.B_nil x
  B_read {x h k} y hr ha hB := by
    change (if p x then P₂ x else S.P x).Reachable h at hr
    change (if p x then P₂ x else S.P x).after h = some (.read k) at ha
    change ¬ (if p x then K₂.B x h else K₁.B x h) at hB
    show ¬ (if p x then K₂.B x (h ++ [Ev.read y]) else K₁.B x (h ++ [Ev.read y]))
    generalize p x = b at hr ha hB ⊢
    cases b
    · exact K₁.B_read y hr ha hB
    · exact K₂.B_read y hr ha hB
  B_commit {x h ht w k} word hr ha hw hB := by
    change (if p x then P₂ x else S.P x).Reachable h at hr
    change (if p x then P₂ x else S.P x).after h = some (.commit ht w k) at ha
    change ¬ (if p x then K₂.B x h else K₁.B x h) at hB
    show ¬ (if p x then K₂.B x (h ++ [Ev.commit ht w word]) else K₁.B x (h ++ [Ev.commit ht w word]))
    generalize p x = b at hr ha hB ⊢
    cases b
    · exact K₁.B_commit word hr ha hw hB
    · exact K₂.B_commit word hr ha hw hB
  B_group {x h q} hr hb ha hq hB := by
    change (if p x then P₂ x else S.P x).Reachable h at hr
    change (if p x then P₂ x else S.P x).after h = some q at ha
    change ¬ (if p x then K₂.B x h else K₁.B x h) at hB
    show esc (fun h' => ¬ (if p x then K₂.B x h' else K₁.B x h')) h q ≤ ((max K₁.εB K₂.εB : ℝ≥0) : ℝ≥0∞)
    generalize p x = b at hr ha hB ⊢
    cases b
    · exact (K₁.B_group hr hb ha hq hB).trans (ENNReal.coe_le_coe.mpr (le_max_left _ _))
    · exact (K₂.B_group hr hb ha hq hB).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))
  ext c x h := if p x then K₂.ext c x h else K₁.ext c x h
  extract {c x h} hok hr ha hB hB' hD := by
    change (if p x then ok₂ c x else S.ok c x) = true at hok
    change (if p x then P₂ x else S.P x).Reachable h at hr
    change (if p x then P₂ x else S.P x).after h = some (.ret true) at ha
    change ¬ (if p x then K₂.B x h else K₁.B x h) at hB
    change ∀ h', h' <+: h → Boundary h' → ¬ (if p x then K₂.B x h' else K₁.B x h') at hB'
    change ∀ h', h' <+: h → Boundary h' → ¬ (certIf (p x) (K₁.cert x) (K₂.cert x)).D h' at hD
    show R c (if p x then K₂.ext c x h else K₁.ext c x h)
    generalize p x = b at hok hr ha hB hB' hD ⊢
    cases b
    · exact K₁.extract hok hr ha hB hB' hD
    · exact K₂.extract hok hr ha hB hB' hD

theorem kcertIf_ε {S : Scheme} {p : S.Stmt → Bool} {P₂ : S.Stmt → VerifierProgram Bool}
    {ok₂ : Digest → S.Stmt → Bool} (K₁ : KCert S R) (K₂ : KCert (altS S P₂ ok₂) R) :
    (kcertIf (p := p) K₁ K₂).ε = max K₁.ε K₂.ε := rfl

theorem kcertIf_εB {S : Scheme} {p : S.Stmt → Bool} {P₂ : S.Stmt → VerifierProgram Bool}
    {ok₂ : Digest → S.Stmt → Bool} (K₁ : KCert S R) (K₂ : KCert (altS S P₂ ok₂) R) :
    (kcertIf (p := p) K₁ K₂).εB = max K₁.εB K₂.εB := rfl

/-- **The extraction map by cases.** -/
theorem kcertIf_ext {S : Scheme} {p : S.Stmt → Bool} {P₂ : S.Stmt → VerifierProgram Bool}
    {ok₂ : Digest → S.Stmt → Bool} (K₁ : KCert S R) (K₂ : KCert (altS S P₂ ok₂) R) (c : Digest) (x : S.Stmt)
    (h : List Ev) : (kcertIf (p := p) K₁ K₂).ext c x h = if p x then K₂.ext c x h else K₁.ext c x h := rfl

/-- **The error of the certificate by cases is within the common bounds** (a max, not a sum). -/
theorem εFS_kcertIf_le {S : Scheme} {p : S.Stmt → Bool} {P₂ : S.Stmt → VerifierProgram Bool}
    {ok₂ : Digest → S.Stmt → Bool} (K₁ : KCert S R) (K₂ : KCert (altS S P₂ ok₂) R) {e eB : ℝ≥0}
    (h1 : K₁.ε ≤ e) (h2 : K₂.ε ≤ e) (h3 : K₁.εB ≤ eB) (h4 : K₂.εB ≤ eB) :
    Scheme.εFS (kcertIf (p := p) K₁ K₂) ≤ e + eB + (badCount : ℝ≥0) / 2 ^ 256 := by
  unfold Scheme.εFS
  rw [kcertIf_ε, kcertIf_εB]
  gcongr
  · exact max_le h1 h2
  · exact max_le h3 h4

end Lvm6.UB
