import Lvm6UnionBV
import LvmPotential
import LvmCompile
import Lvm6FormatP17B

section
-- Lvm6UnionBCongr
section
-- Lvm6UnionBCases
-- New for H6 (L2, shape B): the knowledge certificate of a statement-dispatched scheme, by cases. A scheme whose
-- program and header check are `S`'s on statements outside a predicate `p` and another program's (with its own header
-- check) on `p`'s statements gets the knowledge certificate of both, with the larger of the two escape bounds and the
-- larger luck bound (P17F Stage 0 (a): a max, not a sum; the potential charges each node its own statement's group).
-- `KCert` reads a scheme only through `Stmt`, `P` and `ok`, so the certificate holds for every record update of the
-- other fields (`capOf`, `occ`, `rwX`, …) by definitional unfolding.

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

end

section
-- Lvm6UnionCongr
-- New for P17F (LEAN stream, milestone 3 (b)): the compiled verifier and its replay depend on a scheme's cap
-- levels and occupied words only at the commitment shapes the program commits to. Two schemes with the same
-- decoders, challenges and read widths whose `capOf`/`occ` agree on those shapes run every such program alike.

/-!
# Scheme congruence at the committed shapes

* **`CommitsIn K p`**: every commitment `p` can make is at a shape `(ht, w)` with `K ht w`.
* **`Scheme.AgreeOn S S' K`**: `S`, `S'` have the same `decE`, `decK`, `chal`, `rw`, and the same `capOf`, `occ` on `K`.
* **`runW_congr`**, **`trun_congr`**: the compiled run and the replay on a log agree for such a program, from
  commitment records whose shapes are in `K`.
-/

set_option autoImplicit false

namespace Lvm.FS

open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof

/-- **Every commitment the program can make is at a shape in `K`.** -/
def CommitsIn (K : ℕ → ℕ → Prop) : VerifierProgram Bool → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, CommitsIn K (k x)
  | .sample k => ∀ c, CommitsIn K (k c)
  | .grind _ k => CommitsIn K k
  | .commit ht w k => K ht w ∧ CommitsIn K k
  | .query _ _ k => ∀ r, CommitsIn K (k r)

namespace Scheme

/-- **Two schemes agree at the shapes `K`.** -/
structure AgreeOn (S S' : Scheme) (K : ℕ → ℕ → Prop) : Prop where
  decE : S.decE = S'.decE
  decK : S.decK = S'.decK
  chal : S.chal = S'.chal
  rw : S.rw = S'.rw
  cap : ∀ ht w, K ht w → S.capOf ht w = S'.capOf ht w
  occ : ∀ ht w, K ht w → S.occ ht w = S'.occ ht w

variable {S S' : Scheme} {K : ℕ → ℕ → Prop}

theorem capI_congr (hA : AgreeOn S S' K) {ht w : ℕ} (hk : K ht w) (b : Bytes) :
    S.capI ht w b = S'.capI ht w b := by
  simp only [capI, capBytes, hA.cap ht w hk]

theorem capBytes_congr (hA : AgreeOn S S' K) {ht w : ℕ} (hk : K ht w) : S.capBytes ht w = S'.capBytes ht w := by
  simp only [capBytes, hA.cap ht w hk]

theorem lb_congr (hA : AgreeOn S S' K) {ci : CapI} (hk : K ci.ht ci.wd) : S.lb ci = S'.lb ci := by
  simp only [lb, hA.occ _ _ hk]

theorem padRow_congr (hA : AgreeOn S S' K) {ci : CapI} (hk : K ci.ht ci.wd) (b : Bytes) :
    S.padRow ci b = S'.padRow ci b := by
  simp only [padRow, hA.occ _ _ hk, hA.decK]

theorem openOne_congr (hA : AgreeOn S S' K) {ci : CapI} (hk : K ci.ht ci.wd) (p : ℕ) (body : Bytes) :
    S.openOne ci p body = S'.openOne ci p body := by
  simp only [openOne, lb_congr hA hk, padRow_congr hA hk]

theorem openAll_congr (hA : AgreeOn S S' K) {ci : CapI} (hk : K ci.ht ci.wd) :
    ∀ (ps : List ℕ) (body : Bytes), S.openAll ci ps body = S'.openAll ci ps body
  | [], _ => rfl
  | p :: ps, body => by
    simp only [openAll, openOne_congr hA hk, openAll_congr hA hk ps]

/-- **The compiled runs agree.** -/
theorem runW_congr (hA : AgreeOn S S' K) :
    ∀ (p : VerifierProgram Bool), CommitsIn K p → ∀ (n : ℕ) (st : Digest) (buf : Bytes) (caps : List CapI)
      (body : Bytes), (∀ ci ∈ caps, K ci.ht ci.wd) →
      S.runW n p st buf caps body = S'.runW n p st buf caps body
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .fail, _, _, _, _, _, _, _ => rfl
  | .grind _ _, _, _, _, _, _, _, _ => rfl
  | .read k, hp, n, st, buf, caps, body, hc => by
    simp only [runW, hA.rw, hA.decE]
    split
    · rfl
    · exact runW_congr hA _ (hp _) _ _ _ _ _ hc
  | .sample k, hp, n, st, buf, caps, body, hc => by
    simp only [runW, hA.chal]
    split
    · congr 1
      funext a
      exact runW_congr hA _ (hp _) _ _ _ _ _ hc
    · rfl
  | .commit ht w k, hp, n, st, buf, caps, body, hc => by
    simp only [runW, capBytes_congr hA hp.1, capI_congr hA hp.1]
    split
    · rfl
    · refine runW_congr hA _ hp.2 _ _ _ _ _ fun ci hci => ?_
      rcases List.mem_append.mp hci with h | h
      · exact hc ci h
      · rw [List.mem_singleton] at h
        subst h
        exact hp.1
  | .query i ps k, hp, n, st, buf, caps, body, hc => by
    simp only [runW]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hk : K ci.ht ci.wd := hc ci (List.mem_of_getElem? hci)
      simp only [openAll_congr hA hk]
      congr 1
      funext r
      rcases r with _ | ⟨rows, rest⟩
      · rfl
      · exact runW_congr hA _ (hp _) _ _ _ _ _ hc

theorem wordOf_congr (hA : AgreeOn S S' K) (L : Log) {ci : CapI} (hk : K ci.ht ci.wd) :
    S.wordOf L ci = S'.wordOf L ci := by
  funext p
  simp only [wordOf, padRow_congr hA hk]

/-- **The replays on a log agree.** -/
theorem trun_congr (hA : AgreeOn S S' K) (L : Log) :
    ∀ (p : VerifierProgram Bool), CommitsIn K p → ∀ (st : Digest) (buf : Bytes) (caps : List CapI)
      (body : Bytes) (h : List Ev), (∀ ci ∈ caps, K ci.ht ci.wd) →
      S.trun L p st buf caps body h = S'.trun L p st buf caps body h
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .fail, _, _, _, _, _, _, _ => rfl
  | .grind _ _, _, _, _, _, _, _, _ => rfl
  | .read k, hp, st, buf, caps, body, h, hc => by
    simp only [trun, hA.rw, hA.decE]
    split
    · rfl
    · exact trun_congr hA L _ (hp _) _ _ _ _ _ hc
  | .sample k, hp, st, buf, caps, body, h, hc => by
    simp only [trun, hA.chal]
    split
    · congr 1
      funext e
      exact trun_congr hA L _ (hp _) _ _ _ _ _ hc
    · rfl
  | .commit ht w k, hp, st, buf, caps, body, h, hc => by
    simp only [trun, capBytes_congr hA hp.1, capI_congr hA hp.1]
    split
    · rfl
    · rw [wordOf_congr hA L (ci := S'.capI ht w body) (by simpa [capI] using hp.1)]
      refine trun_congr hA L _ hp.2 _ _ _ _ _ fun ci hci => ?_
      rcases List.mem_append.mp hci with h | h
      · exact hc ci h
      · rw [List.mem_singleton] at h
        subst h
        simpa [capI] using hp.1
  | .query i ps k, hp, st, buf, caps, body, h, hc => by
    simp only [trun]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hk : K ci.ht ci.wd := hc ci (List.mem_of_getElem? hci)
      simp only [openAll_congr hA hk]
      congr 1
      funext r
      rcases r with _ | ⟨rows, rest⟩
      · rfl
      · exact trun_congr hA L _ (hp _) _ _ _ _ _ hc

end Scheme

end Lvm.FS

end

-- New for H6 (L2, shape B): the three-shape union scheme's congruences, generically. The union scheme `mk3 S₀ p P₂ ok₂
-- c₃ o₃ r₃` is the two-shape scheme `S₀` off the predicate `p` (shape B's version byte) and the shape-B program `P₂`
-- with its header check `ok₂` on it, with merged cap levels / occupied words `c₃`, `o₃` and read widths `r₃`. Off `p`
-- its compiled verifier and specification extractor are `S₀`'s, on `p` they are the shape-B scheme's `mkB S₀ P₂ ok₂ cB
-- oB rB`, whenever the fields agree at the shapes each statement's program commits to (`Lvm6UnionCongr`).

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

end

-- Two-shape union scheme of `P17` (fallback) and Shape B (`P17B`, `M = 22`) over unified 252-bit tag-0 `Lvm.FS.Scheme`:
-- `levs3`, `r3`, `scheme3`, `schemeBU`, `caps3_P17`, `caps3_P17B`, `agree3A`, `agree3B`, `V3_off`, `Ex3_off`,
-- `V3_on`, `Ex3_on`, `K0`, `K3`, `K3_ext_off`, `εFS_K3`.

/-!
# The two-shape union certificate (`P17` + Shape B)

* `capsAgree`, `capsAgree_mem`, `commitsIn_of_follows`.
* `levs3` (`P17.levs ++ levsB P17B`), `r3`, **`scheme3 Φ vk P₂ ok₂`**, **`schemeBU Φ vk P₂ ok₂`**.
* `caps3_P17`, `caps3_P17B`, `agree3A`, `agree3B`; **`V3_off`**, **`Ex3_off`**, **`V3_on`**, **`Ex3_on`**.
* **`K0`** (the deployed `P17` certificate into `Rel (accV (VScU3 VSB) vk)`), **`K3`**, **`K3_ext_off`**, **`K0_εB_eq`**.
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps
open Lvm6.X (pick6)
open scoped NNReal ENNReal

/-! ## Shape agreement helpers -/

/-- Every commitment shape in `ops` has the same `capOfL` and `occL` in `L` and `L'`. -/
def capsAgree (L L' : List V.Lev) (ops : List Op) : Bool :=
  ops.all fun o => match o with
    | .cap ht w => V.capOfL L ht w == V.capOfL L' ht w && V.occL L ht w == V.occL L' ht w
    | _ => true

theorem capsAgree_mem {L L' : List V.Lev} {ops : List Op} (h : capsAgree L L' ops = true) {ht w : ℕ}
    (hm : Op.cap ht w ∈ ops) : V.capOfL L ht w = V.capOfL L' ht w ∧ V.occL L ht w = V.occL L' ht w := by
  have ha := List.all_eq_true.mp h (.cap ht w) hm
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  exact ha

/-- A program following `ops` commits only at shapes appearing as `.cap` in `ops`. -/
theorem commitsIn_of_follows {K : ℕ → ℕ → Prop} :
    ∀ (p : VerifierProgram Bool) (ops : List Op), Follows p ops → (∀ ht w, Op.cap ht w ∈ ops → K ht w) →
      CommitsIn K p
  | .ret _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .grind _ _, _, h, _ => False.elim h
  | .read k, ops, h, hK => fun x => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      exact commitsIn_of_follows (k x) os (h.2 x) fun ht w hm => hK ht w (List.mem_cons_of_mem _ hm)
  | .sample k, ops, h, hK => fun c => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      exact commitsIn_of_follows (k c) os (h.2 c) fun ht w hm => hK ht w (List.mem_cons_of_mem _ hm)
  | .commit ht w k, ops, h, hK => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      have ho : o = Op.cap ht w := Option.some.inj h.1
      subst ho
      exact ⟨hK ht w List.mem_cons_self,
        commitsIn_of_follows k os h.2 fun a b hm => hK a b (List.mem_cons_of_mem _ hm)⟩
  | .query i ps k, ops, h, hK => fun r => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      exact commitsIn_of_follows (k r) os (h.2 r) fun ht w hm => hK ht w (List.mem_cons_of_mem _ hm)

/-! ## The two-shape union scheme -/

/-- The union's levels: `P17`'s, then Shape B's (`levsB P17B`; all 6 `(ht, wd)` keys are distinct). -/
def levs3 : List V.Lev := P17.levs ++ levsB P17B

/-- Read widths: `sched6B P17B`'s on version 3, `P17`'s (`none` -> base `rw`) otherwise. -/
def r3 (x : List UInt8) : Option (ℕ → ℕ) :=
  if isBH x then some (V.rwOf (sched6B P17B)) else none

/-- **The union scheme**: `schemeOf (prog6 Φ) P17 vk` off version 3, `P₂` with check `ok₂` on version 3. -/
def scheme3 (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    Scheme :=
  UB.mk3 (schemeOf (prog6 Φ) P17 vk) isBH P₂ ok₂ (V.capOfL levs3) (V.occL levs3) r3

/-- **Shape B's scheme in `P17`'s statement format**: `levsB P17B`'s caps and occupied words, `sched6B P17B`'s widths. -/
def schemeBU (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    Scheme :=
  UB.mkB (schemeOf (prog6 Φ) P17 vk) P₂ ok₂ (V.capOfL (levsB P17B)) (V.occL (levsB P17B))
    (fun _ => some (V.rwOf (sched6B P17B)))

theorem caps3_P17 : capsAgree levs3 P17.levs (opsOf P17.levs (sched6 P17)) = true := by
  unfold levs3; rw [opsOf_P17]; decide +kernel

theorem caps3_P17B : capsAgree levs3 (levsB P17B) (opsOf (levsB P17B) (sched6B P17B)) = true := by
  unfold levs3; decide +kernel

section Agree

variable (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-- **Off version 3, `scheme3` agrees with `schemeOf (prog6 Φ) P17 vk`** at `P17`'s committed shapes. -/
theorem agree3A (x : List UInt8) (hb : isBH x = false) :
    Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeOf (prog6 Φ) P17 vk).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf P17.levs (sched6 P17)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3 Φ vk P₂ ok₂).rwAt x = (schemeOf (prog6 Φ) P17 vk).rwAt x
    unfold Scheme.rwAt
    show (match r3 x with | none => _ | some r => fun n => max 1 (r n)) = _
    rw [r3, hb]
    rfl
  cap ht w hm := (capsAgree_mem caps3_P17 hm).1
  occ ht w hm := (capsAgree_mem caps3_P17 hm).2

/-- **On version 3, `scheme3` agrees with `schemeBU`** at `levsB P17B`'s committed shapes. -/
theorem agree3B (x : List UInt8) (hb : isBH x = true) :
    Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3 Φ vk P₂ ok₂).rwAt x = (schemeBU Φ vk P₂ ok₂).rwAt x
    unfold Scheme.rwAt
    show (match r3 x with | none => _ | some r => fun n => max 1 (r n)) = _
    rw [r3, hb]
    rfl
  cap ht w hm := (capsAgree_mem caps3_P17B hm).1
  occ ht w hm := (capsAgree_mem caps3_P17B hm).2

end Agree

/-! ## Congruences -/

theorem hdr6_some {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    x = π.data.toList.take 824 := by
  unfold V.hdr6 at e
  split at e
  · exact (Prod.mk.inj (Option.some.inj e)).1.symm
  · cases e

theorem isBH_of_hdr {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    isBH x = isB π := by
  rw [hdr6_some e, isBH_take π 824 (by norm_num)]

theorem agreeOff (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (π : Proof) (hb : isB π = false) :
    ∀ x body, (schemeOf (prog6 Φ) P17 vk).hdr π = some (x, body) → isBH x = false ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K ((schemeOf (prog6 Φ) P17 vk).P x) ∧
        Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeOf (prog6 Φ) P17 vk).atS x) K := by
  intro x body e
  have hxb : isBH x = false := by rw [isBH_of_hdr e]; exact hb
  exact ⟨hxb, _, commitsIn_of_follows _ _ (prog6_sched Φ hF17 vk x) fun _ _ h => h, agree3A Φ vk P₂ ok₂ x hxb⟩

/-- **Off version 3, `scheme3`'s compiled verifier is `P17`'s.** -/
theorem V3_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (c : Digest) (π : Proof) (hb : isB π = false) :
    (scheme3 Φ vk P₂ ok₂).V c π = (schemeOf (prog6 Φ) P17 vk).V c π :=
  UB.V_mk3_off c π (agreeOff Φ hF17 vk P₂ ok₂ π hb)

/-- **Off version 3, `scheme3`'s specification extractor is `P17`'s.** -/
theorem Ex3_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest)
    (π : Proof) (L : Log) (hb : isB π = false) :
    (scheme3 Φ vk P₂ ok₂).Ex ext c π L = (schemeOf (prog6 Φ) P17 vk).Ex ext c π L :=
  UB.Ex_mk3_off (S₀ := schemeOf (prog6 Φ) P17 vk) (p := isBH) (P₂ := P₂) (ok₂ := ok₂)
    (c₃ := V.capOfL levs3) (o₃ := V.occL levs3) (r₃ := r3) ext c π L (agreeOff Φ hF17 vk P₂ ok₂ π hb)

theorem agreeOn (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (hFB : ∀ x, isBH x = true → CommitsIn
      (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x)) (π : Proof) (hb : isB π = true) :
    ∀ x body, (schemeOf (prog6 Φ) P17 vk).hdr π = some (x, body) → isBH x = true ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K (P₂ x) ∧ Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x) K := by
  intro x body e
  have hxb : isBH x = true := by rw [isBH_of_hdr e]; exact hb
  exact ⟨hxb, _, hFB x hxb, agree3B Φ vk P₂ ok₂ x hxb⟩

/-- **On version 3, `scheme3`'s compiled verifier is shape B's.** -/
theorem V3_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    (c : Digest) (π : Proof) (hb : isB π = true) :
    (scheme3 Φ vk P₂ ok₂).V c π = (schemeBU Φ vk P₂ ok₂).V c π :=
  UB.V_mk3_on c π (agreeOn Φ vk P₂ ok₂ hFB π hb)

/-- **On version 3, `scheme3`'s specification extractor is shape B's.** -/
theorem Ex3_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log) (hb : isB π = true) :
    (scheme3 Φ vk P₂ ok₂).Ex ext c π L = (schemeBU Φ vk P₂ ok₂).Ex ext c π L :=
  UB.Ex_mk3_on (S₀ := schemeOf (prog6 Φ) P17 vk) (p := isBH) (P₂ := P₂) (ok₂ := ok₂)
    (c₃ := V.capOfL levs3) (o₃ := V.occL levs3) (r₃ := r3) (cB := V.capOfL (levsB P17B))
    (oB := V.occL (levsB P17B)) (rB := fun _ => some (V.rwOf (sched6B P17B)))
    ext c π L (agreeOn Φ vk P₂ ok₂ hFB π hb)

/-! ## The deployed `P17` knowledge certificate into `Rel (accV (VScU3 VSB) vk)` -/

section Snd

variable (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (P₂ : List UInt8 → VerifierProgram Bool)
  (ok₂ : Digest → List UInt8 → Bool)

/-- `node6V` at `V.Φ6 V.base6 hB` for `fallbackVS`. -/
theorem node6V_base6_Φ6 :
    Stmt.node6V (fun _ => fallbackVS (V.Φ6 V.base6 hB)) (Node.Asm.rest6 V.base6 hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS :=
  Stmt.node6V_of_eq (V.fallbackVS_Φ6 V.base6 hB) (Node.Asm.node6V_base6_fallback hB)

/-- **The deployed `P17` certificate into the final relation**, on `schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk`. -/
noncomputable def K0 (vk : Digest) :
    KCert (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk) (Rel (accV (VScU3 VSB) vk)) :=
  kcertMono
    (kcertAsmG (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk
      (Xe6 V.base6 hB (node6V_base6_Φ6 hB) vk))
    (fun c w h => Rel_mono3 VSB vk c w (by rwa [VSc6_on hB]))

theorem K0_ε_eq (vk : Digest) : (K0 hB VSB vk).ε = 0 := rfl
theorem K0_εB_eq (vk : Digest) : (K0 hB VSB vk).εB = εI6 + 0 := rfl
theorem K0_ext (vk : Digest) : (K0 hB VSB vk).ext = ExtSpec6F (Whir.I6 P17) := rfl

/-- **The final knowledge certificate**: `P17` off version 3, `KB` on version 3. -/
noncomputable def K3 (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk))) :
    KCert (scheme3 (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)) :=
  UB.kcert3 (K0 hB VSB vk) KB

/-- The final extraction map off version 3 is `P17`'s `ExtSpec6F`. -/
theorem K3_ext_off (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (c : Digest) (x : List UInt8) (h : List Ev) (hx : isBH x = false) :
    (K3 hB VSB P₂ ok₂ vk KB).ext c x h = ExtSpec6F (Whir.I6 P17) c x h := by
  have e := UB.kcert3_ext (S₀ := schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk) (p := isBH) (P₂ := P₂) (ok₂ := ok₂)
    (c₃ := V.capOfL levs3) (o₃ := V.occL levs3) (r₃ := r3) (cB := V.capOfL (levsB P17B))
    (oB := V.occL (levsB P17B)) (rB := fun _ => some (V.rwOf (sched6B P17B))) (K0 hB VSB vk) KB c x h
  simp only [hx, Bool.false_eq_true, ↓reduceIte] at e
  exact e

/-- **On an available log of the final certificate, a non-version-3 `P17` replay satisfies `G6`.** -/
theorem g6_of_avail3 (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev} (hb : isB π = false)
    (hμ : Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1)
    (hacc : ((scheme3 (V.Φ6 V.base6 hB) vk P₂ ok₂).V c π).runLog L = some true)
    (hE : (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    X.G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) x h := by
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ := Scheme.final_good _ L c π hμ hacc
  have hE3 := (Ex3_off (V.Φ6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk P₂ ok₂
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = false := by
    rw [(X.Ex_hdr hE).1]
    change isBH (π.data.toList.take 824) = false
    rw [isBH_take π 824 (by norm_num)]
    exact hb
  change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).P x)).Reachable h at hr
  change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).P x)).after h = some (.ret true) at ha
  change ¬ (if isBH x = true then KB.B x h else (K0 hB VSB vk).B x h) at hBd
  rw [hxb] at hr ha hBd
  simp only [Bool.false_eq_true, ↓reduceIte] at hr ha hBd
  have hD : (SI6G (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) P17 vk x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  exact (SI6G (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) P17 vk x).post
    (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

end Snd

end Lvm6.Cert
