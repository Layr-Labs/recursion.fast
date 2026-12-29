import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/SumcheckRound.lean` (formal rev 40f877dc) as `LvmSumcheckRound` for lvm (WP-2).
/-
  LeanVM.Protocol.ToArkLib.SumcheckRound
  One round of a sumcheck as a component: the prover sends the coefficients of a univariate
  polynomial, the verifier checks its weighted sum over a domain against the running claim,
  draws a challenge and carries the polynomial's value there as the next claim. Generic over
  the family of claims it reduces, with the rounds of a whole sumcheck composed from it.
  Candidate for ArkLib.
-/


/-! lvm (WP-2): the ArkLib-typed components of the source (`sendPoly`, `drawChallenge`, `round`,
`rounds` and their `…Complete`/`…Security`, built on `ToArkLib.Typed.*`, outside lvm's imports)
are cut. Kept: the messages, families, relations, the verifier's check and next statement, the
honest step `drawChallenge_honest`, and the round's soundness count `card_badChallenge_le`, with
the bad-challenge predicate of `Typed.SampleChallenge` copied here (`badChallenge`). CompPoly's
`CPolynomial` (`ofCPolynomial`) is restated on Mathlib's `Polynomial` (`ofPolynomial`). -/
/-!
# A sumcheck round
A sumcheck reduces a claim about a sum over the cube to a claim about one point, one variable at
a time. After `j` rounds the statement is the public data, the `j` challenges drawn so far and
the running claim (`Stmt`); a `Family` says what the claim should be at every stage (`claim`),
which polynomial the honest prover sends (`poly`), the weighted domain the verifier sums the
polynomial over (`weight`), and a side condition on the context and the challenges (`inv`), which
a protocol uses to carry facts the round does not touch. Two domains give the two usual rounds:
* *plain*: the points `0, 1` with unit weights; the message is the round polynomial itself;
* *normalized* (`normalizedWeights`): the points `0, 1` with the weights `1 - r_j, r_j`, for a
  sum `Σ_x eq(r, x) g(x)`; the message is the cofactor of the equality factor, the running claim
  leaves out the equality factor of the coordinates already bound, and the final claim is `g` at
  the challenges, with no equality factor.
A round message is the `d + 1` coefficients of a polynomial of degree at most `d`, low degree
first (`Message`), read whole; `evaluate` is its value at a point,
and `ofPolynomial` reads the coefficients off a polynomial of that degree. The
degree bound is the length of the message: a prover cannot send more coefficients.
`round P wt j` is the round from stage `j` to stage `j + 1`, at the slot `Typed.roundSlot F d`,
in two typed components: `sendPoly` (the prover's polynomial, which the verifier records in the
statement) and `drawChallenge` (the verifier rejects unless the recorded polynomial's weighted
sum over the domain is the running claim, draws the challenge, and carries the polynomial's
value there as the next claim). It is built from the honest polynomials `P` and the weights
`wt` alone, so that a family's claims and invariant, which only the relations mention, never
enter a definition. `rounds P wt m i j` is the `i` rounds from stage `j` to stage `m = j + i`
at `Typed.roundsSlot F d i`, so that a sumcheck of `m` rounds is `rounds P wt m m 0`. The relations
are `rel Φ j`: the invariant holds and the running claim is the family's; between the two
components of a round, `relMid Φ j` adds that the recorded polynomial is the honest one.
Completeness needs the family to be honest (`Family.Honest`): the honest polynomial passes the
check and evaluates to the next claim (`Family.Consistent`), and the invariant survives every
challenge. Knowledge soundness (`roundSecurity`, `roundsSecurity`, at `d / |F|` per challenge,
for a round that carries no witness) needs it consistent and sound (`Family.Sound`: a challenge
restores a broken invariant at `d` values at most): a recorded polynomial that passes the check
at a wrong claim is not the honest one, and two polynomials of degree `d` agree at `d` points at
most (`card_filter_evaluate_eq_le`). Without the check, no extractor makes the challenge
knowledge sound below error one (`drawChallenge_unchecked_one_le`). The oracles and the witness
are passed through untouched.
ArkLib's computable sumcheck (`Sumcheck.Impl.Representation.Message`, a polynomial with a
degree bound queried by evaluation) sums its message over a unit-weight domain and is not an
oracle reduction; this round sends coefficients, as a verifier reading them off a wire does, and
weights the domain.
-/
namespace LeanVM.Protocol
section
namespace SumcheckRound
section Data
variable {F:Type} [Field F] {X:Type} {ι:Type} {O:ι→Type} {W:Type}
abbrev Message (F:Type) (d:ℕ):Type:=Vector F (d + 1)
def evaluate (d:ℕ) (q:Message F d) (x:F):F := ∑ i:Fin (d + 1),q[i] * x ^ (i:ℕ)
/-- The coefficients of a polynomial, as a message (lvm: restated from leanVM's `ofCPolynomial`
on CompPoly's `CPolynomial` to Mathlib's `Polynomial`). -/
noncomputable def ofPolynomial (d:ℕ) (p:Polynomial F):Message F d :=
  Vector.ofFn fun i ↦ p.coeff i
/-- On a polynomial of degree at most `d`, the message evaluates as the polynomial (lvm: restated
from leanVM's `evaluate_ofCPolynomial`). -/
theorem evaluate_ofPolynomial (d:ℕ) (p:Polynomial F) (hp:p.degree≤(d:WithBot ℕ))
    (x:F):evaluate d (ofPolynomial d p) x=p.eval x:=by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hp)),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ofPolynomial,Fin.getElem_fin,Vector.getElem_ofFn]
abbrev WeightedDomain (F:Type):Type:=List (F × F)
def weightedSum (d:ℕ) (dom:WeightedDomain F) (q:Message F d):F :=
  (dom.map fun p ↦ p.2 * evaluate d q p.1).sum
abbrev Ctx (X:Type) {ι:Type} (O:ι→Type) (W:Type):Type:=(X × ∀ i,O i) × W
abbrev Polys (F X:Type) {ι:Type} (O:ι→Type) (W:Type) (d:ℕ):Type :=
  Ctx X O W→(j:ℕ)→Vector F j→Message F d
abbrev Weights (F X:Type):Type:=X→ℕ→WeightedDomain F
def normalizedWeights {m:ℕ} (pt:X→Vector F m):Weights F X :=
  fun x j ↦ if h:j < m then [(0,1 - (pt x)[j]),(1,(pt x)[j])] else []
structure Family (F X:Type) [Field F] {ι:Type} (O:ι→Type) (W:Type) (d:ℕ) where
  claim:Ctx X O W→(j:ℕ)→Vector F j→F
  poly:Polys F X O W d
  weight:Weights F X
  inv:Ctx X O W→(j:ℕ)→Vector F j→Prop
variable {d:ℕ}
abbrev Stmt (X F:Type) (j:ℕ):Type:=X × (Vector F j × F)
abbrev MidStmt (X F:Type) (j d:ℕ):Type:=Stmt X F j × Message F d
abbrev ctxOf {j:ℕ} (p:(Stmt X F j × ∀ i,O i) × W):Ctx X O W:=((p.1.1.1,p.1.2),p.2)
def rel (Φ:Family F X O W d) (j:ℕ):Set ((Stmt X F j × ∀ i,O i) × W) :=
  {p | Φ.inv (ctxOf p) j p.1.1.2.1∧p.1.1.2.2=Φ.claim (ctxOf p) j p.1.1.2.1}
instance [DecidableEq F] (Φ:Family F X O W d) [∀ ctx j c,Decidable (Φ.inv ctx j c)] (j:ℕ)
    (p:(Stmt X F j × ∀ i,O i) × W):Decidable (p∈rel Φ j) :=
  inferInstanceAs (Decidable (_∧_))
def relMid (Φ:Family F X O W d) (j:ℕ):Set ((MidStmt X F j d × ∀ i,O i) × W) :=
  {p | ((p.1.1.1,p.1.2),p.2)∈rel Φ j ∧
    p.1.1.2=Φ.poly (ctxOf ((p.1.1.1,p.1.2),p.2)) j p.1.1.1.2.1}
structure Family.Consistent (Φ:Family F X O W d) (m:ℕ):Prop where
  check : ∀ ctx j (c:Vector F j),j < m →
    weightedSum d (Φ.weight ctx.1.1 j) (Φ.poly ctx j c)=Φ.claim ctx j c
  next : ∀ ctx j (c:Vector F j) (x:F),j < m →
    evaluate d (Φ.poly ctx j c) x=Φ.claim ctx (j + 1) (c.push x)
structure Family.Honest (Φ:Family F X O W d) (m:ℕ):Prop extends Family.Consistent Φ m where
  inv_push : ∀ ctx j (c:Vector F j) (x:F),j < m→Φ.inv ctx j c→Φ.inv ctx (j + 1) (c.push x)
def Family.Sound [Finite F] (Φ:Family F X O W d) (m:ℕ):Prop :=
  ∀ ctx j (c:Vector F j),j < m → ¬ Φ.inv ctx j c →
    Nat.card {x // Φ.inv ctx (j + 1) (c.push x)}≤d
/-- The values satisfying `p`, counted as a subtype, are those of the filtered universe (lvm:
copied from leanVM `ToArkLib.Typed.Component`). -/
theorem _root_.LeanVM.Protocol.natCard_subtype_eq_card_filter {α:Type} [Fintype α]
    (p:α→Prop) [DecidablePred p]:Nat.card {a // p a}=(Finset.univ.filter p).card:=by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
theorem card_filter_evaluate_eq_le [Fintype F] [DecidableEq F] (q q':Message F d)
    (hne:q≠q') :
    (Finset.univ.filter fun x ↦ evaluate d q x=evaluate d q' x).card≤d:=by
  let p:Polynomial F := ∑ i:Fin (d + 1),Polynomial.monomial (i:ℕ) (q[i] - q'[i])
  have hcoeff : ∀ i:Fin (d + 1),p.coeff i=q[i] - q'[i]:=fun i ↦ by
    simp only [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [ite_eq_right fun h ↦ hji (Fin.ext h)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hp0:p≠0:=by
    intro hp
    apply hne
    ext i hi
    have:=hcoeff ⟨i,hi⟩
    rw [hp,Polynomial.coeff_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have hdeg:p.natDegree≤d:=by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
  have heval : ∀ x:F,p.eval x=evaluate d q x - evaluate d q' x:=fun x ↦ by
    simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_monomial,evaluate,
      ← Finset.sum_sub_distrib,sub_mul]
  refine (Polynomial.card_le_degree_of_subset_roots (p:=p) ?_).trans hdeg
  intro x hx
  rw [Finset.mem_val,Finset.mem_filter] at hx
  rw [Polynomial.mem_roots hp0,Polynomial.IsRoot,heval,hx.2,sub_self]
variable (j:ℕ)
def next (s:Stmt X F j) (v c:F):Stmt X F (j + 1):=(s.1,(s.2.1.push c,v))
variable [DecidableEq F] (wt:Weights F X)
def check (s:Stmt X F j) (q:Message F d):Bool :=
  decide (weightedSum d (wt s.1 j) q=s.2.2)
theorem drawChallenge_honest (Φ:Family F X O W d) {m:ℕ} (H:Φ.Honest m) (hj:j < m)
    (p:MidStmt X F j d) (o : ∀ i,O i) (w:W) (h:((p,o),w)∈relMid Φ j) :
    check j Φ.weight p.1 p.2=true ∧
      ∀ c,((next j p.1 (evaluate d p.2 c) c,o),w)∈rel Φ (j + 1):=by
  obtain ⟨⟨hinv,hclaim⟩,hq⟩:=h
  refine ⟨?_,fun c ↦ ⟨H.inv_push _ j _ c hj hinv,?_⟩⟩
  · show check j Φ.weight p.1 p.2=true
    rw [check,decide_eq_true_eq,hq,hclaim]
    exact H.check _ j _ hj
  · show evaluate d p.2 c=Φ.claim _ (j + 1) (p.1.2.1.push c)
    rw [hq]
    exact H.next _ j _ c hj
/-- A bad challenge (lvm: copied from leanVM `ToArkLib.Typed.SampleChallenge.badChallenge`,
specialised to the round's next statement): some witness fails the relation between the round's
message and its challenge, and meets the next stage's relation at the next statement. -/
def badChallenge (Φ:Family F X O W d) (p:MidStmt X F j d) (o : ∀ i,O i) (x:F):Prop :=
  ∃ w,((p,o),w)∉relMid Φ j∧((next j p.1 (evaluate d p.2 x) x,o),w)∈rel Φ (j + 1)
variable [Finite F] [Subsingleton W]
theorem card_badChallenge_le (Φ:Family F X O W d) {m:ℕ} (H:Φ.Consistent m) (S:Φ.Sound m)
    (hj:j < m) (p:MidStmt X F j d) (o : ∀ i,O i) (hc:check j Φ.weight p.1 p.2=true) :
    Nat.card {x // badChallenge j Φ p o x}≤d:=by
  have:=Fintype.ofFinite F
  classical
  rw [natCard_subtype_eq_card_filter]
  by_cases hW:Nonempty W
  · obtain ⟨w⟩:=hW
    obtain ⟨s,q⟩:=p
    have hbad : ∀ x,badChallenge j Φ (s,q) o x ↔
        ((((s,q),o),w)∉relMid Φ j ∧
          ((next j s (evaluate d q x) x,o),w)∈rel Φ (j + 1)):=by
      intro x
      constructor
      · rintro ⟨w',h₁,h₂⟩
        rw [Subsingleton.elim w' w] at h₁ h₂
        exact ⟨h₁,h₂⟩
      · exact fun h ↦ ⟨w,h⟩
    simp only [hbad]
    rw [check,decide_eq_true_eq] at hc
    by_cases hinv:Φ.inv ((s.1,o),w) j s.2.1
    · by_cases hqh:q=Φ.poly ((s.1,o),w) j s.2.1
      ·
        refine le_trans (le_of_eq ?_) (Nat.zero_le d)
        rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
        rintro x _ ⟨hmid,-⟩
        refine hmid ⟨⟨hinv,?_⟩,hqh⟩
        show s.2.2=Φ.claim ((s.1,o),w) j s.2.1
        rw [← H.check ((s.1,o),w) j s.2.1 hj,← hqh]
        exact hc.symm
      ·
        refine (Finset.card_le_card fun x hx ↦ ?_).trans
          (card_filter_evaluate_eq_le q (Φ.poly ((s.1,o),w) j s.2.1) hqh)
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _,?_⟩
        have hnext:evaluate d q x=Φ.claim ((s.1,o),w) (j + 1) (s.2.1.push x):=hx.2.2.2
        rw [hnext,H.next ((s.1,o),w) j s.2.1 x hj]
    ·
      refine (Finset.card_le_card fun x hx ↦ ?_).trans
        ((natCard_subtype_eq_card_filter _).symm.trans_le
          (S ((s.1,o),w) j s.2.1 hj hinv))
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _,hx.2.2.1⟩
  · refine le_trans (le_of_eq ?_) (Nat.zero_le d)
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    rintro x _ ⟨w,-⟩
    exact hW ⟨w⟩
end Data
end SumcheckRound
end
end LeanVM.Protocol
