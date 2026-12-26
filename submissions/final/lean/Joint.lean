import RecursionFast.Contract.Certificate

namespace Joint
open RecursionFast

/-- Only the membership check uses the requested statement.
    The core verifies the ordered pair in both cases. -/
def select (a b c : Digest) (core : OProg Bool) : OProg Bool :=
  if c = a ∨ c = b then core else .ret false

theorem single_replay (S : Submission) (vk a b : Digest) (p : Signed)
    (core : OProg Bool)
    (dispatch : ∀ c, S.V vk c p.π = select a b c core) :
    Rel (S.acc vk) (nodeStmt a b) (.node a b p p) ↔
      p.π.size < 2^64 ∧ p.tr.length ≤ S.qV ∧
      (∀ e ∈ p.tr, e.1.size ≤ queryCap) ∧
      SigOk vk (traceDigest p.tr) p.σ = true ∧ core.runSeq p.tr = some true := by
  have eq : S.V vk a p.π = S.V vk b p.π := by
    rw [dispatch a, dispatch b]
    simp [select]
  simp only [RecursionFast.Rel, Submission.acc, eq, dispatch b, select, or_true, ite_true,
    Bool.and_eq_true, decide_eq_true_eq, and_self, true_and, and_assoc]

def project (a b c : Digest) (x y : Wit) : Option Wit :=
  if c = a then some x else if c = b then some y else none

theorem project_sound (R : Digest → Wit → Prop) (a b c : Digest) (x y : Wit)
    (hx : R a x) (hy : R b y) (ok : c = a ∨ c = b) :
    ∃ w, project a b c x y = some w ∧ R c w := by
  by_cases h : c = a
  · subst c; exact ⟨x, by simp [project], hx⟩
  · have hb := ok.resolve_left h
    subst c
    exact ⟨y, by simp [project, h], hy⟩

end Joint
