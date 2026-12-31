import Joint
import PackedBundle0049

namespace Packed674.Unified
open RecursionFast RecursionFast.WitnessSending Lvm.T
set_option autoImplicit false

/-- Step 15 sends the original node witness. No request-local state survives. -/
structure Children where
  C : Digest
  D : Digest
  pC : Signed
  pD : Signed

def Children.A (w : Children) := nodeStmt w.C w.D
def Children.wit (w : Children) := Wit.node w.C w.D w.pC w.pD
def Children.valid (w : Children) (S : Submission) (vk : Digest) : Prop :=
  S.acc vk w.C w.pC = true ∧ S.acc vk w.D w.pD = true

structure Witness extends Children where
  xs : List Digest

structure Header where
  A : Digest
  B : Digest
  vk : Digest
  wire : Proof

def readDigestAt (π : Proof) (i : Nat) : Digest :=
  Vector.ofFn fun j => π.data.getD (i+j.val) 0

/-- SUniWH02 | A | B | vk | protocol-specific commitment and opening.
    The verifier must enforce its exact length and canonical encoding. -/
def parse (π : Proof) : Option Header :=
  if π.size ≤ 104 || π.extract 0 8 != "SUniWH02".toUTF8 then none
  else some ⟨readDigestAt π 8, readDigestAt π 40, readDigestAt π 72, π⟩

def verify (core : Header → OProg Bool) (vk c : Digest) (π : Proof) : OProg Bool :=
  match parse π with
  | none => .ret false
  | some h => if h.vk = vk then Joint.select h.A h.B c (core h) else .ret false

/-- The outer relation uses only exact sequential replay and the contractual
    signature check. No knowledge theorem about the private trace is needed. -/
theorem outer (S : Submission) (core : Header → OProg Bool) (h : Header) (J : Signed)
    (read : parse J.π = some h)
    (dispatch : ∀ c, S.V h.vk c J.π = verify core h.vk c J.π) :
    Rel (S.acc h.vk) (nodeStmt h.A h.B) (.node h.A h.B J J) ↔
      J.π.size < 2^64 ∧ J.tr.length ≤ S.qV ∧ (∀ e ∈ J.tr, e.1.size ≤ queryCap) ∧
      SigOk h.vk (traceDigest J.tr) J.σ = true ∧ (core h).runSeq J.tr = some true := by
  apply Joint.single_replay
  intro c
  simp [dispatch, verify, read]

def Good (S : Submission) (h : Header) (w : Witness) : Prop :=
  h.A = w.toChildren.A ∧ w.toChildren.valid S h.vk ∧ w.xs.length = 2^17 ∧
  h.B = leafStmt (dataRoot w.xs) w.xs.length

end Packed674.Unified
