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

theorem checkpoint (S : Submission) (vs : SProg) (hv : S.V = Vwith vs)
    (hq : S.qV = qVlvm) (vk : Digest) (w : Children) (ok : w.valid S vk)
    (sig : Sig) (hs : SigOk vk (traceDigest []) sig = true)
    (sz : (encode w.wit).size ≤ 1048576) :
    isS (encode w.wit) = false ∧ decode (encode w.wit) = some w.wit ∧
    S.V vk w.A (encode w.wit) = .ret true ∧
    S.acc vk w.A ⟨encode w.wit, [], sig⟩ = true := by
  have rel : Rel (S.acc vk) w.A w.wit := ⟨rfl, ok⟩
  rw [acc_eq vs S hv hq] at rel
  have accepted : S.V vk w.A (encode w.wit) = .ret true := by
    rw [hv, V_encode vs rel]
  refine ⟨isS_encode _, decode_encode _ (fits_of_rel rel), accepted, ?_⟩
  have h64 : (encode w.wit).size < 2^64 := by omega
  simp [Submission.acc, hs, accepted, OProg.runSeq]
  exact h64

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

theorem same_program (core : Header → OProg Bool) (π : Proof) (h : Header)
    (read : parse π = some h) :
    verify core h.vk h.A π = core h ∧ verify core h.vk h.B π = core h := by
  simp [verify, read, Joint.select]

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

def extract (recover : Header → Log → Option Witness) (c : Digest) (π : Proof)
    (L : Log) : Option Wit := do
  let h ← parse π
  let w ← recover h L
  Joint.project h.A h.B c w.toChildren.wit (.leaf w.xs)

theorem tie (recover : Header → Log → Option Witness) (π : Proof) (L : Log)
    (h : Header) (w : Witness) (read : parse π = some h) (decoded : recover h L = some w)
    (same : h.A = h.B) : extract recover h.B π L = some w.toChildren.wit := by
  simp [extract, read, decoded, Joint.project, same]

/-- The remaining WHIR obligation is joint recovery on the actual oracle log
    outside the charged bad event. A private signed trace does not occur here. -/
theorem project_log (S : Submission) (core : Header → OProg Bool)
    (recover : Header → Log → Option Witness) (vk c : Digest) (π : Proof) (L : Log)
    (recover_ok : ∀ h, parse π = some h → h.vk = vk → (core h).runLog L = some true →
      ∃ w, recover h L = some w ∧ Good S h w)
    (ok : (verify core vk c π).runLog L = some true) :
    ∃ w, extract recover c π L = some w ∧ Rel (S.acc vk) c w := by
  cases read : parse π with
  | none => simp [verify, read, OProg.runLog] at ok
  | some h =>
    by_cases key : h.vk = vk
    · by_cases member : c = h.A ∨ c = h.B
      · simp only [verify, read, key, ite_true, Joint.select, member] at ok
        obtain ⟨w, hw, ha, hc, hn, hb⟩ := recover_ok h read key ok
        rw [key] at hc
        have left : Rel (S.acc vk) h.A w.toChildren.wit := ⟨ha, hc⟩
        have right : Rel (S.acc vk) h.B (.leaf w.xs) := ⟨by rw [hn]; decide, hb⟩
        simpa [extract, read, hw] using Joint.project_sound (Rel (S.acc vk)) h.A h.B c
          w.toChildren.wit (.leaf w.xs) left right member
      · simp [verify, read, key, Joint.select, member, OProg.runLog] at ok
    · simp [verify, read, key, OProg.runLog] at ok

theorem duplicate_words (h : Header) (J : Signed) :
    (witWords (.node h.A h.B J J)).length = 9 + 2 * (signedWords J).length := by
  simp [witWords, packBytes_digest_length]
  omega

theorem duplicate_fits (h : Header) (J : Signed) :
    (witWords (.node h.A h.B J J)).length ≤ outCap ↔ (signedWords J).length ≤ 8388603 := by
  rw [duplicate_words, outCap]
  omega

theorem leaf_words (xs : List Digest) (n : xs.length = 2^17) :
    (witWords (.leaf xs)).length = 524290 := by
  simp only [witWords, List.length_cons, List.length_flatMap, packBytes_digest_length,
    List.map_const', List.sum_replicate, smul_eq_mul, n]
  rfl

end Packed674.Unified
