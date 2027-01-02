import RecursionFast.Contract.Certificate
import PackedBundle0049
import UnifiedLadder
section
namespace Joint
open RecursionFast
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
end
section
namespace Packed674.Unified
open RecursionFast RecursionFast.WitnessSending Lvm.T
set_option autoImplicit false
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
def parse (π : Proof) : Option Header :=
  if π.size ≤ 104 || π.extract 0 8 != "SUniWH02".toUTF8 then none
  else some ⟨readDigestAt π 8, readDigestAt π 40, readDigestAt π 72, π⟩
def verify (core : Header → OProg Bool) (vk c : Digest) (π : Proof) : OProg Bool :=
  match parse π with
  | none => .ret false
  | some h => if h.vk = vk then Joint.select h.A h.B c (core h) else .ret false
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
end
section
section ScopeUnifiedSchedule
namespace Packed674.Unified
open Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def headerBytes := 104 + 3*32 + 45*16 + 32
def shape : Shape4 := { PLeaf4_t8 with
  M := 22, lanes := 194, gBatch := 17,
  levels := [⟨22,6,1552,27,8,16,0,21⟩, ⟨20,6,512,20,5,16,0,20⟩] }
def schedule : List Item4 := shape.commitPart2 ++ shape.treePart ++
  spongePartD8 12 ++ typedPart2 ++ shape.ringPart true ++ shape.openPart2
def wireLengths (levels : List Lev4) : List Item4 → ℕ → List ℕ
  | [], _ => []
  | .E k :: rest, b => wireLengths levels rest (b + 16*k)
  | .K k :: rest, b => wireLengths levels rest (b + 8*k)
  | .D 0 :: rest, b => wireLengths levels rest b
  | .open4 i :: rest, b =>
      Shape4.merkleLens4W levels [.open4 i] ++ wireLengths levels rest b
  | item :: rest, b =>
      Shape4.chainLensAux4 levels [item] b ++ wireLengths levels rest 0
def lengths := 7 :: (32 + headerBytes) :: wireLengths shape.levels schedule 0
theorem lengths_checked : Shape4.fsLenOK4W shape.levels headerBytes schedule = true ∧
    lengths.length = 1585 ∧ lengths.foldl max 0 = 8304 := by decide +kernel
end Packed674.Unified
end ScopeUnifiedSchedule
section ScopeUnifiedTranscript
namespace Packed674.Unified
open RecursionFast Lvm6 Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def parameterBytes : ByteArray :=
  ⟨#[2,17,22,194,8,5,22,20,6,6,27,20,21,20,16,16,
      17,16,2,2,24,12,8,44,0,0,0,0,0,0,0,0]⟩
def nodeHeader (h : Header) : Hdr4 :=
  let p := (h.wire.extract 200 920).data.toList
  ⟨2, 0, readDigestAt h.wire 136, readDigestAt h.wire 104, h.vk,
    ((List.range 44).map fun i => rdE p (16*i), rdE p (16*44))⟩
def treeHeader (h : Header) : Hdr4 :=
  ⟨0, 131072, readDigestAt h.wire 168, Lvm.zeroDigest, h.vk, ([],0)⟩
def validHeader (h : Header) : Bool :=
  decide (h.wire.size = 166408) &&
  h.wire.extract 920 952 == parameterBytes &&
  decide (h.A = nodeStmt (nodeHeader h).c' (nodeHeader h).h) &&
  decide (h.B = leafStmt (treeHeader h).h (2^17))
def transcriptHeader (h : Header) : ByteArray :=
  h.wire.extract 0 headerBytes
def replay (check : Header → List NV4 → Bool) (h : Header) : OProg Bool :=
  if validHeader h then
    .query ⟨q0Inner4.toArray⟩ fun a =>
      .query (Lvm.digestBytes a ++ transcriptHeader h) fun st =>
        walk4 h.wire shape.levels schedule ⟨headerBytes, ByteArray.empty, st, [], [], []⟩
          fun ns => .ret (decide (ns.off = h.wire.size) && check h ns.acc)
  else .ret false
theorem replay_queries (check : Header → List NV4 → Bool) (h : Header) (H : ByteArray → Digest) :
    ((replay check h).queries H).length ≤ 1585 := by
  unfold replay
  cases validHeader h
  · simp [OProg.queries]
  · simp only [ite_true, OProg.queries, List.length_cons]
    have n : (schedule.map (Shape4.queriesI4 shape.levels)).sum = 1583 := by decide +kernel
    let st := H (Lvm.digestBytes (H ⟨q0Inner4.toArray⟩) ++ transcriptHeader h)
    let ns : NS4 := ⟨headerBytes, ByteArray.empty, st, [], [], []⟩
    let done : NS4 → OProg Bool := fun s => .ret (decide (s.off = h.wire.size) && check h s.acc)
    have hq := queries_walk4_le H h.wire shape.levels schedule ns done 0
      (fun _ => by simp [done, OProg.queries])
    dsimp only [ns, done, st] at hq
    omega
theorem verify_queries (check : Header → List NV4 → Bool) (vk c : Digest)
    (π : Proof) (H : ByteArray → Digest) :
    ((verify (replay check) vk c π).queries H).length ≤ 1585 := by
  unfold verify
  cases parse π with
  | none => simp [OProg.queries]
  | some h =>
    simp only [Joint.select]
    split_ifs <;> first | exact replay_queries _ _ _ | simp [OProg.queries]
end Packed674.Unified
end ScopeUnifiedTranscript
end
