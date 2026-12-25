import UnifiedLadder
import UnifiedBridge

section ScopeUnifiedSchedule
namespace Packed674.Unified
open Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- 104 bytes of tag, statements and key, then C, D, root, accumulator
    (44 field coordinates and value), and a 32-byte parameter identifier. -/
def headerBytes := 104 + 3*32 + 45*16 + 32

def shape : Shape4 := { PLeaf4_t8 with
  M := 22, lanes := 194, gBatch := 17,
  levels := [⟨22,6,1552,27,8,16,0,21⟩, ⟨20,6,512,20,5,16,0,20⟩] }

/-- First commitment and two OOD points precede both reductions. The two
    slice claims use separate ring challenges and one batching challenge. -/
def schedule : List Item4 := shape.commitPart2 ++ shape.treePart ++
  spongePartD8 12 ++ typedPart2 ++ shape.ringPart true ++ shape.openPart2

/-- The length separation test groups chain and Merkle queries by kind.
    Signed replay instead sees the paths at each opening, before later draws. -/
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

def proofBytes := headerBytes + (schedule.map (Shape4.bytesI4 shape.levels)).sum
def traceBytes := (lengths.map (fun q => q+40)).sum
def signedWords := 599 + (proofBytes+7)/8 + (lengths.map (fun q => 5 + (q+7)/8)).sum

theorem lengths_checked : Shape4.fsLenOK4W shape.levels headerBytes schedule = true ∧
    lengths.length = 1585 ∧ lengths.foldl max 0 = 8304 := by decide +kernel

theorem output_checked : proofBytes = 166408 ∧ traceBytes = 278999 ∧
    signedWords = 56275 ∧ 9 + 2*signedWords = 112559 ∧
    9 + 2*signedWords ≤ RecursionFast.outCap := by decide +kernel

end Packed674.Unified
end ScopeUnifiedSchedule

section ScopeUnifiedTranscript
namespace Packed674.Unified
open RecursionFast Lvm6 Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Fixed version, data height, stack and opening parameters.
    The version identifies the complete parameter set including the ladder. -/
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

/-- The arithmetic decision consumes the events of one walk. No requested
    statement reaches the transcript or the arithmetic decision. -/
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
