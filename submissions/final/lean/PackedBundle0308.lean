import CompactEval
import CompactProjection
import UnifiedDotDirect
import PackedClaim
import CompactBVerify
import Subfield32TwinVTwBFast
import Lvm6VPhiInner4
import PackedBundle0301
import CompactBCert
import Subfield32Budget
import PackedBundle0049
import CombinedBudget

section ScopePackedFront

namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB

def unaryTyped : List Lvm6.V.Item :=
  Lvm6.V.rep 20 [.G 1] ++ Lvm6.V.rep 20 (rnd 2 2) ++ [.E 3, .G 2] ++
    Lvm6.V.rep 21 (rnd 2 2) ++ [.E 1]

def unaryBodySpec : Array (Nat × Nat) :=
  frontSpec.extract 6 157 ++
    ((List.replicate 20 (3,6)) ++ List.flatten (List.replicate 20 [(0,4),(3,7)]) ++
      [(0,6),(3,7)] ++ List.flatten (List.replicate 21 [(0,4),(3,7)]) ++
      List.flatten (List.replicate 6 [(0,2),(3,7)]) ++ [(3,20)]).toArray

-- Keep slot proofs from normalizing the prefix slice and concatenations repeatedly.
def unaryBody : Array (Nat × Nat) :=
  ⟨[
    (3,11),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),
    (3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),
    (3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,8),(3,8),(0,8),(3,8),(0,8),
    (3,8),(0,8),(3,8),(0,8),(3,8),(0,8),(3,8),(0,8),(3,8),(0,8),(3,8),(0,8),
    (3,8),(0,18),(3,8),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,6),(3,7),(0,6),
    (3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),
    (3,7),(0,6),(3,7),(0,8),(3,8),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,6),
    (3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),(3,7),(0,6),
    (3,7),(0,6),(3,7),(0,6),(3,7),(0,8),(3,8),(3,6),(3,6),(3,6),(3,6),(3,6),
    (3,6),(3,6),(3,6),(3,6),(3,6),(3,6),(3,6),(3,6),(3,6),(3,6),(3,6),(3,6),
    (3,6),(3,6),(3,6),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,6),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),(3,7),(0,4),
    (3,7),(0,4),(3,7),(0,2),(3,7),(0,2),(3,7),(0,2),(3,7),(0,2),(3,7),(0,2),
    (3,7),(0,2),(3,7),(3,20)
  ]⟩

set_option maxRecDepth 8192 in
theorem unaryBody_eq : unaryBody = unaryBodySpec := by decide +kernel

def schedule : List Lvm6.V.Item :=
  spongePartB P17B ++ unaryTyped ++ [.G 2] ++ V.rep 5 (rnd 1 1) ++ [.G 0]

def packedSize := 5800
def dataEnd := 5672
def logicalSize := 6848

def expand (pi : ByteArray) : Option ByteArray := do
  guard (pi.size ≥ packedSize)
  guard (pi[0]! == 0x53 && pi[7]! == 3 && pi[packedSize-6]! == 0 && pi[packedSize-5]! == 0 && pi[packedSize-4]! == 0 && pi[packedSize-3]! == 0 && pi[packedSize-2]! == 0 && pi[packedSize-1]! == 0)
  let stream := pi.extract 1 7 ++ pi.extract dataEnd packedSize
  let mut out := ByteArray.mk Cert.magicB.toArray
  out := pushU64LE (pushU64LE out 1) 131072
  out := out ++ pi.extract 8 824
  let mut off := 824
  let mut bit := 0
  for (tag,n) in unaryBody do
    if tag == 0 then
      out := out ++ pi.extract off (off+8*n)
      off := off+8*n
    else
      guard (tag = 3)
      out := pushU64LE out (extractBitsU64 stream bit n)
      bit := bit+n
  guard (off = dataEnd ∧ bit = 1024 ∧ out.size = logicalSize)
  return out

-- The two OOD claims belonged to the old commitment. Batch only the
-- Frobenius and typed claims after the six new seed answers.
open Lvm6.Subfield32.Fast
open Lvm6.Tower32 (betaFE2)

def frontClaim (x : Hdr) := VF.guard Packed674.Unified.Terminal.liveOk
  (Packed674.Compact.observe Packed674.Compact.eval x)

def finishFactored (target : FE2) (dot : Dot7) (c : Wire.Cursor)
    (initial : Digest × Array Sample) : OProg Bool :=
  ((Wire.opening target initial).run.run c).bind fun result =>
    match result.1 with
    | some (_,eq) => .ret (projectWith dot eq == eq.required)
    | none => .ret false

def afterSeed (front : ByteArray) (c : Wire.Cursor) (initial : Digest × Array Sample) :
    OProg Bool :=
  let ns : NS := ⟨840,c.pending,c.st,[],[],[],0⟩
  driveN front [] schedule ns fun last =>
    if last.off != front.size || !last.buf.isEmpty then .ret false else
    let x := hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)
    match frontClaim x front last.acc.reverse with
    | some ((target,dot),[]) => finishFactored target dot { c with st := last.st, pending := last.buf } initial
    | _ => .ret false

def verify (vk stmt : Digest) (pi : ByteArray) : OProg Bool :=
  match expand pi with
  | none => .ret false
  | some front =>
    let hdr := front.extract 0 840
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk stmt hdr then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr) fun st =>
      ((Wire.seed .first).run.run { pi, st, k := packedSize }).bind fun r =>
        match r.1 with
        | some initial => afterSeed front r.2 initial
        | none => .ret false
    else .ret false
end Packed674.Front

end ScopePackedFront

section ScopePackedVerifier

namespace Packed674
open RecursionFast Lvm Lvm.T Lvm6

-- The old fixed-size test is specific to its three WHIR trees. Enforce
-- the query budget even on malformed inputs of the variable-size format.
def limit : Nat → OProg Bool → OProg Bool
  | _, .ret b => .ret b
  | 0, .query _ _ => .ret false
  | n+1, .query q k => .query q fun d => limit n (k d)

theorem limit_queries (H : ByteArray → Digest) (n : Nat) (p : OProg Bool) :
    ((limit n p).queries H).length ≤ n := by
  induction n generalizing p with
  | zero => cases p <;> simp [limit,OProg.queries]
  | succ n ih => cases p <;> simp [limit,OProg.queries,ih]

theorem limit_accept (L : Log) (p : OProg Bool) (n : Nat)
    (h : (limit n p).runLog L = some true) : p.runLog L = some true := by
  induction n generalizing p with
  | zero => cases p <;> simp_all [limit,OProg.runLog]
  | succ n ih =>
    cases p with
    | ret b => exact h
    | query q k =>
      simp only [limit,OProg.runLog] at h ⊢
      cases e : L.find? (fun x => decide (x.1 = q)) <;> simp [e] at h ⊢
      exact ih _ h

end Packed674

end ScopePackedVerifier

section ScopePackedMachine

/- Adapted from #674 CombinedBudget. The packed terminal owns its format
checks. Its resource proof must cover arbitrary tapes, including short proofs. -/
namespace Packed674.Machine
open Lvm6 Lvm6.CombinedCert
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm6.Inner4Ary.XDesc (decInner4)
open scoped NNReal ENNReal

def program (terminal inner : XIR) : XIR :=
  .seq parseFinalIR (.ite rIsK (.ite rIsB terminal inner) wIR)

theorem wf_program {terminal inner : XIR} (hB : WF terminal) (h4 : WF inner) :
    WF (program terminal inner) :=
  ⟨wf_parseFinalIR, ⟨⟨hB,h4⟩,wf_wIR⟩⟩

-- The terminal index needs the proof-size hypothesis supplied by Computes.
structure TerminalOk (dec : XIR) : Prop where
  wf : WF dec
  bounds : ∀ c (π : Proof) (L : Log) (s : St), π.size ≤ 8 * outCap → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → Inv s.M →
    XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length dec s
  cost : ∀ t, cost dec t ≤ 2 ^ 48 - 2 ^ 36 - 1000 + 8000 * t
  outs : ∀ t, outs dec t ≤ outCap

def extractor (terminal : XIR) (A : Digest → Digest → Signed → Bool) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π then
    if InDomFinal c π L then
      Eden XB.mem6B mpwX (program terminal decInner4) c π L
    else search A (hdrKeyFinal π) c
  else RecursionFast.WitnessSending.decode π

/-- The two signed formats share the same header parser. Its second flag
selects the decoder that runs on the parsed state. -/
theorem branch_den (decB dec4 : XIR) {c : Digest} {π : Proof} {L : Log} {b : Bool}
    (hS : isS π = true) (hB : Lvm6.Cert.isB π = b) (hpos : 0 < π.size)
    (hπ64 : π.size < 2 ^ 64) :
    Eden XB.mem6B mpwX (program decB dec4) c π L =
      decodeWit (semXIR (extractorInput c π L).toArray (if b then decB else dec4)
        (initStFinal (extractorInput c π L))).o.toList := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  rw [Eden, den, initStFinal]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0
  obtain ⟨hfK, hfB, -⟩ := parseFinalIR_flags c π L hπ64 s0 h0
  rw [program, semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at hfK hfB
  rw [semXIR_ite, ite_eq_right (hfK.mpr hS), semXIR_ite]
  have flag : rd s1.M rIsB ≠ 0 ↔ b = true := by rw [← hB]; exact hfB hpos
  split
  next hz => rw [ite_eq_right (fun hb => flag.mpr hb hz)]
  next hn => rw [ite_eq_left (flag.mp hn)]

theorem inner_eq (terminal : XIR) (A : Digest → Digest → Signed → Bool) {c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hB : Lvm6.Cert.isB π = false) (hpos : 0 < π.size)
    (hD : InDomFinal c π L) :
    extractor terminal A c π L =
      decodeWit (semXIR (extractorInput c π L).toArray decInner4
        (initStFinal (extractorInput c π L))).o.toList := by
  rw [extractor, ite_eq_left hS, ite_eq_left hD]
  rw [branch_den terminal decInner4 hS hB hpos
    (lt_of_le_of_lt hD.1 (by unfold outCap; decide)), ite_eq_right Bool.false_ne_true]

end Packed674.Machine

end ScopePackedMachine
