import SparsePack023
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

-- Store the 259 fixed decode operations directly to avoid repeatedly
-- normalizing an array slice and the concatenated lists in slot proofs.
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
    (3,7),(0,4),(3,7),(0,2),(3,7),(0,62),(3,20)
  ]⟩

def schedule : List Lvm6.V.Item :=
  spongePartB P17B ++ unaryTyped ++ P17B.subT.bus ++ ringPartB P17B

def packedSize := 6208
def dataEnd := 6088
def logicalSize := 7224

set_option maxRecDepth 10000 in
theorem layout : Lvm6.hdrLen P17B = 840 ∧
    840 + V.bytesOf [] schedule = logicalSize := by decide

def expand (pi : ByteArray) : Option ByteArray := do
  guard (pi.size ≥ packedSize)
  guard (pi[0]! == 0x53 && pi[7]! == 3 && pi[packedSize-3]! < 32 && pi[packedSize-2]! == 0 && pi[packedSize-1]! == 0)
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
  guard (off = dataEnd ∧ bit = 989 ∧ out.size = logicalSize)
  return out

-- The two OOD claims belonged to the old commitment. Batch only the
-- Frobenius and typed claims after the six new seed answers.
open Lvm6.Subfield32.Fast
open Lvm6.Tower32 (betaFE2)

def frontClaim := Packed674.Unified.Terminal.Grid.sparseDirect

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

def succinct : SProg := fun vk c pi =>
  if Cert.isB pi then
    -- Check the key at the same offset used by the extractor search branch.
    if V.flagB = true ∧ 0 < pi.size ∧ CompactB.hdrKey6BC pi = vk ∧ highGuard pi = true then limit qVlvm (Front.verify vk c pi) else .ret false
  else CombinedWire.VScFinal vk c pi

def verifier := VTw.VwithS succinct

theorem inner_unchanged (vk c : Digest) (pi : Proof) (h : Cert.isB pi = false) :
    succinct vk c pi = CombinedWire.VScFinal vk c pi := by simp [succinct,h]

theorem queries (H : ByteArray → Digest) (vk c : Digest) (pi : Proof) :
    ((verifier vk c pi).queries H).length ≤ qVlvm := by
  rw [verifier,VTw.VwithS_eq,VTw.VwithT_eq]
  refine V_queries_le succinct H ?_ vk c pi
  intro v d p _
  unfold succinct
  split
  · split
    · exact limit_queries H _ _
    · exact Nat.zero_le _
  · exact CombinedWire.queries_VScFinal H v d p

-- Applies to any candidate pairing this V with the inherited honest
-- witness-sending prover. No extractor or soundness claim is assumed.
theorem completeness (S : Submission) (hV : S.V = verifier) (hq : S.qV = qVlvm)
    (hP : S.P = fun _ _ w => .ret (WitnessSending.encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 := by
  rw [verifier,VTw.VwithS_eq,VTw.VwithT_eq] at hV
  exact Lvm.T.complete succinct S hV hq hP vk
end Packed674

end ScopePackedVerifier

section ScopePackedMachine


/- Adapted from #674 CombinedBudget. The packed terminal owns its format
checks. Its resource proof must cover arbitrary tapes, including short proofs. -/
namespace Packed674.Machine
open Lvm6 Lvm6.CombinedCert
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open Lvm6.Inner4Ary.XDesc (decInner4 decOk4_main sizeIR_decInner4_le)
open scoped NNReal ENNReal

def program (terminal inner : XIR) : XIR :=
  .seq parseFinalIR (.ite rIsK (.ite rIsB terminal inner) wIR)

theorem wf_program {terminal inner : XIR} (hB : WF terminal) (h4 : WF inner) :
    WF (program terminal inner) :=
  ⟨wf_parseFinalIR, ⟨⟨hB,h4⟩,wf_wIR⟩⟩

theorem sizeBudget (terminal inner : XIR) (ht : sizeIR terminal ≤ 793000)
    (hi : sizeIR inner ≤ 255000) :
    (toProg XB.mem6B mpwX (program terminal inner)).body.size ≤ progCap := by
  have hp := sizeIR_parseFinalIR
  have hw := sizeIR_wIR
  have hinit : blkSteps initPs.length ≤ 10 := by decide
  simp only [toProg, size_compile, program, sizeIR, progCap]
  omega

theorem sizeWithInner (terminal : XIR) (ht : sizeIR terminal ≤ 793000) :
    (toProg XB.mem6B mpwX (program terminal decInner4)).body.size ≤ progCap :=
  sizeBudget terminal decInner4 ht sizeIR_decInner4_le

-- The terminal index needs the proof-size hypothesis supplied by Computes.
structure TerminalOk (dec : XIR) : Prop where
  wf : WF dec
  bounds : ∀ c (π : Proof) (L : Log) (s : St), π.size ≤ 8 * outCap → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → Inv s.M →
    XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length dec s
  cost : ∀ t, cost dec t ≤ 2 ^ 48 - 2 ^ 36 - 1000 + 8000 * t
  outs : ∀ t, outs dec t ≤ outCap

section
variable (terminal : XIR)
def machine : XProg := toProg XB.mem6B mpwX (program terminal decInner4)

def extractor (A : Digest → Digest → Signed → Bool) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π then
    if InDomFinal c π L then
      Eden XB.mem6B mpwX (program terminal decInner4) c π L
    else search A (hdrKeyFinal π) c
  else RecursionFast.WitnessSending.decode π

variable (ok : TerminalOk terminal)
include ok in
theorem fuel_bound (t : ℕ) :
    XB.mem6B + mpwX * t + cost (program terminal decInner4) t + 8 ≤ XB.fuel6B t := by
  have hB := ok.cost t
  have h4 := decOk4_main.cost t
  have hp := cost_parseFinalIR t
  have hw := cost_wIR t
  have h48 : (2 : ℕ) ^ 48 - 2 ^ 36 - 1000 = 281406257232920 := by norm_num
  rw [h48] at hB h4
  simp only [program, cost, hw, XB.mem6B, mpwX, XB.fuel6B]
  generalize cost parseFinalIR t = cp at hp ⊢
  generalize cost terminal t = cB at hB ⊢
  generalize cost decInner4 t = c4 at h4 ⊢
  omega

include ok in
theorem halts (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (machine terminal).run (extractorInput c π L) (XB.fuel6B (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by unfold outCap; decide)
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have hwf := wf_program ok.wf decOk4_main.wf
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hsz0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := size_initSt _
  have ho0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).o = #[] := initSt_o _
  generalize hs0 : initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 hsz0 ho0
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ (extractorInput c π L).length := tape_length c π L
  have h1 : Inv (semXIR (extractorInput c π L).toArray parseFinalIR s0).M := inv_sem _ wf_parseFinalIR h0
  have hsz1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := (size_sem ..).trans hsz0
  have ho1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).o = #[] :=
    (parseFinalIR_o _ s0).trans ho0
  obtain ⟨hfK, hfB, hfSz⟩ := parseFinalIR_flags c π L hπ64 s0 h0
  generalize hs1 : semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at h1 hsz1 ho1 hfK hfB hfSz
  have hB : BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length
      (program terminal decInner4) s0 := by
    rw [program, boundsOk_seq]
    refine ⟨boundsOk_of_noLoopT' noLoopT_parseFinalIR _, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [ite_eq_left hk]
      exact boundsOk_of_safe (safe_wIR hπ64 h4 (by omega)) wf_wIR s1 h1
    · rw [ite_eq_right hk, boundsOk_ite]
      by_cases hb : rd s1.M rIsB = 0
      · rw [ite_eq_left hb]
        exact decOk4_main.bounds c π L s1 hπ64 hq ht h1 (le_of_eq hsz1.symm)
      · rw [ite_eq_right hb]
        exact ok.bounds c π L s1 hπ hq ht h1 (le_of_eq hsz1.symm)
  have hrun := run_toProg (mem := XB.mem6B) (mpw := mpwX)
    (P := program terminal decInner4)
    (input := extractorInput c π L) (f := XB.fuel6B (extractorInput c π L).length)
    hreg hwf (by rw [hs0]; exact hB) (fuel_bound terminal ok (extractorInput c π L).length)
  rw [hs0] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR (extractorInput c π L).toArray (program terminal decInner4) s0 =
        semXIR (extractorInput c π L).toArray wIR s1 := by
      rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_left hk]
    have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 hπ64]
    have hl := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem _ s1 h1 (by rw [hw]; omega)))
    simp only [ho1, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at hl
    rw [hl]; unfold outCap at hπ ⊢; omega
  · by_cases hb : rd s1.M rIsB = 0
    · have e : semXIR (extractorInput c π L).toArray (program terminal decInner4) s0 =
          semXIR (extractorInput c π L).toArray decInner4 s1 := by
        rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_left hb]
      have ho := outs_le (I := (extractorInput c π L).toArray) (extractorInput c π L).length decInner4 s1
        decOk4_main.wf h1 (decOk4_main.bounds c π L s1 hπ64 hq ht h1 (le_of_eq hsz1.symm))
      rw [ho1, ← e] at ho
      simp only [Array.size_empty, Nat.zero_add] at ho
      rw [Array.length_toList]
      exact ho.trans (decOk4_main.outs (extractorInput c π L).length)
    · have e : semXIR (extractorInput c π L).toArray (program terminal decInner4) s0 =
          semXIR (extractorInput c π L).toArray terminal s1 := by
        rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hb]
      have ho := outs_le (I := (extractorInput c π L).toArray) (extractorInput c π L).length
        terminal s1 ok.wf h1
        (ok.bounds c π L s1 hπ hq ht h1 (le_of_eq hsz1.symm))
      rw [ho1, ← e] at ho
      simp only [Array.size_empty, Nat.zero_add] at ho
      rw [Array.length_toList]
      exact ho.trans (ok.outs (extractorInput c π L).length)

theorem witness_den (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden XB.mem6B mpwX (program terminal decInner4) c π L = RecursionFast.WitnessSending.decode π := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have ho0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).o = #[] := initSt_o _
  rw [Eden, den]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 ho0
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 hπ]
  have h1 : Inv (semXIR (extractorInput c π L).toArray parseFinalIR s0).M := inv_sem _ wf_parseFinalIR h0
  have ho1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).o = #[] :=
    (parseFinalIR_o _ s0).trans ho0
  have hfK := (parseFinalIR_flags c π L hπ s0 h0).1
  rw [program, semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at h1 ho1 hfK
  have hk0 : rd s1.M rIsK = 0 := by
    by_contra hne
    have hs := hfK.mp hne
    rw [hW] at hs; cases hs
  rw [ite_eq_left hk0, wIR_sem _ s1 h1 (by rw [hw]; omega), ho1, hw, WitnessSending.decode]
  congr 1
  refine List.ext_getElem (by
    simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
    rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
  simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
  exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)

include ok in
theorem computes (A : Digest → Digest → Signed → Bool) :
    Computes (machine terminal) (extractor terminal A) XB.fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := halts terminal ok c π L h1 h2 h3
  have hwf := wf_program ok.wf decOk4_main.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; decide) hwf ho
  by_cases hS : isS π = true
  · rw [extractor, ite_eq_left hS, ite_eq_left ⟨h1, h2, h3⟩, Eden, ← hd]
  · have hW : isS π = false := Bool.eq_false_iff.mpr hS
    rw [extractor, ite_eq_right hS,
      ← witness_den terminal c π L (lt_of_le_of_lt h1 (by unfold outCap; decide)) hW, Eden, ← hd]

theorem witness_branch (A : Digest → Digest → Signed → Bool) (c : Digest) (π : Proof) (L : Log)
    (hW : isS π = false) : extractor terminal A c π L = RecursionFast.WitnessSending.decode π := by
  simp [extractor, hW]

end

theorem terminal_den (decB dec4 : XIR) {c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hB : Lvm6.Cert.isB π = true) (hpos : 0 < π.size)
    (hπ64 : π.size < 2 ^ 64) :
    Eden XB.mem6B mpwX (program decB dec4) c π L =
      decodeWit (semXIR (extractorInput c π L).toArray decB
        (initStFinal (extractorInput c π L))).o.toList := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  rw [Eden, den, initStFinal]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0
  obtain ⟨hfK, hfB, hfSz⟩ := parseFinalIR_flags c π L hπ64 s0 h0
  rw [program, semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at hfK hfB hfSz
  rw [semXIR_ite, ite_eq_right (hfK.mpr hS), semXIR_ite, ite_eq_right ((hfB hpos).mpr hB)]

theorem inner_den (decB dec4 : XIR) {c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hB : Lvm6.Cert.isB π = false) (hpos : 0 < π.size)
    (hπ64 : π.size < 2 ^ 64) :
    Eden XB.mem6B mpwX (program decB dec4) c π L =
      decodeWit (semXIR (extractorInput c π L).toArray dec4
        (initStFinal (extractorInput c π L))).o.toList := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  rw [Eden, den, initStFinal]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0
  obtain ⟨hfK, hfB, -⟩ := parseFinalIR_flags c π L hπ64 s0 h0
  rw [program, semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at hfK hfB
  have hb0 : rd s1.M rIsB = 0 := by
    by_contra hne
    have hbt := (hfB hpos).mp hne
    rw [hB] at hbt; cases hbt
  rw [semXIR_ite, ite_eq_right (hfK.mpr hS), semXIR_ite, ite_eq_left hb0]
end Packed674.Machine

end ScopePackedMachine
