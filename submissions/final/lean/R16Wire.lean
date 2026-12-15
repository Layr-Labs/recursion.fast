-- CryptoOps H19 specialization of ArthurOstapenko #229 R16Wire.
-- Abstract only the deployment-specific guard and final fold over #229's compact reader.
import R16Fold
import CombinedFollow
import CompactBVerify
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
namespace Lvm6.H19.Wire
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
open LeanVM.Parameters Lvm.FS Lvm.Bip Lvm.Replay
open LeanVM.Protocol.Compile (VerifierProgram)
variable (flag : Bool) (F : ByteArray → List NV → Bool)
def run : Lvm.T.SProg := fun vk c π =>
  if flag = true then
    if π.size ∈ sizesBC then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B) F vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

theorem disabled (h : flag = false) : run flag F = W.VSoff := by
  funext vk c π
  simp [run, h, W.VSoff]

theorem failed_decode (vk c : Digest) (π : Proof) (h : expandFront π = none) :
    run flag F vk c π = .ret false := by
  unfold run
  split <;> simp [h]

theorem query_bound (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((run flag F vk c π).queries H).length ≤ qVlvm := by
  unfold run
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_le H front (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17B))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes π.size, 0⟩, #[]⟩
              (finishC front F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2 := qSchedC_P17B
            change ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedC (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]

/-- Word `b` of the header bytes is the proof's. -/
theorem u64At_take (π : Proof) : Lvm.u64At ⟨(π.data.toList.take 824).toArray⟩ 8 = Lvm.u64At π 8 := by
  rw [Node.u64At_le8, Node.u64At_le8]
  show Q.le8 (π.data.toList.take 824) 8 = Q.le8 π.data.toList 8
  unfold Q.le8
  congr 1
  apply List.map_congr_left
  intro t ht
  have : t < 8 := List.mem_range.1 ht
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 8 + t < 824 by omega, if_true]

def pre (guard : Bool) (vk : Digest) (c : Digest) (x : List UInt8) : Bool :=
  guard && (Lvm.u64At ⟨x.toArray⟩ 8 == 1) &&
    V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c ⟨x.toArray⟩

variable (P : List UInt8 → VerifierProgram Bool)
open LeanVM.Parameters Lvm.FS Lvm.Bip Lvm.Replay Lvm6.Cert in
theorem scheme_eq (Φ : Phases) (vk : Digest) (hcap : flag = true) (c : Digest) (π : Proof)
    (hb : (Lvm.u64At π 8 == 1) = true) :
    VBip (schemeBU Φ vk P (pre flag vk)) (fun _ => .bip224) c π =
      VBip (schemePM Cert.magicB (toVB P17B) vk P) (fun _ => .bip224) c π := by
  refine V_schemeBU_Bip_gen Φ vk P (pre flag vk) c π fun x body e => ?_
  have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [Lvm6.Cert.hdr6_some e, u64At_take]
  unfold pre
  rw [hcap, hb', hb, Bool.true_and, Bool.true_and]

theorem replays (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (refinement : flag = true → ∀ b acc, F b acc =
      V.replay (P ((bl b).take (V.hdrLen (toVB P17B)))) (acc.map (NV.val b)).reverse)
    (hacc : (run flag F vk c π).runLog L = some true) :
    flag = true ∧ π.size ∈ sizesBC ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.Bip.VBip (Cert.schemeBU Φ vk P (pre flag vk)) (fun _ => .bip224) c raw).runLog L = some true := by
  unfold run at hacc
  split at hacc
  · rename_i hfl
    split at hacc
    · rename_i hszπ
      cases hexp : expandFront π with
      | none => rw [hexp] at hacc; simp [OProg.runLog] at hacc
      | some front =>
        rw [hexp] at hacc
        dsimp only at hacc
        rw [OProg.runLog_bind] at hacc
        obtain ⟨res, hver, hret⟩ := Option.bind_eq_some_iff.mp hacc
        simp only [OProg.runLog, Option.some.injEq] at hret
        cases res with
        | none => cases hret
        | some dec =>
          have h := verifyCompactWith_replays L F vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨hfl, hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩

          have hspec := h.2.2.2.2.2
          rw [VS6MBip_eq Cert.magicB (toVB P17B) vk (fun x acc => V.replay (P x) acc.reverse)
            F (refinement hfl)] at hspec
          rw [scheme_eq flag P Φ vk hfl c dec.1 h.2.2.2.2.1]
          exact replay_refinesMBip Cert.magicB (toVB P17B) vk P L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

open Lvm6.H19.Deploy
open Lvm6.H19.Fold (valid finish program specInst ty)
open LeanVM.Protocol.Whir.Sound
open Lvm6.XB (tPB)

-- The runner selects the same decoded H19 object for the static test and the verifier.
def choose : Option Payload → Lvm.T.SProg
  | none => W.VSoff
  | some d => run (valid d) (finish d)

def terminal := choose actual

theorem choose_off (d : Payload) (h : valid d = false) : choose (some d) = W.VSoff :=
  disabled _ _ h

theorem choose_queries (o : Option Payload) (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((choose o vk c π).queries H).length ≤ qVlvm := by
  cases o with
  | none => simp [choose,W.VSoff,OProg.queries]
  | some d => exact query_bound _ _ H vk c π

theorem accepted (o : Option Payload) (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (choose o vk c π).runLog L = some true) :
    ∃ d, o = some d ∧ valid d = true ∧ π.size ∈ sizesBC ∧
      ∃ front raw : Proof, expandFront π = some front ∧ isS raw = true ∧ Cert.isB raw = true ∧
        raw.size = XB.pzB ∧ FrontMatches front raw ∧
        (Lvm.Bip.VBip (Cert.schemeBU Φ vk (program d) (pre (valid d) vk)) (fun _ => .bip224) c raw).runLog L =
          some true := by
  cases o with
  | none => simp [choose, W.VSoff, OProg.runLog] at hacc
  | some d =>
    exact ⟨d,rfl,replays (valid d) (finish d) (program d) Φ L vk c π (Fold.refinement d) hacc⟩

theorem follows (d : Payload) (x : List UInt8) :
    Follows (program d x) (opsOf (levsB P17B) (sched6B P17B)) :=
  Subfield32.Snd.progB_follows _ _ _

structure QLenAll (P : List UInt8 → VerifierProgram Bool) : Prop where
  q : ∀ x, QLen XB.tPB (P x)

open Lvm6.Subfield32.Snd in
theorem qlenAll_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) :
    QLenAll (Lvm6.Subfield32.SpecB.progB iB tyC) := ⟨fun x => by
  unfold Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  have hc := qlen_commitB
  have hs := qlen_spongeB
  have ht := qlen_typedB
  have hr := qlen_ringB
  have hw := qlen_whirPB
  generalize Ty.phiVarsE = n
  exact QLen.bind' (qlen_e2Reads n) fun _ ↦ QLen.bind' hc fun _ ↦ QLen.bind' hs fun _ ↦
    QLen.bind' (ht _ _ _ _ _ _) fun _ ↦ QLen.bind' (qlen_require _) fun _ ↦
      QLen.bind' (hr _ _ _) fun _ ↦ hw _⟩

theorem qlen (d : Payload) : QLenAll (program d) :=
  qlenAll_progB (specInst d) (ty d)

theorem static (d : Payload) (h : valid d = true) (x : Hdr) :
    PhB.StaticB (specInst d x).Ti (specInst d x).tabs (specInst d x).acc := by
  have g := (bound d (Fold.parts h).1).1
  refine ⟨?_, ⟨g.layout,g.one⟩,g.maps,V.accFix_len x⟩
  have sub : ∀ t ∈ d.ti.mbT, t.τ ≤ Node.Mb.mbτMax := by
    rw [Payload.ti, Node.R14.copyTables24 d.lay]
    exact Node.R14.mbTOf24_τ (Node.R14.mbPar24 d.lay) (Node.R14.pairFst (Node.R14.copyWords24 d.lay))
      (Node.R14.pairSnd (Node.R14.copyWords24 d.lay))
  intro t ht
  rcases List.mem_append.mp ht with h | h <;>
  · obtain ⟨t0,h0,rfl⟩ := List.mem_map.mp h
    exact (sub t0 h0).trans (by decide)

open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Subfield32.Snd
noncomputable def terminalSpec (d : Payload) (h : valid d = true) (x : List UInt8) :
    Spec (program d x) (fun l => l = []) (fun b l => b = true →
      ExtB (specInst d (hdrView P17B x)) l ∧ RGB l) Params17BS.εIB_enn 0 0 :=
  specB (specInst d) x (static d h _)

#print axioms accepted
#print axioms choose_queries
#print axioms follows
#print axioms qlen
#print axioms static
#print axioms terminalSpec
end Lvm6.H19.Wire
