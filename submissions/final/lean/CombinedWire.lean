import CombinedEnd
import Subfield32TwinVTwBFast
import CompactBCert
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
namespace Lvm6.CombinedWire
open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if flagB = true then
    if π.size ∈ sizesBC then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B) (Lvm6.Subfield32.Fast.FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

/-- **The deployed compact Shape-B verifier** (`expandFront` fixes header word `b = 1` unconditionally). -/
def VSBcompact : Lvm.T.SProg := Lvm6.CombinedWire.VSBcompactRaw

/-! ## 1. Guard-off rejection -/

theorem VSBcompact_off (h : ¬ V.guard6 = true) : Lvm6.CombinedWire.VSBcompact = W.VSoff := by
  funext vk c π
  have hfl : flagB = false := by
    unfold flagB
    cases hg : V.guard6
    · rfl
    · exact (h hg).elim
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw W.VSoff
  simp [hfl]

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw
  generalize (Lvm6.Subfield32.Fast.FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) = F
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

open LeanVM.Parameters Lvm.FS Lvm.FST Lvm.Replay Lvm6.Cert in
theorem combined_schemeBU_eq (Φ : Phases) (vk : Digest) (hcap : PhBTab.capInB = true) (c : Digest) (π : Proof)
    (hb : (Lvm.u64At π 8 == 1) = true) :
    VT (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.VB.ok₂ vk)) (fun _ => true) c π =
      VT (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂) (fun _ => true) c π := by
  refine V_schemeBU_T_gen Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.VB.ok₂ vk) c π fun x body e => ?_
  have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [Lvm6.Cert.hdr6_some e, Lvm6.VB.u64At_take]
  unfold Lvm6.VB.ok₂
  rw [hcap, hb', hb, Bool.true_and, Bool.true_and]

/-- **Main truncated replay theorem for `Lvm6.CombinedWire.VSBcompact`**: every proof accepted by `Lvm6.CombinedWire.VSBcompact` on log `L`
has one of the sizes `sizesBC` and yields a canonical expanded `front` and unpacked `raw` proof of size
`pzB` sharing the exact same 4 front segments and accepted by `Lvm.FST.VT (schemeBU ...)` on `L`. -/
theorem VSBcompact_replaysT (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true) :
    π.size ∈ sizesBC ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.FST.VT (Cert.schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.VB.ok₂ vk)) (fun _ => true) c raw).runLog L = some true := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw at hacc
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
          have h := verifyCompactWith_replays L (Lvm6.Subfield32.Fast.FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep) vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hf' : (guard6 && PhBTab.capInB && regChkB base6.Ti) = true := hfl
          simp only [Bool.and_eq_true] at hf'
          have hFBeq : Lvm6.Subfield32.Fast.FBcB iBfast (base6.P.eval11 plan10 plan11) tyFfastB pwSdep = Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep := by
            rw [eval11_plans]
            have e1 : Lvm6.Subfield32.Fast.FBcB iBfast base6.P.eval8 tyFfastB pwSdep = Lvm6.Subfield32.Fast.FBc iBdep base6.P.eval8 tyFfast := by
              rw [Lvm6.Subfield32.Fast.FBcB_eq iBfast base6.P.eval8 tyFfastB pwSdep (by rw [iBfast_eq]; exact pwSdep_f),
                  iBfast_eq, tyFfastB_eq]
            rw [e1]
            funext π' acc
            exact Lvm6.Subfield32.Fast.FBc_eq iBdep tyCdep (maokB iBdep) base6.P.eval8 (instOkB_dep hf'.1.1) tyFfast
              (fun x o => by rw [tyFfast, claimsBFF6_eq hf'.2, claimsBFF_eq base6.Ti (instOkB_dep hf'.1.1 x).str hf'.2]; exact tyFdep_dec x o) π' acc
          have hspec : (VS6MT Cert.magicB (toVB P17B) (Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep) vk c dec.1).runLog L = some true := by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [VS6MT_eq Cert.magicB (toVB P17B) vk (fun x acc => V.replay (Lvm6.Subfield32.Snd.P₂ x) acc.reverse)
            (Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep) (fun _ _ => rfl)] at hspec
          rw [combined_schemeBU_eq Φ vk hf'.1.2 c dec.1 h.2.2.2.2.1]
          exact replay_refinesMT Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂ L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

/-- The deployed subfield terminal verifier rejects any input of at least 64 KiB. -/
theorem rejectOversize64 (vk c : Digest) (π : Proof) (h : 64 * 1024 ≤ π.size) :
    Lvm6.CombinedWire.VSBcompact vk c π = .ret false := by
  have hsize : π.size ∉ sizesBC := fun hs => Nat.not_lt.mpr h (hardCap64 _ hs)
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw
  split <;> simp [hsize]

/-- The deployed subfield terminal verifier rejects any input above 63,848 bytes. -/
theorem rejectOversize63848 (vk c : Digest) (π : Proof) (h : 63849 ≤ π.size) :
    Lvm6.CombinedWire.VSBcompact vk c π = .ret false := by
  have hsize : π.size ∉ sizesBC := fun hs => by have := hardCap63848 _ hs; omega
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw
  split <;> simp [hsize]

end Lvm6.CombinedWire
