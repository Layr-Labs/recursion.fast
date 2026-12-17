-- Deployed compact Step-16 `1-SP` (`0x03`, `T0-3L-S6D4-Mid`, `M_32 = 21`, `ht = [25, 24, 24]`)
-- + `VInner4` (`0x02`, `Leaf4`/`Pure4`) unified verifier (`VSBcompact`, `VScFinal`):
-- query cap (`queries_VSBcompact`, `queries_VScFinal`), `schemeB16` congruence, and replay refinement
-- (`VSBcompact_replays`). ZERO legacy 3L / P17 / Pure-Leaf_16 imports!
import CombinedEnd
import Subfield32TwinVTwBFast
import CompactBCert
import Lvm6Inner4Node

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000

namespace Lvm6.CombinedWire

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
open Lvm6.Inner4Ary (VInner4Fast guardGate4 VInner4Fast_queries_le_qVlvm)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 guardInner4All)
open Lvm6.Inner4Ary.Node (FInner4Concrete ksRegAffInner4B)

def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if V.flagB = true then
    if isSizeBC π.size = true then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B)
          (Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

/-- **The deployed compact Step-16 `1-SP` verifier** (`0x03`, DIET-Wire v2 + MCHG-Merkle + `DirectDot7`). -/
def VSBcompact : Lvm.T.SProg := Lvm6.CombinedWire.VSBcompactRaw

/-- **The unified 2-format S-proof verifier (`0x03` Step-16 `VSBcompact` + `0x02` Steps `1..15` `VInner4Fast`)**. -/
def VScFinal : Lvm.T.SProg := fun vk c π =>
  if Lvm6.Cert.isB π then VSBcompact vk c π
  else VInner4Fast (guardGate4 FInner4Concrete) vk c π

theorem VScFinal_isB (vk c : Digest) (π : Proof) (h : Lvm6.Cert.isB π = true) :
    VScFinal vk c π = VSBcompact vk c π := by
  simp [VScFinal, h]

theorem VScFinal_notB (vk c : Digest) (π : Proof) (h : Lvm6.Cert.isB π = false) :
    VScFinal vk c π = VInner4Fast (guardGate4 FInner4Concrete) vk c π := by
  simp [VScFinal, h]

/-! ## 1. Query caps (`queries_VSBcompact`, `queries_VScFinal`) -/

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw
  generalize (Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG) = F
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
            have h2 := qSchedCB_P17B
            change ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedCB (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]

theorem queries_VScFinal (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VScFinal vk c π).queries H).length ≤ qVlvm := by
  unfold VScFinal
  split
  · exact queries_VSBcompact H vk c π
  · exact VInner4Fast_queries_le_qVlvm (guardGate4 FInner4Concrete) H vk c π

/-! ## 2. Direct `Lvm.Bip.VBip` congruence & replay theorem for `schemeB16` -/

open LeanVM.Parameters Lvm.FS Lvm.Replay Lvm6.Cert in
theorem combined_schemeB16_eq (vk : Digest) (c : Digest) (π : Proof)
    (hB : Lvm6.Cert.isB π = true) (hb : (Lvm.u64At π 8 == 1) = true) :
    Lvm.Bip.VBip (Lvm6.Subfield32.Snd.schemeB16 vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk))
      (fun _ => .mchg) c π =
      Lvm.Bip.VBip (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂) (fun _ => .mchg) c π := by
  unfold Lvm.Bip.VBip
  have hhdr : (Lvm6.Subfield32.Snd.schemeB16 vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).hdr π =
      (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).hdr π :=
    Lvm6.Subfield32.Snd.hdr_schemeB16_isB vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk) hB
  rw [hhdr]
  rcases e : (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).hdr π with _ | ⟨x, body⟩
  · rfl
  · dsimp only
    have hx : x = π.data.toList.take 840 := by
      have he : V.hdr6 (toVB P17B) π = some (x, body) := e
      unfold V.hdr6 at he
      split at he
      · exact (Prod.mk.inj (Option.some.inj he)).1.symm
      · cases he
    have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [hx, Lvm6.Subfield32.Snd.u64At_take]
    have hok : Lvm6.Subfield32.Snd.ok₂ vk c x =
        hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ := by
      unfold Lvm6.Subfield32.Snd.ok₂
      rw [hb', hb, Bool.true_and]
    have hpre : (Lvm6.Subfield32.Snd.schemeB16 vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).preOk c x =
        (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).preOk c x := by
      show (Lvm6.Subfield32.Snd.ok₂ vk c x && decide (32 + (enc6 x).length ≤ queryCap)) =
        (hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ &&
          decide (32 + (enc6 x).length ≤ queryCap))
      rw [hok]
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      refine Lvm.Bip.runWBip_congr
        (S := (Lvm6.Subfield32.Snd.schemeB16 vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).atS x)
        (T := (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).atS x)
        rfl rfl rfl rfl rfl rfl .mchg _ _ _ _ _ _
    · rfl

/-- **Main replay theorem for `Lvm6.CombinedWire.VSBcompact`**: every proof accepted by `VSBcompact` on log `L`
has `V.flagB = true`, `isSizeBC π.size = true`, and yields a canonical expanded `front` and unpacked `raw`
proof of size `pzB` sharing the exact same 4 front segments and accepted by
`Lvm.Bip.VBip (schemeB16 vk P₂ (ok₂ vk)) (fun _ => .mchg)` on `L`. -/
theorem VSBcompact_replays (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true) :
    V.flagB = true ∧ isSizeBC π.size = true ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Lvm6.Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.Bip.VBip (Lvm6.Subfield32.Snd.schemeB16 vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk))
          (fun _ => .mchg) c raw).runLog L = some true := by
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
          have h := verifyCompactWith_replays L
            (Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG) vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨hfl, hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hf' : (guardInner4All && ksRegAffInner4B &&
              regChkB tiPure4 tiLeaf4Copy1 &&
              ksConstChkB tiPure4 && ksConstChkB tiLeaf4Copy1 &&
              regBoundsChkB 0 tiPure4 && regBoundsChkB 1 tiLeaf4Copy1) = true := hfl
          simp only [Bool.and_eq_true] at hf'
          obtain ⟨⟨⟨⟨⟨⟨hGuard, _⟩, hReg⟩, hKc0⟩, hKc1⟩, _⟩, _⟩ := hf'
          have hFBeq : Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG =
              Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep := by
            have e1 : Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG =
                Lvm6.Subfield32.Fast.FBc iBdep phiFastPure4 phiFastLeaf4 tyFfast := by
              rw [Lvm6.Subfield32.Fast.FBcBDPair_eq iBfast phiFastPure4 phiFastLeaf4
                    phiFastInner4Pair phiFastInner4PairG
                    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
                    phiFastInner4Pair_eq
                    (fun γ rxy => by rw [phiFastInner4PairG_eq, phiFastPure4G_eq, phiFastLeaf4G_eq]; rfl),
                  iBfast_eq, tyFfastB_eq]
            rw [e1]
            funext π' acc
            exact Lvm6.Subfield32.Fast.FBc_eq iBdep tyCdep (maokB iBdep) phiFastPure4 phiFastLeaf4
              (instOkB_dep_fast hGuard hKc0 hKc1) tyFfast
              (fun x o => by
                rw [tyFfast, claimsBFF_eq tiPure4 tiLeaf4Copy1 hReg]
                exact tyFdep_dec x o)
              π' acc
          have hspec : (Lvm.Bip.VS6MBip Lvm6.Cert.magicB (toVB P17B)
              (Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep) vk c dec.1).runLog L = some true := by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [Lvm.Bip.VS6MBip_eq Lvm6.Cert.magicB (toVB P17B) vk
            (fun x acc => V.replay (Lvm6.Subfield32.Snd.P₂ x) acc.reverse)
            (Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep) (fun _ _ => rfl)] at hspec
          rw [combined_schemeB16_eq vk c dec.1 h.2.1 h.2.2.2.2.1]
          exact Lvm.Bip.replay_refinesMBip Lvm6.Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂ L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

end Lvm6.CombinedWire
