-- Deployed compact Shape-B verifier `VSBcompact` (`A3b-W6+7A`: `M = 21` / `M_32 = 22`, `26x25x24-MCHG23`,
-- Dynamic-`pL` exact payload range `isSizeBC`, `DirectDot8` `FBcBD`, bipartite MCHG `VBip`):
-- guard-off rejection (`VSBcompact_off`, `VSBcompact_off_leaf`), query cap (`queries_VSBcompact`),
-- scheme congruence (`combined_schemeBU_eq`), and replay refinement (`VSBcompact_replays`).
import CombinedEnd
import Subfield32TwinVTwBFast
import CompactBCert

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000

namespace Lvm6.CombinedWire

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V

/-- Cross-circuit `plain6 ∩ plainL` `LoPat2L` reuse map (`3,712 / 6,354` = `58.4%` identical patterns), built & checked once at startup. -/
def plainLeafReuseMap : Array ℕ := buildReuseMap plainPlan2L6.loPats plainPlan2LLeaf.loPats
def plainLeafReuseOk : Bool := reuseMapOk plainPlan2L6.loPats plainPlan2LLeaf.loPats plainLeafReuseMap

/-- Shared union of deduplicated kernel-table indices for `phiPlainNoGK6` and `phiPlainNoGKLeaf` (built once at startup). -/
def ksPlainNoGKPair : PTKs := PTKs.merge ksPlainNoGK6 (PT.ksOf phiPlainNoGKLeaf)

/-- Shared-context single-pass `γ`-weighted evaluation of BOTH `Φ_{Q0}` and `Φ_{Q1}` at the same 41-var
point `rxy`, building `mkPaired2LFaCtx rxy` & `PTTabs` ONCE and reusing `plain6 ∩ plainL` `loVals` (`58.4%` hit rate). -/
def phiFastPairG (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 × Lvm.FE2 :=
  if rxy.length == 41 && fast2LOk6 && fast2LOkLeaf then
    let g2 := mulE γ γ
    let at4 : Array Lvm.FE2 := #[1, γ, g2, g2]
    let fa : ℕ → Lvm.FE2 := fun o => if h : o < 4 then at4[o] else at4.getD (o % 4) 0
    let ctx := mkPaired2LFaCtx rxy
    let tabs := mkPTTabs ksPlainNoGKPair ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
    let loValsPlain6 := Array.ofFn (n := plainPlan2L6.loPats.size) fun i =>
      prepareGatherFactor (evalLoPat ctx.wLoPlain plainPlan2L6.loPats[i.1])
    let loValsPlainLeaf :=
      if plainLeafReuseOk then buildLoValsReuse ctx.wLoPlain plainPlan2LLeaf.loPats plainLeafReuseMap loValsPlain6
      else Array.ofFn (n := plainPlan2LLeaf.loPats.size) fun i =>
        prepareGatherFactor (evalLoPat ctx.wLoPlain plainPlan2LLeaf.loPats[i.1])
    (evalPaired2LFaCtxSharedWithLoTabs phiPlainNoGK6 phiPlainGK6 plainPlan2L6 phiEven6 evenPlan2L6
       phiOdd6 diagGroups6 fa ctx tabs loValsPlain6,
     evalPaired2LFaCtxWithLoTabs phiPlainNoGKLeaf phiPlainGKLeaf plainPlan2LLeaf phiEvenLeaf evenPlan2LLeaf
       phiOddLeaf phiOdd1Leaf oddPlan2LLeaf odd1Plan2LLeaf diagGroupsLeaf fa ctx tabs loValsPlainLeaf)
  else
    (phiFast6G γ rxy, phiFastLeafG γ rxy)

private theorem pt_noGK_okB_pair (P : PT) (h : P.okB = true) : ({ P with gk := #[] } : PT).okB = true := by
  simp only [PT.okB, PT.kok, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, ⟨⟨⟨h.2.1.1.1, h.2.1.1.2⟩, by simp⟩, h.2.2⟩⟩

theorem phiFastPairG_eq (γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    phiFastPairG γ rxy = (phiG4F phiFast6 γ rxy, phiG4F phiFastLeaf γ rxy) := by
  have hpair : phiFastPairG γ rxy = (phiFast6G γ rxy, phiFastLeafG γ rxy) := by
    unfold phiFastPairG phiFast6G phiFastLeafG evalPaired2LFa evalPaired2LFaShared
      evalPaired2LFaCtx evalPaired2LFaCtxShared
    by_cases h1 : (rxy.length == 41) = true <;> by_cases h2 : fast2LOk6 = true <;>
      by_cases h3 : fast2LOkLeaf = true
    · simp only [h1, h2, h3, Bool.and_self, ↓reduceIte]
      have hlen : rxy.length = 41 := by simpa using h1
      have hok6 : phiPlainNoGK6.okB = true := by
        simp only [fast2LOk6, Bool.and_eq_true] at h2
        exact pt_noGK_okB_pair phiPlainTable6 h2.1.1.1.1.2
      have hokL : phiPlainNoGKLeaf.okB = true := by
        simp only [fast2LOkLeaf, Bool.and_eq_true] at h3
        exact pt_noGK_okB_pair phiPlainTableLeaf h3.1.1.1.1.1.1.1.2
      rw [evalPaired2LFaCtxSharedWithLoTabs_eq phiPlainNoGK6 hok6 ksPlainNoGKPair,
        evalPaired2LFaCtxWithLoTabs_eq phiPlainNoGKLeaf hokL ksPlainNoGKPair]
      · by_cases hr : plainLeafReuseOk = true
        · simp only [hr, ↓reduceIte]
          rw [buildLoValsReuse_eq _ _ _ _ hr]
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      · exact hlen
      · exact hlen
    all_goals simp [h1, h2, h3]
  rw [hpair, phiFast6G_eq, phiFastLeafG_eq]
  rfl

def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if V.flagB = true then
    if isSizeBC π.size = true then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B)
          (Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFastPairG) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

/-- **The deployed compact Shape-B verifier** (`expandFront` fixes header word `b = 1` unconditionally). -/
def VSBcompact : Lvm.T.SProg := Lvm6.CombinedWire.VSBcompactRaw

/-! ## 1. Guard-off rejection & query cap -/

theorem VSBcompact_off (h : ¬ V.guard6 = true) : Lvm6.CombinedWire.VSBcompact = W.VSoff := by
  funext vk c π
  have hfl : V.flagB = false := by
    unfold V.flagB
    cases hg : V.guard6
    · rfl
    · exact (h hg).elim
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw W.VSoff
  simp [hfl]

theorem VSBcompact_off_leaf (h : ¬ Lvm6.Leaf.Asm.guardLeaf = true) : Lvm6.CombinedWire.VSBcompact = W.VSoff := by
  funext vk c π
  have hfl : V.flagB = false := by
    unfold V.flagB
    cases hg : Lvm6.Leaf.Asm.guardLeaf
    · simp
    · exact (h hg).elim
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw W.VSoff
  simp [hfl]

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw
  generalize (Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFastPairG) = F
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

/-! ## 2. Direct `Lvm.Bip.VBip` congruence & replay theorem -/

open LeanVM.Parameters Lvm.FS Lvm.Replay Lvm6.Cert in
theorem combined_schemeBU_eq (Φ : Phases) (vk : Digest) (c : Digest) (π : Proof)
    (hb : (Lvm.u64At π 8 == 1) = true) :
    Lvm.Bip.VBip (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)) (fun _ => .mchg) c π =
      Lvm.Bip.VBip (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂) (fun _ => .mchg) c π := by
  unfold Lvm.Bip.VBip
  have hhdr : (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).hdr π =
      (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).hdr π := rfl
  rw [hhdr]
  rcases e : (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).hdr π with _ | ⟨x, body⟩
  · rfl
  · dsimp only
    have hx : x = π.data.toList.take 824 := Lvm6.Cert.hdr6_some e
    have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [hx, Lvm6.Subfield32.Snd.u64At_take]
    have hok : Lvm6.Subfield32.Snd.ok₂ vk c x =
        hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ := by
      unfold Lvm6.Subfield32.Snd.ok₂
      rw [hb', hb, Bool.true_and]
    have hpre : (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).preOk c x =
        (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).preOk c x := by
      show (Lvm6.Subfield32.Snd.ok₂ vk c x && decide (32 + (enc6 x).length ≤ queryCap)) =
        (hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ &&
          decide (32 + (enc6 x).length ≤ queryCap))
      rw [hok]
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      refine Lvm.Bip.runWBip_congr (S := (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).atS x)
        (T := (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).atS x)
        (funext fun n => Nat.max_eq_right (V.rwOf_pos (sched6B P17B) n)) rfl rfl rfl rfl rfl .mchg _ _ _ _ _ _
    · rfl

/-- **Main replay theorem for `Lvm6.CombinedWire.VSBcompact`**: every proof accepted by `VSBcompact` on log `L`
has `isSizeBC π.size = true` and yields a canonical expanded `front` and unpacked `raw` proof of size
`pzB` sharing the exact same 4 front segments and accepted by `Lvm.Bip.VBip (schemeBU ...) (fun _ => .bip224)` on `L`. -/
theorem VSBcompact_replays (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (Lvm6.CombinedWire.VSBcompact vk c π).runLog L = some true) :
    isSizeBC π.size = true ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.Bip.VBip (Cert.schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk))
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
            (Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFastPairG) vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hf' : (guard6 && Lvm6.Leaf.Asm.guardLeaf && regChkB base6.Ti Lvm6.Leaf.Asm.tiLeaf) = true := hfl
          simp only [Bool.and_eq_true] at hf'
          have hFBeq : Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFastPairG =
              Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep := by
            have e1 : Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFastPairG =
                Lvm6.Subfield32.Fast.FBc iBdep phiFast6 phiFastLeaf tyFfast := by
              rw [Lvm6.Subfield32.Fast.FBcBD_eq iBfast phiFast6 phiFastLeaf phiFastPairG phiFastPairG_eq,
                  iBfast_eq, tyFfastB_eq]
            rw [e1]
            funext π' acc
            exact Lvm6.Subfield32.Fast.FBc_eq iBdep tyCdep (maokB iBdep) phiFast6 phiFastLeaf
              (instOkB_dep_fast hf'.1.1 hf'.1.2) tyFfast
              (fun x o => by
                rw [tyFfast, claimsBFF_eq base6.Ti Lvm6.Leaf.Asm.tiLeaf
                  (instOkB_dep_fast hf'.1.1 hf'.1.2 x).str0 (instOkB_dep_fast hf'.1.1 hf'.1.2 x).str1 hf'.2]
                exact tyFdep_dec x o)
              π' acc
          have hspec : (Lvm.Bip.VS6MBip Cert.magicB (toVB P17B)
              (Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep) vk c dec.1).runLog L = some true := by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [Lvm.Bip.VS6MBip_eq Cert.magicB (toVB P17B) vk
            (fun x acc => V.replay (Lvm6.Subfield32.Snd.P₂ x) acc.reverse)
            (Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep) (fun _ _ => rfl)] at hspec
          rw [combined_schemeBU_eq Φ vk c dec.1 h.2.2.2.2.1]
          exact Lvm.Bip.replay_refinesMBip Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂ L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

end Lvm6.CombinedWire
