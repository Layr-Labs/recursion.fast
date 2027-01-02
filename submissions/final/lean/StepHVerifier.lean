-- Modified by the submitting authors to adapt the verifier and prove the optimized decision equal to the specification.
import HPQ2VS
import StepHCore

/-! Step H on P1a. The parametric opening, decision and compact replay are carried
from the parent HPQ2Core and HPQ2VS modules. The two-tree opening follows below. -/
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

namespace Lvm6.KBB.Four
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6.Ty Lvm6.ProgB Lvm6.Subfield32.Snd Lvm6.Subfield32.Deployed Lvm6.Whir
open scoped ENNReal

/-- `KBB.Four.rest` with the level-2 opening `Pw` in place of `whirPB`. -/
noncomputable def restW (Pw : StackClaim6 → VerifierProgram Bool) (Ti : TInst6) (x : Hdr) (y : E2)
    (c0 c1 : StackClaim6) : VerifierProgram Bool :=
  openingPhase Ti x y >>= fun o ↦
    ringPhaseB P17B o.1 (c0 :: c1 :: o.2) >>= fun cl ↦ Pw cl

/-- `KBB.Four.prog` with the level-2 opening `Pw` in place of `whirPB`. -/
noncomputable def progW (Pw : StackClaim6 → VerifierProgram Bool) (Ti : TInst6) (bytes : List UInt8) :
    VerifierProgram Bool :=
  e2Read >>= fun y ↦ commitB >>= fun c ↦ restW Pw Ti (hdrView P17B bytes) y c.1 c.2

end Lvm6.KBB.Four

namespace Lvm6.KBB.Four.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset

/-- **`fw` is a fast twin of the opening `Pw`** on every fast claim whose decoding is multiaffine in 22
variables (the leader's `tw_whirPB` is `OpenTwin whirPB fWhirPB`). -/
def OpenTwin (Pw : StackClaim6 → VerifierProgram Bool) (fw : (List FE2 → FE2) → FE2 → VF Bool) : Prop :=
  ∀ c : FClaim, c.dec.Multiaffine 22 → TwinF id (Pw c.dec) (fw c.f c.v)


/-- The leader's `simpleRest` with the fast opening `fw`. -/
def simpleRestW (fw : (List FE2 → FE2) → FE2 → VF Bool) (x : Hdr) (y : FE2) (c0 c1 : FClaim) : VF Bool :=
  VF.bind (fastPhase x y) fun o =>
  VF.bind (fRingPhaseB P17B o.1 (c0 :: c1 :: o.2)) fun cl => fw cl.f cl.v

/-- The leader's `simpleProgram` with the fast opening `fw`. -/
def simpleProgramW (fw : (List FE2 → FE2) → FE2 → VF Bool) (x : Hdr) : VF Bool :=
  VF.bind fReadF fun y => VF.bind fCommitB fun c => simpleRestW fw x y c.1 c.2


/-- **The fast spine is a twin of `progW Pw`** (the leader's `programTwin`, its opening twin a hypothesis). -/
theorem programTwinW {Pw : StackClaim6 → VerifierProgram Bool} {fw : (List FE2 → FE2) → FE2 → VF Bool}
    (hw : OpenTwin Pw fw) (hg : guard6 = true) (hc : regChkB base6.Ti = true) (xs : List UInt8) :
    TwinF id (progW Pw base6.Ti xs) (simpleProgramW fw (hdrView P17B xs)) := by
  unfold progW simpleProgramW
  refine tw_bind tw_e2Read fun y => tw_bindRA tw_commitB commitB_ma fun c hpair => ?_
  unfold restW simpleRestW
  refine tw_bindRA (phaseTwin hg hc _ _) (phaseMA _ _ _) fun o ho => ?_
  have hr := tw_ringPhaseB P17B o.1 (c.1 :: c.2 :: o.2)
  simp only [List.map_cons] at hr
  exact tw_bindRA hr (ringPhaseB_ma P17B _ _ ho.1 (batch_ma ho hpair.1 hpair.2)) fun cl hcl => hw cl hcl

/-- The replay decision of `progW Pw` (the leader's `decisionSpec` at `Pw`). -/
noncomputable def decisionSpecW (Pw : StackClaim6 → VerifierProgram Bool) (π : ByteArray) (acc : List NV) :
    Bool :=
  V.replay (progW Pw base6.Ti ((bl π).take (V.hdrLen (toVB P17B)))) (acc.map (NV.val π)).reverse

/-- **The fast decision with opening `fw`** (the leader's `decision` at `simpleProgramW fw`). -/
def decisionW (fw : (List FE2 → FE2) → FE2 → VF Bool) (π : ByteArray) (acc : List NV) : Bool :=
  match simpleProgramW fw (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **The fast decision is the replay decision** when `fw` is a fast twin of `Pw` (the leader's
`decisionOfProgram`). -/
theorem decisionW_eq {Pw : StackClaim6 → VerifierProgram Bool} {fw : (List FE2 → FE2) → FE2 → VF Bool}
    (hw : OpenTwin Pw fw) (hg : guard6 = true) (hc : regChkB base6.Ti = true) :
    decisionW fw = decisionSpecW Pw := by
  funext π acc
  unfold decisionW decisionSpecW
  rw [replay_eq, ← List.map_reverse, ← hdrBytesB_eq]
  have ht := programTwinW hw hg hc (hdrBytesB π) π acc.reverse
  revert ht
  generalize simpleProgramW fw (hdrView P17B (hdrBytesB π)) π acc.reverse = u
  generalize replayP (progW Pw base6.Ti (hdrBytesB π)) (acc.reverse.map (NV.val π)) = w
  intro ht
  cases ht with
  | none => rfl
  | some ht =>
    obtain ⟨hb, hr⟩ := ht
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hr
    subst hb hr
    cases b2 <;> rfl

end Lvm6.KBB.Four.Fast

namespace Lvm6.Whir.PQ.VS

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## The verifier -/

/-- **The compact shape-B verifier with decision `F`** (the leader's `VSBcompactRaw` with `decision := F`):
under the guard, a proof of admissible compact size whose front expands is walked by the compact driver at
`toVB P17B`, and `F` decides the transcript. -/
def VSPQWith (F : ByteArray → List NV → Bool) : Lvm.T.SProg := fun vk c π =>
  if V.flagB = true then
    if isSizeBC π.size = true then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B) F vk c front payload).bind fun res => .ret res.isSome
    else .ret false
  else .ret false


/-- **VS_off**: off the guard the verifier is `W.VSoff`. -/
theorem VSPQWith_off (F : ByteArray → List NV → Bool) (h : ¬ V.guard6 = true) : VSPQWith F = W.VSoff := by
  funext vk c π
  have hfl : V.flagB = false := by
    unfold V.flagB
    cases hg : V.guard6
    · rfl
    · exact (h hg).elim
  unfold VSPQWith W.VSoff
  simp [hfl]

/-- **hqVS**: the verifier's queries are within `qVlvm`, for every decision `F`. -/
theorem queries_VSPQWith (F : ByteArray → List NV → Bool) (H : ByteArray → Digest) (vk c : Digest)
    (π : Proof) : ((VSPQWith F vk c π).queries H).length ≤ qVlvm := by
  unfold VSPQWith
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
            change ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1
              ≤ qVlvm
            have h1' : ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedC (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]

/-! ## The replay -/

open LeanVM.Parameters Lvm.FS Lvm.Replay Lvm6.Cert in
/-- The leader's `combined_schemeBU_eq` for any shape-B program `P`. -/
theorem schemeBU_eqW (P : List UInt8 → VerifierProgram Bool) (Φ : Phases) (vk : Digest) (c : Digest)
    (π : Proof) (hb : (Lvm.u64At π 8 == 1) = true) :
    Lvm.Bip.VBip (schemeBU Φ vk P (Lvm6.Subfield32.Snd.ok₂ vk)) (fun _ => .mchg) c π =
      Lvm.Bip.VBip (schemePM Cert.magicB (toVB P17B) vk P) (fun _ => .mchg) c π := by
  unfold Lvm.Bip.VBip
  have hhdr : (schemeBU Φ vk P (Lvm6.Subfield32.Snd.ok₂ vk)).hdr π =
      (schemePM Cert.magicB (toVB P17B) vk P).hdr π := rfl
  rw [hhdr]
  rcases e : (schemePM Cert.magicB (toVB P17B) vk P).hdr π with _ | ⟨x, body⟩
  · rfl
  · dsimp only
    have hx : x = π.data.toList.take 824 := Lvm6.Cert.hdr6_some e
    have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [hx, Lvm6.Subfield32.Snd.u64At_take]
    have hok : Lvm6.Subfield32.Snd.ok₂ vk c x =
        hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ := by
      unfold Lvm6.Subfield32.Snd.ok₂
      rw [hb', hb, Bool.true_and]
    have hpre : (schemeBU Φ vk P (Lvm6.Subfield32.Snd.ok₂ vk)).preOk c x =
        (schemePM Cert.magicB (toVB P17B) vk P).preOk c x := by
      show (Lvm6.Subfield32.Snd.ok₂ vk c x && decide (32 + (enc6 x).length ≤ queryCap)) =
        (hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ &&
          decide (32 + (enc6 x).length ≤ queryCap))
      rw [hok]
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      refine Lvm.Bip.runWBip_congr (S := (schemeBU Φ vk P (Lvm6.Subfield32.Snd.ok₂ vk)).atS x)
        (T := (schemePM Cert.magicB (toVB P17B) vk P).atS x)
        (funext fun n => Nat.max_eq_right (V.rwOf_pos (sched6B P17B) n)) rfl rfl rfl rfl rfl .mchg _ _ _ _ _ _
    · rfl

/-- **The replay of `VSPQWith (decisionW fw)`** (the leader's `VSBcompact_replays`, at the program
`progW Pw base6.Ti` of an opening `Pw` that `fw` twins): every proof accepted on log `L` has an admissible
compact size and yields the canonical expanded `front` and the unpacked `raw` proof of size `pzB` sharing
its front segments, accepted by `VBip (schemeBU …)` of `progW Pw` on `L`. -/
theorem VSPQWith_replays {Pw : StackClaim6 → VerifierProgram Bool}
    {fw : (List FE2 → FE2) → FE2 → VF Bool} (hw : KBB.Four.Fast.OpenTwin Pw fw)
    (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (VSPQWith (KBB.Four.Fast.decisionW fw) vk c π).runLog L = some true) :
    SizeBC π.size ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.Bip.VBip (Cert.schemeBU Φ vk (KBB.Four.progW Pw V.base6.Ti) (Lvm6.Subfield32.Snd.ok₂ vk))
          (fun _ => .mchg) c raw).runLog L = some true := by
  unfold VSPQWith at hacc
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
            (KBB.Four.Fast.decisionW fw) vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨(isSizeBC_iff _).mp hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hf' : (guard6 && regChkB base6.Ti) = true := hfl
          simp only [Bool.and_eq_true] at hf'
          have hFBeq := KBB.Four.Fast.decisionW_eq hw hf'.1 hf'.2
          have hspec : (Lvm.Bip.VS6MBip Cert.magicB (toVB P17B)
              (KBB.Four.Fast.decisionSpecW Pw) vk c dec.1).runLog L = some true := by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [Lvm.Bip.VS6MBip_eq Cert.magicB (toVB P17B) vk
            (fun x acc => V.replay (KBB.Four.progW Pw V.base6.Ti x) acc.reverse)
            (KBB.Four.Fast.decisionSpecW Pw) (fun _ _ => rfl)] at hspec
          rw [schemeBU_eqW _ Φ vk c dec.1 h.2.2.2.2.1]
          exact Lvm.Bip.replay_refinesMBip Cert.magicB (toVB P17B) vk (KBB.Four.progW Pw V.base6.Ti) L c
            dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

end Lvm6.Whir.PQ.VS

namespace Lvm6.Whir.PQ.VS
open Finset

/-- The cube point `j` on `n` coordinates, in `E2` (bit `i` of `j` at coordinate `i`). -/
noncomputable def cubeE (n j : ℕ) : List LeanVM.Parameters.E2 := List.ofFn fun i : Fin n => if j.testBit i.1 then 1 else 0

theorem eqPt_append (a1 a2 b1 b2 : List LeanVM.Parameters.E2) (h : a1.length = b1.length) :
    Lvm6.eqPt (a1 ++ a2) (b1 ++ b2) = Lvm6.eqPt a1 b1 * Lvm6.eqPt a2 b2 := by
  unfold Lvm6.eqPt
  rw [List.zipWith_append h, List.prod_append]

theorem cubeE_lo (n j : ℕ) (hj : j < 2 ^ n) : cubeE (n + 1) j = cubeE n j ++ [0] := by
  unfold cubeE
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.testBit_eq_false_of_lt hj, Bool.false_eq_true, ↓reduceIte]

theorem cubeE_hi (n j : ℕ) (hj : j < 2 ^ n) : cubeE (n + 1) (2 ^ n + j) = cubeE n j ++ [1] := by
  unfold cubeE
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hj,
    Bool.not_false, ↓reduceIte]
  congr 1
  exact List.ofFn_inj.mpr (funext fun i => by simp only [Nat.testBit_two_pow_add_gt i.2])

theorem cubeE_length (n j : ℕ) : (cubeE n j).length = n := by simp [cubeE]

/-- **The cube reproduces `eq`**: `Σ_{c ∈ {0,1}^n} eq(b, c)·eq(c, m) = eq(b, m)`, for every `b`. -/
theorem eq_reproduce : ∀ (n : ℕ) (b m : List LeanVM.Parameters.E2), b.length = n → m.length = n →
    ∑ j ∈ range (2 ^ n), Lvm6.eqPt b (cubeE n j) * Lvm6.eqPt (cubeE n j) m = Lvm6.eqPt b m
  | 0, b, m, hb, hm => by
    rw [List.length_eq_zero_iff.mp hb, List.length_eq_zero_iff.mp hm]
    simp [cubeE, Lvm6.eqPt]
  | n + 1, b, m, hb, hm => by
    obtain hb0 | ⟨b', x, rfl⟩ := List.eq_nil_or_concat b
    · subst hb0; simp at hb
    obtain hm0 | ⟨m', y, rfl⟩ := List.eq_nil_or_concat m
    · subst hm0; simp at hm
    simp only [List.concat_eq_append] at *
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hb hm
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have hlo : ∀ j ∈ range (2 ^ n), Lvm6.eqPt (b' ++ [x]) (cubeE (n + 1) j) * Lvm6.eqPt (cubeE (n + 1) j) (m' ++ [y]) =
        (Lvm6.eqPt b' (cubeE n j) * Lvm6.eqPt (cubeE n j) m') * ((1 + x) * (1 + y)) := fun j hj => by
      rw [cubeE_lo n j (mem_range.mp hj), eqPt_append _ _ _ _ (by rw [hb, cubeE_length]),
        eqPt_append _ _ _ _ (by rw [hm, cubeE_length])]
      simp only [Lvm6.eqPt, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil]
      ring
    have hhi : ∀ j ∈ range (2 ^ n), Lvm6.eqPt (b' ++ [x]) (cubeE (n + 1) (2 ^ n + j)) *
        Lvm6.eqPt (cubeE (n + 1) (2 ^ n + j)) (m' ++ [y]) =
        (Lvm6.eqPt b' (cubeE n j) * Lvm6.eqPt (cubeE n j) m') * (x * y) := fun j hj => by
      rw [cubeE_hi n j (mem_range.mp hj), eqPt_append _ _ _ _ (by rw [hb, cubeE_length]),
        eqPt_append _ _ _ _ (by rw [hm, cubeE_length])]
      simp only [Lvm6.eqPt, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil]
      have h2 : (1 : LeanVM.Parameters.E2) + 1 = 0 := CharTwo.add_self_eq_zero 1
      rw [h2]
      ring
    rw [Finset.sum_congr rfl hlo, Finset.sum_congr rfl hhi, ← Finset.sum_mul, ← Finset.sum_mul,
      eq_reproduce n b' m' hb hm, eqPt_append _ _ _ _ (by rw [hb, hm])]
    simp only [Lvm6.eqPt, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil]
    ring

/-- `eq` at `b = b₁ ++ b₂ ++ b₃` against `lo ++ c ++ hi` splits into the three blocks. -/
theorem eqPt_split3 (b lo c hi : List LeanVM.Parameters.E2) (hlo : lo.length = 8) (hc : c.length = 8) (hb : b.length = 22) :
    Lvm6.eqPt b (lo ++ c ++ hi) =
      Lvm6.eqPt (b.take 8) lo * Lvm6.eqPt ((b.drop 8).take 8) c * Lvm6.eqPt ((b.drop 8).drop 8) hi := by
  conv_lhs => rw [← List.take_append_drop 8 b, ← List.take_append_drop 8 (b.drop 8), ← List.append_assoc]
  rw [eqPt_append _ _ _ _ (by simp [hb, hlo, hc]), eqPt_append _ _ _ _ (by simp [hb, hlo])]

/-- **Interpolation in the middle 8 coordinates**: a multiaffine weight on 22 coordinates, at `lo ++ m ++ hi`, is
the sum of its values at `lo ++ cube_j ++ hi` against `eq(cube_j, m)`. -/
theorem interp_mid (W : List LeanVM.Parameters.E2 → LeanVM.Parameters.E2)
    (hW : ∀ pt : List LeanVM.Parameters.E2, pt.length = 22 →
      W pt = ∑ x : Fin (2 ^ 22), W (Lvm6.boolPt 22 x) * Lvm6.eqPt (Lvm6.boolPt 22 x) pt)
    (lo m hi : List LeanVM.Parameters.E2) (hlo : lo.length = 8) (hm : m.length = 8) (hhi : hi.length = 6) :
    W (lo ++ m ++ hi) = ∑ j ∈ range 256, W (lo ++ cubeE 8 j ++ hi) * Lvm6.eqPt (cubeE 8 j) m := by
  have hlen : ∀ j, (lo ++ cubeE 8 j ++ hi).length = 22 := fun j => by simp [hlo, hhi, cubeE_length]
  rw [hW _ (by simp [hlo, hm, hhi])]
  have hR : ∑ j ∈ range 256, W (lo ++ cubeE 8 j ++ hi) * Lvm6.eqPt (cubeE 8 j) m =
      ∑ j ∈ range 256, (∑ x : Fin (2 ^ 22), W (Lvm6.boolPt 22 x) * Lvm6.eqPt (Lvm6.boolPt 22 x) (lo ++ cubeE 8 j ++ hi)) *
        Lvm6.eqPt (cubeE 8 j) m :=
    Finset.sum_congr rfl fun j _ => by rw [← hW _ (hlen j)]
  rw [hR]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hb : (Lvm6.boolPt 22 x).length = 22 := by simp [Lvm6.boolPt]
  rw [eqPt_split3 _ _ _ _ hlo hm hb]
  have hb2 : ((Lvm6.boolPt 22 x).drop 8 |>.take 8).length = 8 := by simp [hb]
  rw [← eq_reproduce 8 _ m hb2 hm, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eqPt_split3 _ _ _ _ hlo (cubeE_length 8 j) hb]
  ring

end Lvm6.Whir.PQ.VS

namespace Lvm6.KBB.Four.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.SPB Lvm.Typed Lvm.Loop Lvm.M3

/-- The middle 8 coordinates' `eq` table `s_j = eq(cube_j, X₈..₁₅)`, `j < 256`. -/
def sMid (X : List FE2) : List FE2 := (List.range 256).map fun j => eqPtFB (cubePtF 8 j) ((X.drop 8).take 8)

/-- **A weight read through its middle-coordinate interpolation** on 22-coordinate points (`f` elsewhere). -/
def interpF (f : List FE2 → FE2) (X : List FE2) : FE2 :=
  if X.length = 22 then dot8 f (X.take 8) (X.drop 16) (sMid X) else f X

theorem cubePtF_map (n j : ℕ) : (cubePtF n j).map FE2.toE2 = Lvm6.Whir.PQ.VS.cubeE n j := by
  simp only [cubePtF, Lvm6.Whir.PQ.VS.cubeE, List.map_ofFn]
  exact List.ofFn_inj.mpr (funext fun i => by
    simp only [Function.comp_apply]; split <;> simp)

theorem dec_map (c : FClaim) (Y : List FE2) : c.dec.1 (Y.map FE2.toE2) = FE2.toE2 (c.f Y) := by
  simp only [FClaim.dec, List.map_map, Function.comp_def, FE2.ofE2_toE2, List.map_id']

/-- **`interpF` is the identity on a multiaffine claim's weight**. -/
theorem interpF_eq (c : FClaim) (hc : c.dec.Multiaffine 22) : interpF c.f = c.f := by
  funext X
  unfold interpF
  split_ifs with h
  swap
  · rfl
  apply FE2.toE2_injective
  have hX : X = X.take 8 ++ (X.drop 8).take 8 ++ X.drop 16 := by
    have h16 : X.drop 16 = (X.drop 8).drop 8 := by rw [List.drop_drop]
    rw [h16, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have key := Lvm6.Whir.PQ.VS.interp_mid c.dec.1 (fun pt hpt => hc pt hpt) ((X.take 8).map FE2.toE2)
    (((X.drop 8).take 8).map FE2.toE2) ((X.drop 16).map FE2.toE2) (by simp [h]) (by simp [h]) (by simp [h])
  rw [← List.map_append, ← List.map_append, ← hX, dec_map] at key
  rw [key, dot8, toE2_sumR]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [toE2_mul', ← cubePtF_map, ← List.map_append, ← List.map_append, dec_map]
  congr 1
  simp only [sMid, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj', Option.map_some,
    Option.getD_some, eqPtFB_eq, toE2_eqPtF]

/-- **An opening twin stays a twin on the interpolated weight**. -/
theorem openTwin_interp {Pw : Lvm6.StackClaim6 → VerifierProgram Bool} {fw : (List FE2 → FE2) → FE2 → VF Bool}
    (hw : OpenTwin Pw fw) : OpenTwin Pw (fun f v => fw (interpF f) v) := by
  intro c hc
  show TwinF id (Pw c.dec) (fw (interpF c.f) c.v)
  rw [interpF_eq c hc]
  exact hw c hc

/-- **The leader's `terminal` with the opening `fw`**, whose weight is the leader's terminal dot at the
middle-coordinate `eq` table. -/
def terminalW (fw : (List FE2 → FE2) → FE2 → VF Bool) (c0 c1 : PointValue) (p : FrontWord) (mu : FE2)
    (rl : List (FE2 × FE2)) (gamma : FE2) : VF Bool :=
  let sp := endWord p.1.1.1
  let w := wBitOfFB p.2
  let a := p.1.1.2.2
  let cs := Six.Fast.accCoefficients a
  let eqs := eqArrB 7 a.zs
  let coeffs := powersF gamma 6
  let value := dotF coeffs [c0.2,c1.2,FrobK.valFoldF 64 rl (sp.value + mu * w.v),
    0,Six.Fast.leafValue a cs eqs,sumF p.2.rv]
  fw (fun X => if X.length = 22 then terminalDot c0 c1 p mu rl gamma (X.take 8) (X.drop 16) (sMid X) (sMid X).toArray
    else (batchF gamma (pcFB c0 :: pcFB c1 :: mergedClaim sp w mu rl :: residues p)).f X) value

theorem terminalW_eq (fw : (List FE2 → FE2) → FE2 → VF Bool) (c0 c1 : PointValue) (p : FrontWord) (mu : FE2)
    (rl : List (FE2 × FE2)) (gamma : FE2) :
    terminalW fw c0 c1 p mu rl gamma =
      let f := mergedClaim (endWord p.1.1.1) (wBitOfFB p.2) mu rl
      let c := batchF gamma (pcFB c0 :: pcFB c1 :: f :: residues p)
      fw (interpF c.f) c.v := by
  dsimp only
  unfold terminalW
  simp only [Six.Fast.leafValue_eq]
  congr 1
  funext X
  unfold interpF
  split_ifs with h
  · exact terminalDot_eq _ _ _ _ _ _ _ _ _ (by simp [h]) (by simp [h])
  · rfl

/-- **The leader's direct program with the opening `fw`** fed the terminal dot. -/
def directProgramW (fw : (List FE2 → FE2) → FE2 → VF Bool) (x : Hdr) : VF Bool :=
  VF.bind fReadF fun y =>
  VF.bind fCommitBD fun c =>
  VF.bind (frontF x y) fun p =>
  VF.bind (fE2Sample gC1) fun mu =>
  VF.bind (fFrobRounds 6) fun rl =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ - 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (fGrpT Params17BS.batchT 0) fun v => terminalW fw c.1 c.2 p mu rl (v.getD 0 0)

theorem directW_eq (fw : (List FE2 → FE2) → FE2 → VF Bool) (x : Hdr) :
    directProgramW fw x = simpleProgramW (fun f v => fw (interpF f) v) x := by
  unfold directProgramW simpleProgramW
  rw [← fCommitBB_eq]
  unfold fCommitBD fCommitBB simpleRestW fastPhase switch fRingPhaseB claimOfBHF
  simp only [vf_bind_assoc,vf_bind_pure_left,vf_bind_guard_left]
  refine vf_bind_congr _ fun y => vf_bind_congr _ fun _ => vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun z => vf_bind_congr _ fun y0 => vf_bind_congr _ fun y1 =>
    vf_bind_congr _ fun p => vf_bind_congr _ fun mu => vf_bind_congr _ fun rl =>
    vf_guard_congr _ (vf_bind_congr _ fun v => ?_)
  exact terminalW_eq _ _ _ _ _ _ _

/-- **The fast decision with opening `fw`, fed the terminal dot**. -/
def decisionWD (fw : (List FE2 → FE2) → FE2 → VF Bool) (π : ByteArray) (acc : List NV) : Bool :=
  match directProgramW fw (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem decisionWD_eq (fw : (List FE2 → FE2) → FE2 → VF Bool) :
    decisionWD fw = decisionW (fun f v => fw (interpF f) v) := by
  funext π acc
  unfold decisionWD decisionW
  rw [directW_eq]

end Lvm6.KBB.Four.Fast

/- H-PQ2 table evaluator adapted from 67c12419 to the two-tree terminal. -/
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- `decRd` with a direct path for 8-byte reads (one lane, `im = 0`). -/
@[inline] def decRdB (π : ByteArray) (o w : Nat) : FE2 :=
  if w = 16 then fe2At π o else if w = 8 then ⟨Lvm.kAt π o, Lvm.kAt ByteArray.empty 0⟩ else decRd π o w

theorem e2OfE_read8 (π : ByteArray) (o : Nat) :
    e2OfE (eOfBytes (((bl π).drop o).take 8)) = FE2.toE2 ⟨Lvm.kAt π o, Lvm.kAt ByteArray.empty 0⟩ := by
  simp only [e2OfE, limb_eOfBytes, FE2.toE2]
  congr 1
  · refine (Lvm.VEq.toBF64_kAt_of π o _ fun i hi => ?_).symm
    rw [show 8 * (0 : Fin 3).val = 0 from rfl, List.drop_zero, get!_bl, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), List.getElem?_drop]
  · rw [show 8 * (1 : Fin 3).val = 8 from rfl, List.drop_eq_nil_of_le (by simp)]
    exact (Lvm.VEq.toBF64_kAt_of ByteArray.empty 0 [] fun i _ => by
      rw [get!_bl]; simp [bl]).symm

theorem decRdB_eq : decRdB = decRd := by
  funext π o w
  unfold decRdB
  split_ifs with h16 h8
  · unfold decRd; rw [if_pos h16]
  · apply FE2.toE2_injective
    rw [toE2_decRd, h8, e2OfE_read8]
  · rfl

/-- `fReadF` on `decRdB`. -/
def fReadFB (π : ByteArray) (tr : List NV) : Option (FE2 × List NV) :=
  (fRead π tr).map fun r => (decRdB π r.1.1 r.1.2, r.2)

theorem fReadFB_eq : fReadFB = fReadF := by
  funext π tr
  simp only [fReadFB, fReadF, decRdB_eq]

/-- `fE2Reads` on `fReadFB`. -/
def fE2ReadsB : ℕ → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind fReadFB fun x => VF.bind (fE2ReadsB n) fun xs => VF.pure (x :: xs)

theorem fE2ReadsB_eq : ∀ n, fE2ReadsB n = fE2Reads n
  | 0 => rfl
  | n + 1 => by rw [fE2ReadsB, fE2Reads, fReadFB_eq, fE2ReadsB_eq n]

end Lvm6.V

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset

/-! ## `WF` on tables of the fixed nodes -/

/-- `point 0 … 31` in `FE2`. -/
def ptTab : Array FE2 := (Array.range 32).map ptF

/-- `X_u(point n)`, `n < 32`, `u < 16`. -/
def novTab : Array (Array FE2) := (Array.range 32).map fun n => (Array.range 16).map fun u => novF (nwF (kOfNat n)) u

/-- The Lagrange denominators on `point 0 … 15`. -/
def denA : Array FE2 := (Array.range 16).map fun i => (∏ j ∈ (range 16).erase i, (ptF i - ptF j))⁻¹

/-- The Lagrange denominators on `point 16 … 31`. -/
def denQ : Array FE2 :=
  (Array.range 16).map fun i => (∏ j ∈ (range 16).erase i, (ptF (16 + i) - ptF (16 + j)))⁻¹

/-- The Lagrange basis on `point 0 … 15` at `point 16 + l`. -/
def basQ : Array (Array FE2) := (Array.range 16).map fun l => (Array.range 16).map fun i =>
  (∏ j ∈ (range 16).erase i, (ptF (16 + l) - ptF j)) * (∏ j ∈ (range 16).erase i, (ptF i - ptF j))⁻¹

/-- `W_4(point 16 + l)⁻¹`. -/
def w4Inv : Array FE2 := (Array.range 16).map fun l => (W4F (16 + l))⁻¹

theorem getD_mapRange {α : Type} (f : ℕ → α) (n i : ℕ) (d : α) (h : i < n) :
    ((Array.range n).map f).getD i d = f i := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- `polyF` at a node from the table. -/
def polyT (c : ℕ → FE2) (n : ℕ) : FE2 := ∑ u ∈ range 16, c u * (novTab.getD n #[]).getD u 0

theorem polyT_eq (c : ℕ → FE2) (n : ℕ) (hn : n < 32) : polyT c n = polyF c n := by
  unfold polyT polyF novTab
  refine sum_congr rfl fun u hu => ?_
  rw [getD_mapRange _ _ _ _ hn, getD_mapRange _ _ _ _ (mem_range.mp hu)]

/-- **`WF` on the node tables**: the 32 node values once, the 16 quotient values once. -/
def WFB (g0 V : ℕ → FE2) (z : FE2) (x : ℕ) : FE2 :=
  let P : Array FE2 := (Array.range 32).map fun n => polyT g0 n * polyT V n
  let xF := ptF x
  let A := ∑ i ∈ range 16, P.getD i 0 * (∏ j ∈ (range 16).erase i, (xF - ptTab.getD j 0)) * denA.getD i 0
  let Qs : Array FE2 := (Array.range 16).map fun l =>
    (P.getD (16 + l) 0 - ∑ i ∈ range 16, P.getD i 0 * (basQ.getD l #[]).getD i 0) * w4Inv.getD l 0
  A + z * ∑ l ∈ range 16, Qs.getD l 0 * (∏ j ∈ (range 16).erase l, (xF - ptTab.getD (16 + j) 0)) * denQ.getD l 0

theorem sumA_eq (Pn : ℕ → FE2) (P : Array FE2) (hP : ∀ n < 32, P.getD n 0 = Pn n) (y : FE2) :
    ∑ i ∈ range 16, P.getD i 0 * (∏ j ∈ (range 16).erase i, (y - ptTab.getD j 0)) * denA.getD i 0 =
      lagF Pn (fun i => ptF i) y := by
  unfold lagF
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hd : denA.getD i 0 = (∏ j ∈ (range 16).erase i, (ptF i - ptF j))⁻¹ := by
    unfold denA; exact getD_mapRange _ _ _ _ hi'
  have hp : ∏ j ∈ (range 16).erase i, (y - ptTab.getD j 0) = ∏ j ∈ (range 16).erase i, (y - ptF j) :=
    prod_congr rfl fun j hj => by
      have := mem_range.mp (mem_of_mem_erase hj)
      unfold ptTab; rw [getD_mapRange _ _ _ _ (by omega)]
  rw [hP i (by omega), hd, hp]

theorem sumQ_eq (Qb : ℕ → FE2) (Qs : Array FE2) (hQ : ∀ l < 16, Qs.getD l 0 = Qb l) (y : FE2) :
    ∑ l ∈ range 16, Qs.getD l 0 * (∏ j ∈ (range 16).erase l, (y - ptTab.getD (16 + j) 0)) * denQ.getD l 0 =
      lagF Qb (fun i => ptF (16 + i)) y := by
  unfold lagF
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range.mp hl
  have hd : denQ.getD l 0 = (∏ j ∈ (range 16).erase l, (ptF (16 + l) - ptF (16 + j)))⁻¹ := by
    unfold denQ; exact getD_mapRange _ _ _ _ hl'
  have hp : ∏ j ∈ (range 16).erase l, (y - ptTab.getD (16 + j) 0) =
      ∏ j ∈ (range 16).erase l, (y - ptF (16 + j)) :=
    prod_congr rfl fun j hj => by
      have := mem_range.mp (mem_of_mem_erase hj)
      unfold ptTab; rw [getD_mapRange _ _ _ _ (by omega)]
  rw [hQ l hl', hd, hp]

theorem qEntry_eq (Pn : ℕ → FE2) (P : Array FE2) (hP : ∀ n < 32, P.getD n 0 = Pn n) (l : ℕ) (hl : l < 16) :
    (P.getD (16 + l) 0 - ∑ i ∈ range 16, P.getD i 0 * (basQ.getD l #[]).getD i 0) * w4Inv.getD l 0 =
      (Pn (16 + l) - lagF Pn (fun i => ptF i) (ptF (16 + l))) * (W4F (16 + l))⁻¹ := by
  have hw : w4Inv.getD l 0 = (W4F (16 + l))⁻¹ := by unfold w4Inv; exact getD_mapRange _ _ _ _ hl
  have hs : ∑ i ∈ range 16, P.getD i 0 * (basQ.getD l #[]).getD i 0 = lagF Pn (fun i => ptF i) (ptF (16 + l)) := by
    unfold lagF
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hb : (basQ.getD l #[]).getD i 0 = (∏ j ∈ (range 16).erase i, (ptF (16 + l) - ptF j)) *
        (∏ j ∈ (range 16).erase i, (ptF i - ptF j))⁻¹ := by
      unfold basQ; rw [getD_mapRange _ _ _ _ hl, getD_mapRange _ _ _ _ hi']
    rw [hb, hP i (by omega), mul_assoc]
  rw [hw, hs, hP (16 + l) (by omega)]

theorem WFB_eq : WFB = WF := by
  funext g0 V z x
  let P : Array FE2 := (Array.range 32).map fun n => polyT g0 n * polyT V n
  let Pn := fun n => polyF g0 n * polyF V n
  have hP : ∀ n < 32, P.getD n 0 = Pn n := fun n hn => by
    show ((Array.range 32).map fun n => polyT g0 n * polyT V n).getD n 0 = polyF g0 n * polyF V n
    rw [getD_mapRange _ _ _ _ hn, polyT_eq _ _ hn, polyT_eq _ _ hn]
  let Qb := fun l => (Pn (16 + l) - lagF Pn (fun i => ptF i) (ptF (16 + l))) * (W4F (16 + l))⁻¹
  let Qs : Array FE2 := (Array.range 16).map fun l =>
    (P.getD (16 + l) 0 - ∑ i ∈ range 16, P.getD i 0 * (basQ.getD l #[]).getD i 0) * w4Inv.getD l 0
  have hQ : ∀ l < 16, Qs.getD l 0 = Qb l := fun l hl => by
    show ((Array.range 16).map fun l =>
      (P.getD (16 + l) 0 - ∑ i ∈ range 16, P.getD i 0 * (basQ.getD l #[]).getD i 0) * w4Inv.getD l 0).getD l 0 = _
    rw [getD_mapRange _ _ _ _ hl]
    exact qEntry_eq Pn P hP l hl
  show (∑ i ∈ range 16, P.getD i 0 * (∏ j ∈ (range 16).erase i, (ptF x - ptTab.getD j 0)) * denA.getD i 0) +
      z * ∑ l ∈ range 16, Qs.getD l 0 * (∏ j ∈ (range 16).erase l, (ptF x - ptTab.getD (16 + j) 0)) * denQ.getD l 0 =
    lagF Pn (fun i => ptF i) (ptF x) + z * lagF Qb (fun i => ptF (16 + i)) (ptF x)
  rw [sumA_eq Pn P hP, sumQ_eq Qb Qs hQ]

/-! ## `GEF` and `respF` with their shared values computed once -/

/-- `acc, acc·a, …, acc·a^(n−1)`. -/
def powAcc (acc a : FE2) : ℕ → List FE2
  | 0 => []
  | n + 1 => acc :: powAcc (acc * a) a n

theorem powAcc_getD : ∀ (n : ℕ) (acc a : FE2) (j : ℕ), j < n → (powAcc acc a n).getD j 0 = acc * powF a j
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, acc, a, 0, _ => by simp [powAcc, powF]
  | n + 1, acc, a, j + 1, h => by
    rw [powAcc, List.getD_cons_succ, powAcc_getD n (acc * a) a j (by omega), powF]
    ring

theorem laneSum_eq (π : ByteArray) (r : RowsF) (k : ℕ) (a : FE2) :
    ∑ j ∈ range 32, (powAcc 1 a 32).getD j 0 *
      ((Array.range 32).map fun j => laneF64 false π r r.os[k]? j).getD j 0 =
    ∑ j ∈ range 32, powF a j * laneF64 false π r r.os[k]? j := by
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [powAcc_getD 32 1 a j hj', one_mul, getD_mapRange _ _ _ _ hj']

/-- `GEF` with the opened row's 32 lanes and each sample's 32 powers computed once, and `WFB`. -/
def GEFC (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2) (r : RowsF) (k x : ℕ) : FE2 :=
  let Gs : Array FE2 := (Array.range 32).map fun j => laneF64 false π r r.os[k]? j
  let xF := ptF x
  let T1 := ∑ t ∈ range 152, γv.getD t 0 *
    ((∑ j ∈ range 32, (powAcc 1 (sv.getD (2 * t + 1) 0) 32).getD j 0 * Gs.getD j 0) + v.getD t 0) *
      (xF + sv.getD (2 * t) 0)⁻¹
  let g0 := fun u => γv.getD (152 + u) 0
  let Lr := ∑ j ∈ range 32, ∑ a : Fin 4, coordF (Gs.getD j 0) a * eqAtF (bo.rs.take 7) (4*j+a.val)
  let W := WFB g0 (fun u => bo.V.getD u 0) (W4F 16 * bo.ζ) x
  let Nh := FE2.ofK ((nwF (kOfNat x)).getD 4 0) + bo.ζ
  T1 + (polyF g0 x * Lr + W) * Nh⁻¹

theorem lrSum_eq (π : ByteArray) (r : RowsF) (k : ℕ) (rs : List FE2) :
    ∑ j ∈ range 32, ∑ a : Fin 4, coordF (((Array.range 32).map fun j => laneF64 false π r r.os[k]? j).getD j 0) a * eqAtF (rs.take 7) (4*j+a.val) =
    ∑ j ∈ range 32, ∑ a : Fin 4, coordF (laneF64 false π r r.os[k]? j) a * eqAtF (rs.take 7) (4*j+a.val) :=
  sum_congr rfl fun j hj => by rw [getD_mapRange _ _ _ _ (mem_range.mp hj)]

theorem GEFC_eq : GEFC = GEF := by
  funext π sv v bo γv r k x
  simp only [GEFC, GEF, WFB_eq, laneSum_eq, lrSum_eq]

/-- `pvF` on `GEFC`. -/
def pvFC (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2) (r : RowsF) (k x : ℕ) : FE2 :=
  tauF (GEFC π sv v bo γv r k x)

theorem pvFC_eq : pvFC = pvF := by
  funext π sv v bo γv r k x
  simp only [pvFC, pvF, GEFC_eq]

/-- The response's 545 coefficients `expand(code_c)`. -/
def respCoef (rv : List FE2) : Array FE2 := (Array.range 545).map fun c => FE2.ofK (kOfNat (codeF rv c))

/-- `respF` on precomputed coefficients. -/
def respG (A : Array FE2) (x : ℕ) : FE2 :=
  let nw := nwF (kOfNat x)
  ∑ c ∈ range 545, A.getD c 0 * ∏ i ∈ range 10, if c.testBit i then FE2.ofK (nw.getD i 0) else 1

theorem respG_eq (rv : List FE2) (x : ℕ) : respG (respCoef rv) x = respF rv x := by
  unfold respG respF respCoef
  exact sum_congr rfl fun c hc => by rw [getD_mapRange _ _ _ _ (mem_range.mp hc)]

/-- `fTermPQ` at `pvFC`, `respF`, with the direct 8-byte reads and the response coefficients computed once. -/
def fTermPQC (sv v : List FE2) (bo : OutDF) : VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 167) fun γv => VF.bind (fE2ReadsB 273) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT 2220641374847 1) fun qv => VF.bind (fQuery 1 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A := respCoef rv
    if (List.finRange 9).all (fun k => pvFC π sv v bo γv r k (posNF 22 5 qv k) == respG A (posNF 22 5 qv k))
    then some (true, tr) else none

theorem fTermPQC_eq : fTermPQC = fTermPQ pvF respF := by
  funext sv v bo
  simp only [fTermPQC, fTermPQ, fE2ReadsB_eq, respG_eq, pvFC_eq]

/-- `fFinPQ` on `fTermPQC`. -/
def fFinPQC (φ : List FE2 → FE2) (σ : FE2) (sv v : List FE2) : VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQC sv v bo

theorem fFinPQC_eq : fFinPQC = fFinPQ pvF respF := by
  funext φ σ sv v
  simp only [fFinPQC, fFinPQ, fTermPQC_eq]

/-! ## Level 2 on the leader's multiplication `m2B` and countdown sums, the sample powers once per proof -/

/-- `powAcc` on `m2B`. -/
def powAccB (acc a : FE2) : ℕ → List FE2
  | 0 => []
  | n + 1 => acc :: powAccB (m2B acc a) a n

theorem powAccB_eq : ∀ (n : ℕ) (acc a : FE2), powAccB acc a n = powAcc acc a n
  | 0, _, _ => rfl
  | n + 1, acc, a => by rw [powAccB, powAcc, m2B_mul, powAccB_eq n]

/-- The 32 powers of each of the 152 samples' points. -/
def powTab (sv : List FE2) : Array (List FE2) :=
  (Array.range 152).map fun t => powAccB 1 (sv.getD (2 * t + 1) 0) 32

/-- `GEFC` on the power table `PW`, `m2B` and countdown sums. -/
def GEFD (PW : Array (List FE2)) (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2) (r : RowsF)
    (k x : ℕ) : FE2 :=
  let Gs : Array FE2 := (Array.range 32).map fun j => laneF64 false π r r.os[k]? j
  let xF := ptF x
  let T1 := sumRangeFE2 152 fun t => m2B (m2B (γv.getD t 0)
    ((sumRangeFE2 32 fun j => m2B ((PW.getD t []).getD j 0) (Gs.getD j 0)) + v.getD t 0))
      (xF + sv.getD (2 * t) 0)⁻¹
  let g0 := fun u => γv.getD (152 + u) 0
  let Lr := ∑ j ∈ range 32, ∑ a : Fin 4, coordF (Gs.getD j 0) a * eqAtF (bo.rs.take 7) (4*j+a.val)
  let W := WFB g0 (fun u => bo.V.getD u 0) (W4F 16 * bo.ζ) x
  let Nh := FE2.ofK ((nwF (kOfNat x)).getD 4 0) + bo.ζ
  T1 + (polyF g0 x * Lr + W) * Nh⁻¹

theorem T1D_eq (sv v γv : List FE2) (Gs : Array FE2) (G : ℕ → FE2) (hG : ∀ j < 32, Gs.getD j 0 = G j)
    (xF : FE2) :
    ∑ t ∈ range 152, γv.getD t 0 * ((∑ j ∈ range 32, ((powTab sv).getD t []).getD j 0 * Gs.getD j 0) +
      v.getD t 0) * (xF + sv.getD (2 * t) 0)⁻¹ =
    ∑ t ∈ range 152, γv.getD t 0 * ((∑ j ∈ range 32, powF (sv.getD (2 * t + 1) 0) j * G j) + v.getD t 0) *
      (xF + sv.getD (2 * t) 0)⁻¹ := by
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.mp ht
  have hs : ∑ j ∈ range 32, ((powTab sv).getD t []).getD j 0 * Gs.getD j 0 =
      ∑ j ∈ range 32, powF (sv.getD (2 * t + 1) 0) j * G j := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    unfold powTab
    rw [getD_mapRange _ _ _ _ ht', powAccB_eq, powAcc_getD 32 1 _ j hj', one_mul, hG j hj']
  rw [hs]

theorem GEFD_eq (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2) (r : RowsF) (k x : ℕ) :
    GEFD (powTab sv) π sv v bo γv r k x = GEF π sv v bo γv r k x := by
  simp only [GEFD, GEF, sumRangeFE2_eq, m2B_mul, WFB_eq, lrSum_eq]
  rw [T1D_eq sv v γv _ (fun j => laneF64 false π r r.os[k]? j) (fun j hj => getD_mapRange _ _ _ _ hj)]

/-- `pvF` on `GEFD`. -/
def pvFD (PW : Array (List FE2)) (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2) (r : RowsF)
    (k x : ℕ) : FE2 :=
  tauF (GEFD PW π sv v bo γv r k x)

theorem pvFD_eq (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2) (r : RowsF) (k x : ℕ) :
    pvFD (powTab sv) π sv v bo γv r k x = pvF π sv v bo γv r k x := by
  rw [pvFD, pvF, GEFD_eq]

/-- `fTermPQC` on `pvFD`, the sample powers computed once. -/
def fTermPQD (sv v : List FE2) (bo : OutDF) : VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 167) fun γv => VF.bind (fE2ReadsB 273) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT 2220641374847 1) fun qv => VF.bind (fQuery 1 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A := respCoef rv
    let PW := powTab sv
    if (List.finRange 9).all (fun k => pvFD PW π sv v bo γv r k (posNF 22 5 qv k) == respG A (posNF 22 5 qv k))
    then some (true, tr) else none

theorem fTermPQD_eq : fTermPQD = fTermPQ pvF respF := by
  funext sv v bo
  simp only [fTermPQD, fTermPQ, fE2ReadsB_eq, respG_eq, pvFD_eq]

/-- `fFinPQ` on `fTermPQD`. -/
def fFinPQD (φ : List FE2 → FE2) (σ : FE2) (sv v : List FE2) : VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQD sv v bo

theorem fFinPQD_eq : fFinPQD = fFinPQ pvF respF := by
  funext φ σ sv v
  simp only [fFinPQD, fFinPQ, fTermPQD_eq]


/-! ## The remainder's node values once per proof -/

/-- The 32 node values `polyF g0 n · polyF V n`. -/
def nodeP (g0 V : ℕ → FE2) : Array FE2 := (Array.range 32).map fun n => polyT g0 n * polyT V n

/-- The 16 quotient values at `point 16 …`. -/
def nodeQ (P : Array FE2) : Array FE2 := (Array.range 16).map fun l =>
  (P.getD (16 + l) 0 - ∑ i ∈ range 16, P.getD i 0 * (basQ.getD l #[]).getD i 0) * w4Inv.getD l 0

/-- `WFB` on precomputed node values, `m2B` and countdown sums. -/
def WFE (P Qs : Array FE2) (z : FE2) (x : ℕ) : FE2 :=
  let xF := ptF x
  let A := sumRangeFE2 16 fun i =>
    m2B (m2B (P.getD i 0) (∏ j ∈ (range 16).erase i, (xF - ptTab.getD j 0))) (denA.getD i 0)
  A + m2B z (sumRangeFE2 16 fun l =>
    m2B (m2B (Qs.getD l 0) (∏ j ∈ (range 16).erase l, (xF - ptTab.getD (16 + j) 0))) (denQ.getD l 0))

theorem WFE_eq (g0 V : ℕ → FE2) (z : FE2) (x : ℕ) :
    WFE (nodeP g0 V) (nodeQ (nodeP g0 V)) z x = WFB g0 V z x := by
  simp only [WFE, WFB, nodeP, nodeQ, sumRangeFE2_eq, m2B_mul]

/-- `GEFD` on the node values. -/
def GEFE (PW : Array (List FE2)) (NP NQ : Array FE2) (π : ByteArray) (sv v : List FE2) (bo : OutDF)
    (γv : List FE2) (r : RowsF) (k x : ℕ) : FE2 :=
  let Gs : Array FE2 := (Array.range 32).map fun j => laneF64 false π r r.os[k]? j
  let xF := ptF x
  let T1 := sumRangeFE2 152 fun t => m2B (m2B (γv.getD t 0)
    ((sumRangeFE2 32 fun j => m2B ((PW.getD t []).getD j 0) (Gs.getD j 0)) + v.getD t 0))
      (xF + sv.getD (2 * t) 0)⁻¹
  let g0 := fun u => γv.getD (152 + u) 0
  let Lr := ∑ j ∈ range 32, ∑ a : Fin 4, coordF (Gs.getD j 0) a * eqAtF (bo.rs.take 7) (4*j+a.val)
  let W := WFE NP NQ (W4F 16 * bo.ζ) x
  let Nh := FE2.ofK ((nwF (kOfNat x)).getD 4 0) + bo.ζ
  T1 + (polyF g0 x * Lr + W) * Nh⁻¹

theorem GEFE_eq (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2) (r : RowsF) (k x : ℕ) :
    GEFE (powTab sv) (nodeP (fun u => γv.getD (152 + u) 0) (fun u => bo.V.getD u 0))
      (nodeQ (nodeP (fun u => γv.getD (152 + u) 0) (fun u => bo.V.getD u 0))) π sv v bo γv r k x =
    GEF π sv v bo γv r k x := by
  rw [← GEFD_eq]
  simp only [GEFE, GEFD, WFE_eq]

/-- `respG` on `m2B` and countdown sums. -/
def respH (A : Array FE2) (x : ℕ) : FE2 :=
  let nw := nwF (kOfNat x)
  sumRangeFE2 545 fun c => m2B (A.getD c 0) (∏ i ∈ range 10, if c.testBit i then FE2.ofK (nw.getD i 0) else 1)

theorem respH_eq (rv : List FE2) (x : ℕ) : respH (respCoef rv) x = respF rv x := by
  rw [← respG_eq]
  simp only [respH, respG, sumRangeFE2_eq, m2B_mul]

/-- `fTermPQD` with the remainder's node values once per proof and `respH`. -/
def fTermPQE (sv v : List FE2) (bo : OutDF) : VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 167) fun γv => VF.bind (fE2ReadsB 273) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT 2220641374847 1) fun qv => VF.bind (fQuery 1 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A := respCoef rv
    let PW := powTab sv
    let NP := nodeP (fun u => γv.getD (152 + u) 0) (fun u => bo.V.getD u 0)
    let NQ := nodeQ NP
    if (List.finRange 9).all (fun k =>
        tauF (GEFE PW NP NQ π sv v bo γv r k (posNF 22 5 qv k)) == respH A (posNF 22 5 qv k))
    then some (true, tr) else none

theorem fTermPQE_eq : fTermPQE = fTermPQ pvF respF := by
  funext sv v bo
  simp only [fTermPQE, fTermPQ, fE2ReadsB_eq, respH_eq, GEFE_eq, pvF]
  try rfl

/-- `fFinPQ` on `fTermPQE`. -/
def fFinPQE (φ : List FE2 → FE2) (σ : FE2) (sv v : List FE2) : VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQE sv v bo

theorem fFinPQE_eq : fFinPQE = fFinPQ pvF respF := by
  funext φ σ sv v
  simp only [fFinPQE, fFinPQ, fTermPQE_eq]


/-! ## Products as countdown loops -/

/-- `∏ i ∈ range n, f i` as a loop on `m2B`. -/
def prodR (f : ℕ → FE2) : ℕ → FE2
  | 0 => 1
  | n + 1 => m2B (prodR f n) (f n)

theorem prodR_eq (f : ℕ → FE2) : ∀ n, prodR f n = ∏ i ∈ range n, f i
  | 0 => by simp [prodR]
  | n + 1 => by rw [prodR, prodR_eq f n, m2B_mul, prod_range_succ]

theorem prod_erase_ite (g : ℕ → FE2) (i : ℕ) :
    prodR (fun j => if j = i then 1 else g j) 16 = ∏ j ∈ (range 16).erase i, g j := by
  rw [prodR_eq]
  by_cases hi : i < 16
  · rw [← mul_prod_erase (range 16) _ (mem_range.mpr hi), if_pos rfl, one_mul]
    exact prod_congr rfl fun j hj => if_neg (ne_of_mem_erase hj)
  · rw [erase_eq_of_notMem (fun h => hi (mem_range.mp h))]
    exact prod_congr rfl fun j hj => if_neg fun h => hi (by subst h; exact mem_range.mp hj)

/-- `WFE` with its products as loops. -/
def WFF (P Qs : Array FE2) (z : FE2) (x : ℕ) : FE2 :=
  let xF := ptF x
  let A := sumRangeFE2 16 fun i =>
    m2B (m2B (P.getD i 0) (prodR (fun j => if j = i then 1 else xF - ptTab.getD j 0) 16)) (denA.getD i 0)
  A + m2B z (sumRangeFE2 16 fun l =>
    m2B (m2B (Qs.getD l 0) (prodR (fun j => if j = l then 1 else xF - ptTab.getD (16 + j) 0) 16))
      (denQ.getD l 0))

theorem WFF_eq : WFF = WFE := by
  funext P Qs z x
  simp only [WFF, WFE, prod_erase_ite]

/-- `GEFE` on `WFF`. -/
def GEFF (PW : Array (List FE2)) (NP NQ : Array FE2) (π : ByteArray) (sv v : List FE2) (bo : OutDF)
    (γv : List FE2) (r : RowsF) (k x : ℕ) : FE2 :=
  let Gs : Array FE2 := (Array.range 32).map fun j => laneF64 false π r r.os[k]? j
  let xF := ptF x
  let T1 := sumRangeFE2 152 fun t => m2B (m2B (γv.getD t 0)
    ((sumRangeFE2 32 fun j => m2B ((PW.getD t []).getD j 0) (Gs.getD j 0)) + v.getD t 0))
      (xF + sv.getD (2 * t) 0)⁻¹
  let g0 := fun u => γv.getD (152 + u) 0
  let Lr := ∑ j ∈ range 32, ∑ a : Fin 4, coordF (Gs.getD j 0) a * eqAtF (bo.rs.take 7) (4*j+a.val)
  let W := WFF NP NQ (W4F 16 * bo.ζ) x
  let Nh := FE2.ofK ((nwF (kOfNat x)).getD 4 0) + bo.ζ
  T1 + m2B (m2B (polyF g0 x) Lr + W) Nh⁻¹

theorem GEFF_eq : GEFF = GEFE := by
  funext PW NP NQ π sv v bo γv r k x
  simp only [GEFF, GEFE, WFF_eq, sumRangeFE2_eq, m2B_mul]

/-- `respH` with the bit products as loops. -/
def respI (A : Array FE2) (x : ℕ) : FE2 :=
  let nw := nwF (kOfNat x)
  sumRangeFE2 545 fun c => m2B (A.getD c 0) (prodR (fun i => if c.testBit i then FE2.ofK (nw.getD i 0) else 1) 10)

theorem respI_eq : respI = respH := by
  funext A x
  simp only [respI, respH, prodR_eq]

/-- `fTermPQE` on `GEFF` and `respI`. -/
def fTermPQF (sv v : List FE2) (bo : OutDF) : VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 167) fun γv => VF.bind (fE2ReadsB 273) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT 2220641374847 1) fun qv => VF.bind (fQuery 1 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A := respCoef rv
    let PW := powTab sv
    let NP := nodeP (fun u => γv.getD (152 + u) 0) (fun u => bo.V.getD u 0)
    let NQ := nodeQ NP
    if (List.finRange 9).all (fun k =>
        tauF (GEFF PW NP NQ π sv v bo γv r k (posNF 22 5 qv k)) == respI A (posNF 22 5 qv k))
    then some (true, tr) else none

theorem fTermPQF_eq : fTermPQF = fTermPQ pvF respF := by
  rw [← fTermPQE_eq]
  funext sv v bo
  simp only [fTermPQF, fTermPQE, GEFF_eq, respI_eq]

/-- `fFinPQ` on `fTermPQF`. -/
def fFinPQF (φ : List FE2 → FE2) (σ : FE2) (sv v : List FE2) : VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQF sv v bo

theorem fFinPQF_eq : fFinPQF = fFinPQ pvF respF := by
  funext φ σ sv v
  simp only [fFinPQF, fFinPQ, fTermPQF_eq]


/-! ## Per-position values once per position, proof constants once per proof -/

/-- `novF` as a loop. -/
def novN (nw : List FK) (u : ℕ) : FE2 := prodR (fun i => if u.testBit i then FE2.ofK (nw.getD i 0) else 1) 4

/-- `WFF` at a field point. -/
def WFG (P Qs : Array FE2) (z xF : FE2) : FE2 :=
  let A := sumRangeFE2 16 fun i =>
    m2B (m2B (P.getD i 0) (prodR (fun j => if j = i then 1 else xF - ptTab.getD j 0) 16)) (denA.getD i 0)
  A + m2B z (sumRangeFE2 16 fun l =>
    m2B (m2B (Qs.getD l 0) (prodR (fun j => if j = l then 1 else xF - ptTab.getD (16 + j) 0) 16))
      (denQ.getD l 0))

/-- `GEFF` with `z`, the equality table, the point and its node weights given. -/
def GEFG (PW : Array (List FE2)) (NP NQ : Array FE2) (z : FE2) (eT : Array FE2) (π : ByteArray)
    (sv v : List FE2) (γv : List FE2) (r : RowsF) (k : ℕ) (xK : FK) (nw : List FK) (ζ : FE2) : FE2 :=
  let Gs : Array FE2 := (Array.range 32).map fun j => laneF64 false π r r.os[k]? j
  let xF := FE2.ofK xK
  let T1 := sumRangeFE2 152 fun t => m2B (m2B (γv.getD t 0)
    ((sumRangeFE2 32 fun j => m2B ((PW.getD t []).getD j 0) (Gs.getD j 0)) + v.getD t 0))
      (xF + sv.getD (2 * t) 0)⁻¹
  let pg := sumRangeFE2 16 fun u => m2B (γv.getD (152 + u) 0) (novN nw u)
  let Lr := ∑ j ∈ range 32, ∑ a : Fin 4, coordF (Gs.getD j 0) a * eT.getD (4*j+a.val) 0
  let W := WFG NP NQ z xF
  let Nh := FE2.ofK (nw.getD 4 0) + ζ
  T1 + m2B (m2B pg Lr + W) Nh⁻¹

theorem GEFG_eq (PW : Array (List FE2)) (NP NQ : Array FE2) (π : ByteArray) (sv v : List FE2) (bo : OutDF)
    (γv : List FE2) (r : RowsF) (k x : ℕ) :
    GEFG PW NP NQ (W4F 16 * bo.ζ) ((Array.range 128).map (eqAtF (bo.rs.take 7))) π sv v γv r k (kOfNat x)
      (nwF (kOfNat x)) bo.ζ = GEFF PW NP NQ π sv v bo γv r k x := by
  have hL : ∀ Gs : Array FE2,
      (∑ j ∈ range 32, ∑ a : Fin 4, coordF (Gs.getD j 0) a *
        ((Array.range 128).map (eqAtF (bo.rs.take 7))).getD (4*j+a.val) 0) =
      ∑ j ∈ range 32, ∑ a : Fin 4, coordF (Gs.getD j 0) a * eqAtF (bo.rs.take 7) (4*j+a.val) := fun Gs => by
    refine sum_congr rfl fun j hj => sum_congr rfl fun a _ => ?_
    have hj' := mem_range.mp hj
    rw [getD_mapRange _ _ _ _ (show 4*j+a.val < 128 by omega)]




  simp only [GEFG, GEFF, WFG, WFF, novN, polyF, novF, prodR_eq, sumRangeFE2_eq, m2B_mul, ptF] at hL ⊢
  rw [hL]

/-- Split the 545-term expansion on its highest remaining bit.
    Empty upper blocks contribute zero even for oversized input arrays. -/
def respFold (A : Array FE2) (nw : List FK) : ℕ → ℕ → FE2
  | 0, o => if o < 545 then A.getD o 0 else 0
  | n+1, o => if o < 545 then
      respFold A nw n o + m2B (respFold A nw n (o + (1 <<< n))) (FE2.ofK (nw.getD n 0))
    else 0

theorem respFold_sum (A : Array FE2) (nw : List FK) (n o : ℕ) :
    respFold A nw n o = ∑ c ∈ range (2^n),
      (if o + c < 545 then A.getD (o+c) 0 else 0) *
        ∏ i ∈ range n, if c.testBit i then FE2.ofK (nw.getD i 0) else 1 := by
  induction n generalizing o with
  | zero => simp [respFold]
  | succ n ih =>
    rw [respFold]
    split_ifs with h
    · rw [Nat.one_shiftLeft, m2B_mul, ih, ih, sum_mul, pow_succ, mul_two, sum_range_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine sum_congr rfl fun c hc => ?_
        rw [prod_range_succ, Nat.testBit_lt_two_pow (mem_range.mp hc), ite_eq_right (show ¬(false = true) by decide), mul_one]
      · refine sum_congr rfl fun c hc => ?_
        have hlow : (∏ i ∈ range n, if (2^n + c).testBit i then FE2.ofK (nw.getD i 0) else 1) =
            ∏ i ∈ range n, if c.testBit i then FE2.ofK (nw.getD i 0) else 1 := by
          exact prod_congr rfl fun i hi => by rw [Nat.testBit_two_pow_add_gt (mem_range.mp hi)]
        rw [prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (mem_range.mp hc),
          ite_eq_left (show (!false) = true from rfl), hlow, add_assoc, mul_assoc]
    · exact (sum_eq_zero fun c _ => by rw [ite_eq_right (by omega), zero_mul]).symm

def respJ (A : Array FE2) (nw : List FK) : FE2 := respFold A nw 10 0

theorem respJ_eq (A : Array FE2) (x : ℕ) : respJ A (nwF (kOfNat x)) = respI A x := by
  simp only [respJ, respFold_sum, respI, sumRangeFE2_eq]
  simp only [Nat.zero_add, prodR_eq, m2B_mul]
  rw [← sum_subset (range_mono (show 545 ≤ 2^10 by decide)) (by
    intro c _ hc
    rw [ite_eq_right (mt mem_range.mpr hc), zero_mul])]
  exact sum_congr rfl fun c hc => by rw [ite_eq_left (mem_range.mp hc)]

/-- `fTermPQF` with the hoisted values. -/
def fTermPQG (sv v : List FE2) (bo : OutDF) : VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 167) fun γv => VF.bind (fE2ReadsB 273) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT 2220641374847 1) fun qv => VF.bind (fQuery 1 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A := respCoef rv
    let PW := powTab sv
    let NP := nodeP (fun u => γv.getD (152 + u) 0) (fun u => bo.V.getD u 0)
    let NQ := nodeQ NP
    let z := W4F 16 * bo.ζ
    let eT := (Array.range 128).map (eqAtF (bo.rs.take 7))
    if (List.finRange 9).all (fun k =>
        let xK := kOfNat (posNF 22 5 qv k)
        let nw := nwF xK
        tauF (GEFG PW NP NQ z eT π sv v γv r k xK nw bo.ζ) == respJ A nw)
    then some (true, tr) else none

theorem fTermPQG_eq : fTermPQG = fTermPQ pvF respF := by
  rw [← fTermPQF_eq]
  funext sv v bo
  simp only [fTermPQG, fTermPQF, GEFG_eq, respJ_eq]

/-- `fFinPQ` on `fTermPQG`. -/
def fFinPQG (φ : List FE2 → FE2) (σ : FE2) (sv v : List FE2) : VF Bool :=
  VF.bind (fInnerD φ σ) fun bo => fTermPQG sv v bo

theorem fFinPQG_eq : fFinPQG = fFinPQ pvF respF := by
  funext φ σ sv v
  simp only [fFinPQG, fFinPQ, fTermPQG_eq]


/-! ## Level 2 on arrays, the 152 inverses of a position by one inversion -/

/-- `(N, D)` with `D = ∏ d u` and `N / D = ∑ c u / d u`, over `u < n`. -/
def fracGo (c d : ℕ → FE2) : ℕ → FE2 × FE2
  | 0 => (0, 1)
  | n + 1 => let p := fracGo c d n; (m2B p.1 (d n) + m2B (c n) p.2, m2B p.2 (d n))

theorem fracGo_snd (c d : ℕ → FE2) : ∀ n, (fracGo c d n).2 = ∏ u ∈ range n, d u
  | 0 => by simp [fracGo]
  | n + 1 => by simp only [fracGo, m2B_mul, fracGo_snd c d n, prod_range_succ]

theorem fracGo_fst (c d : ℕ → FE2) : ∀ n, (fracGo c d n).2 ≠ 0 →
    (fracGo c d n).1 = (fracGo c d n).2 * ∑ u ∈ range n, c u * (d u)⁻¹
  | 0, _ => by simp [fracGo]
  | n + 1, h => by
    have h2 : (fracGo c d n).2 * d n ≠ 0 := by simpa only [fracGo, m2B_mul] using h
    have hD : (fracGo c d n).2 ≠ 0 := left_ne_zero_of_mul h2
    have hd : d n ≠ 0 := right_ne_zero_of_mul h2
    simp only [fracGo, m2B_mul, sum_range_succ]
    rw [fracGo_fst c d n hD]
    have : d n * (d n)⁻¹ = 1 := mul_inv_cancel₀ hd
    linear_combination (-((fracGo c d n).2 * c n)) * this

/-- `∑ u < n, c u / d u`, by one inversion when no `d u` is `0`. -/
def sumDiv (c d : ℕ → FE2) (n : ℕ) : FE2 :=
  let p := fracGo c d n
  if p.2 = 0 then sumRangeFE2 n fun t => m2B (c t) (d t)⁻¹ else m2B p.1 p.2⁻¹

theorem sumDiv_eq (c d : ℕ → FE2) (n : ℕ) : sumDiv c d n = ∑ u ∈ range n, c u * (d u)⁻¹ := by
  unfold sumDiv
  dsimp only
  split_ifs with h
  · simp only [sumRangeFE2_eq, m2B_mul]
  · rw [m2B_mul, fracGo_fst c d n h, mul_comm, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

theorem toArray_getD {α : Type} (l : List α) (i : ℕ) (d : α) : l.toArray.getD i d = l.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The power table as arrays. -/
def powTabA (sv : List FE2) : Array (Array FE2) := (powTab sv).map List.toArray

theorem powTabA_getD (sv : List FE2) (t j : ℕ) (ht : t < 152) :
    ((powTabA sv).getD t #[]).getD j 0 = ((powTab sv).getD t []).getD j 0 := by
  unfold powTabA powTab
  rw [Array.map_map, getD_mapRange _ _ _ _ ht, getD_mapRange _ _ _ _ ht, Function.comp_apply, toArray_getD]

/-- A linear change of coordinates on 64 bits, tabulated four bits at a time. -/
def changeTabH (ss : List Lvm6.Subfield32.Shear) : Array (Array ℕ) :=
  (Array.range 16).map fun i =>
    (Array.range 16).map fun d => Lvm6.Subfield32.change ss (d <<< (4*i))

def readTabH (tab : Array (Array ℕ)) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => readTabH tab v i ^^^ (tab.getD i #[]).getD ((v >>> (4*i)) % 16) 0

theorem splitNibbleH (v i : ℕ) :
    v % 2^(4*(i+1)) = v % 2^(4*i) ^^^ (((v >>> (4*i)) % 16) <<< (4*i)) := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (v % 2^(4*(i+1))).testBit k =
    (v % 2^(4*i) ^^^ (((v >>> (4*i)) % 2^4) <<< (4*i))).testBit k
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases a : k < 4*i
  · simp [a, show k < 4*(i+1) by omega, show ¬ 4*i ≤ k by omega]
  · simp [a, show 4*i ≤ k by omega, show 4*i + (k-4*i) = k by omega,
      show k-4*i < 4 ↔ k < 4*(i+1) by omega]

theorem readTabH_eq (ss : List Lvm6.Subfield32.Shear) (v i : ℕ) (hi : i ≤ 16) :
    readTabH (changeTabH ss) v i = Lvm6.Subfield32.change ss (v % 2^(4*i)) := by
  induction i with
  | zero =>
    have e := Lvm6.Subfield32.change_xor ss 0 0
    simpa [readTabH, Nat.mod_one] using e.symm
  | succ i ih =>
    rw [readTabH, ih (by omega), splitNibbleH, Lvm6.Subfield32.change_xor]
    unfold changeTabH
    rw [getD_mapRange _ _ _ _ (show i < 16 by omega), getD_mapRange _ _ _ _ (Nat.mod_lt _ (by decide))]

/-- Compute the low 64 bits directly, keeping the nibble accumulator unboxed. -/
def wordTabH (ss : List Lvm6.Subfield32.Shear) : Array (Array UInt64) :=
  (Array.range 16).map fun i =>
    (Array.range 16).map fun d => UInt64.ofNat (Lvm6.Subfield32.change ss (d <<< (4*i)))

def readWordH (tab : Array (Array UInt64)) (v : UInt64) : ℕ → UInt64
  | 0 => 0
  | i+1 => readWordH tab v i ^^^
      (tab.getD i #[]).getD (((v >>> UInt64.ofNat (4*i)) &&& 15).toNat) 0

theorem wordIndexH (v : UInt64) (i : ℕ) (hi : i < 16) :
    ((v >>> UInt64.ofNat (4*i)) &&& 15).toNat = (v.toNat >>> (4*i)) % 16 := by
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show 4*i < 2^64 by omega), Nat.mod_eq_of_lt (show 4*i < 64 by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

theorem readWordH_eq (ss : List Lvm6.Subfield32.Shear) (v : UInt64) (i : ℕ) (hi : i ≤ 16) :
    readWordH (wordTabH ss) v i = UInt64.ofNat (readTabH (changeTabH ss) v.toNat i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [readWordH, wordIndexH _ _ (by omega), ih (by omega), readTabH, UInt64.ofNat_xor]
    unfold wordTabH changeTabH
    have h : i < 16 := by omega
    have hm : (v.toNat >>> (4*i)) % 16 < 16 := Nat.mod_lt _ (by decide)
    rw [getD_mapRange _ _ _ _ h, getD_mapRange _ _ _ _ hm, getD_mapRange _ _ _ _ h,
      getD_mapRange _ _ _ _ hm]

def applyWordH (ss : List Lvm6.Subfield32.Shear) (tab : Array (Array UInt64)) (v : ℕ) : UInt64 :=
  if v < 2^64 then readWordH tab (UInt64.ofNat v) 16 else UInt64.ofNat (Lvm6.Subfield32.change ss v)

theorem applyWordH_eq (ss : List Lvm6.Subfield32.Shear) (v : ℕ) :
    applyWordH ss (wordTabH ss) v = UInt64.ofNat (Lvm6.Subfield32.change ss v) := by
  unfold applyWordH
  split
  · next h =>
      rw [readWordH_eq _ _ _ (by decide), UInt64.toNat_ofNat', Nat.mod_eq_of_lt h,
        readTabH_eq _ _ _ (by decide), Nat.mod_eq_of_lt h]
  · rfl

def encTableH := wordTabH Lvm6.Subfield32.gates
def decTableH := wordTabH Lvm6.Subfield32.gates.reverse

def kOfNatH (n : ℕ) : FK :=
  ⟨applyWordH Lvm6.Subfield32.gates encTableH n⟩

theorem kOfNatH_eq (n : ℕ) : kOfNatH n = kOfNat n := by
  rw [kOfNatH, encTableH, applyWordH_eq]
  rfl

theorem extractWordH (n t : ℕ) :
    (UInt64.ofNat n).toNat / 2 ^ (32 * (t % 2)) % 2 ^ 32 =
      n / 2 ^ (32 * (t % 2)) % 2 ^ 32 := by
  rw [UInt64.toNat_ofNat']
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · simp only [h, Nat.mul_zero, pow_zero, Nat.div_one]
    exact Nat.mod_mod_of_dvd n (by decide)
  · rw [h, Nat.mul_one, show (2:ℕ)^64 = 2^32 * 2^32 by decide, Nat.mod_mul_right_div_self, Nat.mod_mod]

def coordH (e : FE2) (t : Fin 4) : FE2 :=
  let x := if (t : ℕ) < 2 then e.re else e.im
  let n := (applyWordH Lvm6.Subfield32.gates.reverse decTableH (FK.toBF64 x).toBitVec.toNat).toNat
  FE2.ofK (kOfNatH (n / 2 ^ (32 * ((t : ℕ) % 2)) % 2 ^ 32))

theorem coordH_eq (e : FE2) (t : Fin 4) : coordH e t = coordF e t := by
  simp only [coordH, coordF, kOfNatH_eq, decTableH, applyWordH_eq, extractWordH]
  split <;> rfl

/-- Evaluate each 32-lane row directly while forming the numerator of sumDiv. -/
def rowEvalH (gs : Array FE2) (x : FE2) : ℕ → FE2 → FE2
  | 0, y => y
  | n+1, y => rowEvalH gs x n (m2B x y + gs.getD n 0)

theorem rowEvalH_eq (gs : Array FE2) (x : FE2) (n : ℕ) (y : FE2) :
    rowEvalH gs x n y = (∑ j ∈ range n, powF x j * gs.getD j 0) + powF x n * y := by
  induction n generalizing y with
  | zero => simp [rowEvalH, powF]
  | succ n ih =>
    rw [rowEvalH, ih, m2B_mul, sum_range_succ, powF]
    ring

theorem rowEvalH_tab (gs : Array FE2) (sv : List FE2) (t : ℕ) (ht : t < 152) :
    rowEvalH gs (sv.getD (2*t+1) 0) 32 0 =
      ∑ j ∈ range 32, ((powTab sv).getD t []).getD j 0 * gs.getD j 0 := by
  rw [rowEvalH_eq, mul_zero, add_zero]
  refine sum_congr rfl fun j hj => ?_
  unfold powTab
  rw [getD_mapRange _ _ _ _ ht, powAccB_eq, powAcc_getD 32 1 _ j (mem_range.mp hj), one_mul]

def codeArrayH (rv : Array FE2) (c : ℕ) : ℕ :=
  let n := (rv.getD (c / 2) 0).re.toBF64.toBitVec.toNat
  if c % 2 = 0 then n % 2^32 else n / 2^32 % 2^32

theorem codeArrayH_eq (rv : List FE2) (c : ℕ) : codeArrayH rv.toArray c = codeF rv c := by
  simp only [codeArrayH, codeF, toArray_getD]

/-- The low subfield projection is exactly coordinate zero. -/
def tauH (x : FE2) : FE2 := coordH x 0

theorem tauH_eq : tauH = tauF := by
  funext x
  rw [tauH, coordH_eq]
  simp [coordF, tauF]

def respCoefH (rv : List FE2) : Array FE2 :=
  let a := rv.toArray
  (Array.range 545).map fun c => FE2.ofK (kOfNatH (codeArrayH a c))

theorem respCoefH_eq (rv : List FE2) : respCoefH rv = respCoef rv := by
  simp only [respCoefH, respCoef, kOfNatH_eq, codeArrayH_eq]

/-- `GEFG` on arrays and `sumDiv`. -/
def GEFH (NP NQ : Array FE2) (z : FE2) (eT : Array FE2) (π : ByteArray)
    (svA vA γA : Array FE2) (r : RowsF) (k : ℕ) (xK : FK) (nw : List FK) (ζ : FE2) : FE2 :=
  let Gs : Array FE2 := (Array.range 32).map fun j => laneF64 false π r r.os[k]? j
  let xF := FE2.ofK xK
  let T1 := sumDiv (fun t => m2B (γA.getD t 0)
    ((rowEvalH Gs (svA.getD (2*t+1) 0) 32 0) + vA.getD t 0))
      (fun t => xF + svA.getD (2 * t) 0) 152
  let pg := sumRangeFE2 16 fun u => m2B (γA.getD (152 + u) 0) (novN nw u)
  let Lr := ∑ j ∈ range 32, ∑ a : Fin 4, coordH (Gs.getD j 0) a * eT.getD (4*j+a.val) 0
  let W := WFG NP NQ z xF
  let Nh := FE2.ofK (nw.getD 4 0) + ζ
  T1 + m2B (m2B pg Lr + W) Nh⁻¹

theorem GEFH_eq (NP NQ : Array FE2) (z : FE2) (eT : Array FE2) (π : ByteArray) (sv v γv : List FE2)
    (r : RowsF) (k : ℕ) (xK : FK) (nw : List FK) (ζ : FE2) :
    GEFH NP NQ z eT π sv.toArray v.toArray γv.toArray r k xK nw ζ =
      GEFG (powTab sv) NP NQ z eT π sv v γv r k xK nw ζ := by
  simp only [GEFH, GEFG, sumDiv_eq, toArray_getD, coordH_eq]
  congr 1
  simp only [sumRangeFE2_eq, m2B_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [rowEvalH_tab _ sv t (mem_range.mp ht)]

/-- `fTermPQG` on arrays and `GEFH`. -/
def fTermPQH (sv v : List FE2) (bo : OutDF) : VF Bool :=
  VF.bind (fGrpT (2 ^ 60) 167) fun γv => VF.bind (fE2ReadsB 273) fun rv => VF.bind fSep fun _ =>
  VF.bind (fGrpT 2220641374847 1) fun qv => VF.bind (fQuery 1 (posListF 22 5 9 qv)) fun r => fun π tr =>
    let A := respCoefH rv
    let NP := nodeP (fun u => γv.getD (152 + u) 0) (fun u => bo.V.getD u 0)
    let NQ := nodeQ NP
    let z := W4F 16 * bo.ζ
    let eT := (Array.range 128).map (eqAtF (bo.rs.take 7))
    let svA := sv.toArray
    let vA := v.toArray
    let γA := γv.toArray
    if (List.finRange 9).all (fun k =>
        let xK := kOfNat (posNF 22 5 qv k)
        let nw := nwF xK
        tauH (GEFH NP NQ z eT π svA vA γA r k xK nw bo.ζ) == respJ A nw)
    then some (true, tr) else none

theorem fTermPQH_eq : fTermPQH = fTermPQ pvF respF := by
  rw [← fTermPQG_eq]
  funext sv v bo
  simp only [fTermPQH, fTermPQG, GEFH_eq, respCoefH_eq, tauH_eq]

/-- Fixed nodes and totalized normalization factors for the six basis polynomials. -/
def spanNodesH : Array (Array FE2) :=
  (Array.range 6).map fun k => (Array.range (2 ^ k)).map (spanPtF k)

def spanNormH : Array FE2 := (Array.range 6).map fun k =>
  (∏ v ∈ range (2 ^ k), (FE2.ofK (gamF k) + spanPtF k v) : FE2)⁻¹

def pkTableH (y : FE2) : Array FE2 := (Array.range 6).map fun k =>
  let a := spanNodesH.getD k #[]
  (∏ v ∈ range (2 ^ k), (y + a.getD v 0)) * spanNormH.getD k 0

theorem pkTableH_get (y : FE2) (k : ℕ) (hk : k < 6) : (pkTableH y).getD k 0 = PkF k y := by
  unfold pkTableH spanNodesH spanNormH PkF
  rw [getD_mapRange _ _ _ _ hk]
  dsimp only
  rw [getD_mapRange _ _ _ _ hk, getD_mapRange _ _ _ _ hk]
  apply congrArg (· * _)
  refine prod_congr rfl fun v hv => ?_
  rw [getD_mapRange _ _ _ _ (mem_range.mp hv)]

def hAtH (h : List FE2) (ζ : FE2) : FE2 :=
  let a := pkTableH ζ
  ∑ c ∈ range 35, h.getD c 0 * ∏ k ∈ range 6, if c.testBit k then a.getD k 0 else 1

theorem hAtH_eq (h : List FE2) (ζ : FE2) : hAtH h ζ = hAtF h ζ := by
  unfold hAtH hAtF XpF
  refine sum_congr rfl fun c _ => congrArg (_ * ·) (prod_congr rfl fun k hk => ?_)
  rw [pkTableH_get _ _ (mem_range.mp hk)]

def v15H (rs h V : List FE2) (ζ : FE2) : FE2 :=
  (hAtH h ζ + ∑ u ∈ range 15, eqAtF ((rs.drop 7).take 4) u * V.getD u 0) * (r58F rs)⁻¹

theorem v15H_eq (rs h V : List FE2) (ζ : FE2) : v15H rs h V ζ = v15F rs h V ζ := by
  rw [v15H, hAtH_eq, v15F]

def fInnerH (φ : List FE2 → FE2) (σ : FE2) : VF OutDF :=
  VF.bind (fRoundsD 11 (σ, [])) fun st =>
  VF.bind (fE2Reads 35) fun h =>
  VF.guard (decide (st.1 = ∑ c ∈ range 35, φ (st.2 ++ bitsF 6 c) * h.getD c 0)) <|
  VF.bind (fGrpT (2 ^ 58) 0) fun zv =>
  VF.guard (decide ((zv.getD 0 0).im ≠ 0)) <|
  VF.bind (fE2Reads 15) fun V =>
  VF.guard (decide (r58F st.2 ≠ 0)) <|
  VF.pure ⟨st.2, h, zv.getD 0 0, V ++ [v15H st.2 h V (zv.getD 0 0)]⟩

theorem fInnerH_eq : fInnerH = fInnerD := by
  funext φ σ
  simp only [fInnerH, fInnerD, v15H_eq]

/-- `fFinPQ` on `fTermPQH`. -/
def fFinPQH (φ : List FE2 → FE2) (σ : FE2) (sv v : List FE2) : VF Bool :=
  VF.bind (fInnerH φ σ) fun bo => fTermPQH sv v bo

theorem fFinPQH_eq : fFinPQH = fFinPQ pvF respF := by
  funext φ σ sv v
  simp only [fFinPQH, fFinPQ, fTermPQH_eq, fInnerH_eq]

end Lvm6.Subfield32.Fast

namespace Lvm6.Subfield32.Fast.StepH
open Lvm6.V RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Deployed

/-! A claim on the 17 index bits is a sum of products of univariate affine factors.
At the two Boolean endpoints we store the factors themselves. -/
structure Term where
  scale : FE2
  coeff : ℕ → FE2 × FE2

def factor (p : Term) (i : ℕ) (x : FE2) : FE2 :=
  let a := p.coeff i
  a.1 + x * (a.2 - a.1)

noncomputable def factorD (p : Term) (i : ℕ) (x : E2) : E2 :=
  FE2.toE2 (p.coeff i).1 + x * (FE2.toE2 (p.coeff i).2 - FE2.toE2 (p.coeff i).1)

def weight : List Term → List FE2 → FE2
  | [], _ => 0
  | p :: ps, x => p.scale * prodLF (factor p) 17 x + weight ps x

noncomputable def wtD : List Term → List E2 → E2
  | [], _ => 0
  | p :: ps, x => FE2.toE2 p.scale * Deployed.prodL (factorD p) 17 x + wtD ps x

noncomputable def wt (ps : List Term) : Deployed.WtE.Wt (0 + 5) := (12, wtD ps)

theorem weight_ok (ps : List Term) : WR 12 5 (wt ps) (weight ps) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · change Lvm6.Whir.MA 17 (wtD ps)
    induction ps with
    | nil => exact Deployed.MA_zero 17
    | cons p ps ih =>
      exact Deployed.MA_add (Deployed.MA_mul_const _ (Deployed.MA_prodL 17 (factorD p)
        (fun i x => by unfold factorD; ring))) ih
  · change ∀ x, wtD ps (x.map FE2.toE2) = FE2.toE2 (weight ps x)
    induction ps with
    | nil => exact fun _ => rfl
    | cons p ps ih =>
      intro x
      rw [wtD, weight, toE2_add', toE2_mul', ih,
        Fast.toE2_prodLF 17 (factor p) (factorD p) (fun i _ u => by
          simp only [factor, factorD, toE2_add', toE2_mul', toE2_sub'])]

/-- [0,69888) partitions into aligned blocks of 2^16, 2^12 and 2^11.
Each block fixes all upper bits and lets the low bits vary independently. -/
def block (a : FE2) (f : ℕ → FE2 × FE2) (start bits : ℕ) : Term :=
  ⟨a, fun i =>
    let c := f i
    if i < bits then c else if start.testBit i then (0,c.2) else (c.1,0)⟩

def addColumn (a : FE2) (f : ℕ → FE2 × FE2) (ps : List Term) : List Term :=
  block a f 0 16 :: block a f 65536 12 :: block a f 69632 8 :: ps

def vanish (rs : List FE2) (x : FE2) : FE2 := rs.foldl (fun y r => y * (y + r)) x

def roots (v : List FE2) : List FE2 :=
  v.foldl (fun rs x => rs ++ [vanish rs x]) []

def roots17 : List FE2 := roots ((List.range 17).map (fun i => ptF (2 ^ i)))
def roots7 : List FE2 :=
  let den := (roots17.getD 10 0)⁻¹
  roots ((List.range 7).map fun i => vanish (roots17.take 10) (ptF (2 ^ (10+i))) * den)

def normalize (rs : List FE2) : List (FE2 × FE2) := rs.map (fun r => (r, r⁻¹))
def base17 := normalize roots17
def base7 := normalize roots7

/-- Factors of the novel polynomial basis, from least to most significant bit. -/
def basis (table : List (FE2 × FE2)) (x : FE2) : Array FE2 :=
  (table.foldl (fun (s : FE2 × Array FE2) p =>
    (s.1 * (s.1 + p.1), s.2.push (s.1 * p.2))) (x,#[])).2

def expand (v : Array FE2) (n : ℕ) : Array FE2 := Id.run do
  let mut a : Array FE2 := #[1]
  for i in [:n] do
    let z := v[i]?.getD 0
    for j in [:a.size] do
      a := a.push (a[j]?.getD 0 * z)
  return a

def theta : ℕ → FE2
  | 0 => 1
  | 1 => ⟨⟨2⟩,0⟩
  | 2 => ⟨0,1⟩
  | _ => ⟨0,⟨2⟩⟩

def orbit (x : FE2) : Array FE2 := Id.run do
  let mut z := x
  let mut a := #[x]
  for _ in [:3] do
    for _ in [:32] do z := z*z
    a := a.push z
  return a

def thetaConj := (Array.range 4).map fun i => orbit (theta i)

structure Projection where
  conj : Array FE2
  invDen : Array FE2
  mask : Array (Array FE2)

def projection (zs : List FE2) : Projection :=
  let c := orbit (zs.getD 0 0)
  let den := (Array.range 4).map fun i =>
    ((Array.range 4).foldl (fun p j =>
      if i == j then p else p * (c[i]?.getD 0 - c[j]?.getD 0)) (1 : FE2))⁻¹
  let mask := (Array.range 4).map fun i => (zs.tail.toArray.map fun z => tauF (z * theta i))
  ⟨c, den, mask⟩

def dot (a b : Array FE2) : FE2 := Id.run do
  let mut t : FE2 := 0
  for i in [:min a.size b.size] do t := t + a[i]?.getD 0 * b[i]?.getD 0
  return t

/-- Interpolate the four coordinate representatives at the conjugates of ζ.
Using products with one factor omitted also works at an interpolation point. -/
def Projection.atPoint (p : Projection) (v : Array FE2) (a : Array FE2) : FE2 :=
  let x := v[10]?.getD 0
  let ds := p.conj.map fun z => x - z
  let m := ds.foldl (· * ·) 1
  let l := (Array.range 4).map fun i =>
    (Array.range 4).foldl (fun t j => if i == j then t else t * ds[j]?.getD 0) (p.invDen[i]?.getD 0)
  let small := expand v 4
  let result := (Array.range 4).map fun i =>
    dot (thetaConj[i]?.getD #[]) l + m * dot (p.mask[i]?.getD #[]) small
  dot result a

def coords (x : FE2) : Array FE2 := Array.ofFn fun i : Fin 4 => coordF x i

/-- Public coefficients are computed before using the opened row values. -/
def columns (chi qv : List FE2) : Array (FE2 × Array FE2) × FE2 := Id.run do
  let γ := qv.getD 7 0
  let mut t := γ * γ
  let mut cols := #[]
  for j in [:39] do
    let x := if j < 8 then chi.getD j 0 else ptF (posNF 23 5 qv (j-8))
    cols := cols.push (t, basis base17 x)
    t := t * γ
  return (cols,t)

def nextTerms (cols : Array (FE2 × Array FE2) × FE2) (r zs : List FE2) : List Term :=
  let ps := cols.1.foldl (fun a c => addColumn c.1 (fun j => (1,c.2[j]?.getD 0)) a) []
  let b := basis base7 (zs.getD 0 0)
  addColumn cols.2 (fun i => if i < 10 then (1 - r.getD i 0,r.getD i 0) else (1,b[i-10]?.getD 0)) ps

def nextTarget (cols : Array (FE2 × Array FE2) × FE2) (pins h zs vals : List FE2) : FE2 := Id.run do
  let p := projection zs
  let mut σ : FE2 := 0
  for j in [:cols.1.size] do
    let c := cols.1[j]?.getD (0,#[])
    let a := if j < 8 then (Array.range 4).map fun i => pins.getD (8*i+j) 0
             else coords (vals.getD (j-8) 0)
    σ := σ + c.1 * p.atPoint c.2 a
  return σ + cols.2 * dot h.toArray (expand (basis base7 (zs.getD 0 0)) 6)

/-- Reuse the proven coordinate table for the 31 opened rows. -/
def coordsH (x : FE2) : Array FE2 := Array.ofFn fun i : Fin 4 => coordH x i

theorem coordsH_eq : coordsH = coords := by
  funext x
  simp only [coordsH, coords, coordH_eq]

def projectionH (zs : List FE2) : Projection :=
  let c := orbit (zs.getD 0 0)
  let den := (Array.range 4).map fun i =>
    ((Array.range 4).foldl (fun p j =>
      if i == j then p else p * (c[i]?.getD 0 - c[j]?.getD 0)) (1 : FE2))⁻¹
  let mask := (Array.range 4).map fun i => (zs.tail.toArray.map fun z => tauH (z * theta i))
  ⟨c, den, mask⟩

theorem projectionH_eq : projectionH = projection := by
  unfold projectionH projection
  simp only [tauH_eq]

def nextTargetH (cols : Array (FE2 × Array FE2) × FE2) (pins h zs vals : List FE2) : FE2 := Id.run do
  let p := projectionH zs
  let mut σ : FE2 := 0
  for j in [:cols.1.size] do
    let c := cols.1[j]?.getD (0,#[])
    let a := if j < 8 then (Array.range 4).map fun i => pins.getD (8*i+j) 0
             else coordsH (vals.getD (j-8) 0)
    σ := σ + c.1 * p.atPoint c.2 a
  return σ + cols.2 * dot h.toArray (expand (basis base7 (zs.getD 0 0)) 6)

theorem nextTargetH_eq : nextTargetH = nextTarget := by
  unfold nextTargetH nextTarget
  simp only [coordsH_eq, projectionH_eq]

/-- The stack bits are last in the caller's weight and first in the fold order. -/
def checkSC (f : List FE2 → FE2) (rs : List RndF) (st : FE2 × List FE2) (h : List FE2) : Bool :=
  let α := alphasF 6 rs
  decide (st.1 = sumR (fun i => f (st.2 ++ cubePtF 6 i ++ α) * h.getD i 0) 64)

/-- Fast zero-alloc sparse dot product over 6 upper bits for `Term` evaluation at `rs ++ bitsF 6 c`. -/
def dotBits (f : ℕ → FE2 × FE2) (h : ℕ → FE2) : ℕ → ℕ → FE2
  | 0, base => h base
  | k + 1, base =>
    let ab := f k
    let v0 := if ab.1 == 0 then 0 else ab.1 * dotBits f h k base
    let v1 := if ab.2 == 0 then 0 else ab.2 * dotBits f h k (base + 2 ^ k)
    v0 + v1

theorem dotBits_eq (f : ℕ → FE2 × FE2) (h : ℕ → FE2) :
    ∀ (k base : ℕ), dotBits f h k base =
      ∑ c ∈ Finset.range (2 ^ k), (∏ j ∈ Finset.range k, if c.testBit j then (f j).2 else (f j).1) * h (base + c)
  | 0, base => by simp [dotBits]
  | k + 1, base => by
    unfold dotBits
    dsimp only
    have hz0 : (if ((f k).1 == 0) = true then (0 : FE2) else (f k).1 * dotBits f h k base) =
        (f k).1 * dotBits f h k base := by
      split_ifs with hz
      · have h0 : (f k).1 = 0 := beq_iff_eq.mp hz; rw [h0, zero_mul]
      · rfl
    have hz1 : (if ((f k).2 == 0) = true then (0 : FE2) else (f k).2 * dotBits f h k (base + 2 ^ k)) =
        (f k).2 * dotBits f h k (base + 2 ^ k) := by
      split_ifs with hz
      · have h0 : (f k).2 = 0 := beq_iff_eq.mp hz; rw [h0, zero_mul]
      · rfl
    rw [hz0, hz1, dotBits_eq f h k base, dotBits_eq f h k (base + 2 ^ k),
      Nat.pow_succ', Nat.two_mul, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := Finset.mem_range.mp hc
      rw [Finset.prod_range_succ, Nat.testBit_lt_two_pow hc']
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := Finset.mem_range.mp hc
      have hb : ∀ j < k, (2 ^ k + c).testBit j = c.testBit j := fun j hj => by
        rw [show 2 ^ k + c = 2 ^ k * 1 + c by ring, Nat.testBit_two_pow_mul_add _ hc', if_pos hj]
      have hbk : (2 ^ k + c).testBit k = true := by
        rw [show 2 ^ k + c = 2 ^ k * 1 + c by ring, Nat.testBit_two_pow_mul_add _ hc',
          if_neg (Nat.lt_irrefl k), Nat.sub_self]; rfl
      have hprod : (∏ j ∈ Finset.range k, if (2 ^ k + c).testBit j then (f j).2 else (f j).1) =
          ∏ j ∈ Finset.range k, if c.testBit j then (f j).2 else (f j).1 :=
        Finset.prod_congr rfl fun j hj => by rw [hb j (Finset.mem_range.mp hj)]
      rw [Finset.prod_range_succ, hbk, ite_eq_left rfl, hprod,
        show base + (2 ^ k + c) = base + 2 ^ k + c by omega]
      ring

theorem prodLF_append_eq : ∀ (m n : ℕ) (a : ℕ → FE2 → FE2) (r s : List FE2),
    r.length = m → prodLF a (m + n) (r ++ s) = prodLF a m r * prodLF (fun i => a (m + i)) n s
  | 0, n, a, [], s, _ => by simp [prodLF]
  | m + 1, n, a, x :: r, s, hr => by
    rw [Nat.succ_add, List.cons_append, prodLF, prodLF, List.headD_cons, List.tail_cons,
      List.headD_cons, List.tail_cons, prodLF_append_eq m n (fun i => a (i + 1)) r s (by simpa using hr), mul_assoc]
    rw [show (fun i => a (m + i + 1)) = (fun i => a (m + 1 + i)) from funext fun i => by congr 1; omega]

theorem prodLF_factor_bitsF (p : Term) (m : ℕ) : ∀ (k base c : ℕ),
    prodLF (fun j => factor p (m + base + j)) k ((List.range k).map fun i => if c.testBit (base + i) then (1 : FE2) else 0) =
      ∏ j ∈ Finset.range k, if c.testBit (base + j) then (p.coeff (m + base + j)).2 else (p.coeff (m + base + j)).1
  | 0, base, c => by simp [prodLF]
  | k + 1, base, c => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, prodLF, List.headD_cons, List.tail_cons,
      Finset.prod_range_succ']
    have h0 : factor p (m + base + 0) (if c.testBit (base + 0) then 1 else 0) =
        if c.testBit (base + 0) then (p.coeff (m + base + 0)).2 else (p.coeff (m + base + 0)).1 := by
      unfold factor; split_ifs <;> ring
    have hmap : (List.map ((fun i => if c.testBit (base + i) then (1 : FE2) else 0) ∘ (· + 1)) (List.range k)) =
        (List.range k).map fun i => if c.testBit (base + 1 + i) then (1 : FE2) else 0 := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, show base + (i + 1) = base + 1 + i by omega]
    rw [h0, hmap]
    have ih := prodLF_factor_bitsF p m k (base + 1) c
    have hfun : (fun j => factor p (m + base + (j + 1))) = (fun j => factor p (m + (base + 1) + j)) := by
      funext j; congr 1; omega
    rw [hfun, ih, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [show base + (j + 1) = base + 1 + j by omega, show m + (base + 1) + j = m + base + (j + 1) by omega]

def dotTerms (terms : List Term) (rs : List FE2) (h : Array FE2) : FE2 :=
  let hf : ℕ → FE2 := fun c => if c < 35 then h.getD c 0 else 0
  terms.foldl (fun acc p => acc + p.scale * prodLF (factor p) 11 rs * dotBits (fun j => p.coeff (11 + j)) hf 6 0) 0

theorem dotTerms_eq (terms : List Term) (rs : List FE2) (hr : rs.length = 11) (h : List FE2) :
    dotTerms terms rs h.toArray = ∑ c ∈ Finset.range 35, weight terms (rs ++ bitsF 6 c) * h.getD c 0 := by
  let hf : ℕ → FE2 := fun c => if c < 35 then h.toArray.getD c 0 else 0
  have hfold : ∀ (ts : List Term) (acc : FE2),
      ts.foldl (fun a p => a + p.scale * prodLF (factor p) 11 rs * dotBits (fun j => p.coeff (11 + j)) hf 6 0) acc =
        acc + ∑ c ∈ Finset.range 35, weight ts (rs ++ bitsF 6 c) * h.getD c 0 := by
    intro ts
    induction ts with
    | nil => intro acc; simp [weight]
    | cons p ps ih =>
      intro acc
      rw [List.foldl_cons, ih]
      have hp : p.scale * prodLF (factor p) 11 rs * dotBits (fun j => p.coeff (11 + j)) hf 6 0 =
          ∑ c ∈ Finset.range 35, (p.scale * prodLF (factor p) 17 (rs ++ bitsF 6 c)) * h.getD c 0 := by
        rw [dotBits_eq, Finset.mul_sum]
        rw [← Finset.sum_subset (s₁ := Finset.range 35) (s₂ := Finset.range (2 ^ 6)) (Finset.range_mono (by decide))
          (fun x _ hx => by simp [hf, show ¬ x < 35 from by simpa using hx])]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc' := Finset.mem_range.mp hc
        have hget : hf (0 + c) = h.getD c 0 := by
          simp only [hf, Nat.zero_add, ite_eq_left hc', Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
            List.getElem?_toArray]
        rw [hget, prodLF_append_eq 11 6 (factor p) rs (bitsF 6 c) hr]
        have h6 := prodLF_factor_bitsF p 11 6 0 c
        simp only [Nat.add_zero, Nat.zero_add] at h6
        change _ = (p.scale * (prodLF (factor p) 11 rs * prodLF (fun i => factor p (11 + i)) 6 (bitsF 6 c))) * h.getD c 0
        rw [show bitsF 6 c = (List.range 6).map fun i => if c.testBit i then (1 : FE2) else 0 from rfl, h6]
        ring
      have hsum : (∑ c ∈ Finset.range 35, weight (p :: ps) (rs ++ bitsF 6 c) * h.getD c 0) =
          (∑ c ∈ Finset.range 35, (p.scale * prodLF (factor p) 17 (rs ++ bitsF 6 c)) * h.getD c 0) +
            ∑ c ∈ Finset.range 35, weight ps (rs ++ bitsF 6 c) * h.getD c 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by simp only [weight]; ring
      rw [hp, hsum, add_assoc]
  rw [dotTerms, hfold terms 0, zero_add]

def fInnerTerm (terms : List Term) (σ : FE2) : VF OutDF :=
  VF.bind (fRoundsD 11 (σ, [])) fun st =>
  VF.bind (fE2Reads 35) fun h =>
  VF.guard (decide (st.1 = dotTerms terms st.2 h.toArray)) <|
  VF.bind (fGrpT (2 ^ 58) 0) fun zv =>
  VF.guard (decide ((zv.getD 0 0).im ≠ 0)) <|
  VF.bind (fE2Reads 15) fun V =>
  VF.guard (decide (r58F st.2 ≠ 0)) <|
  VF.pure ⟨st.2, h, zv.getD 0 0, V ++ [v15H st.2 h V (zv.getD 0 0)]⟩

theorem fInnerTerm_eq (terms : List Term) (σ : FE2) (π : ByteArray) (tr : List NV) :
    fInnerTerm terms σ π tr = fInnerH (weight terms) σ π tr := by
  unfold fInnerTerm fInnerH VF.bind
  have hlen : ∀ (k : ℕ) (st : FE2 × List FE2) (π : ByteArray) (tr : List NV) (st' : FE2 × List FE2) (tr' : List NV),
      fRoundsD k st π tr = some (st', tr') → st'.2.length = st.2.length + k := by
    intro k
    induction k with
    | zero => intro st π tr st' tr' h; simp [fRoundsD, VF.pure] at h; rcases h with ⟨rfl, _⟩; simp
    | succ k ih =>
      intro st π tr st' tr' h
      change (fRoundD st π tr).bind (fun p => fRoundsD k p.1 π p.2) = some (st', tr') at h
      cases h1 : fRoundD st π tr with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1, Option.bind_some] at h
        have h1len : p.1.2.length = st.2.length + 1 := by
          unfold fRoundD VF.bind at h1
          cases ha : fE2Reads 2 π tr with
          | none => rw [ha] at h1; cases h1
          | some pa =>
            rw [ha, Option.bind_some] at h1
            dsimp only at h1
            cases hb : fGrpT (2 ^ 62) 0 π pa.2 with
            | none => rw [hb] at h1; cases h1
            | some pb =>
              rw [hb, Option.bind_some] at h1
              simp only [VF.pure, Option.some.injEq] at h1
              rw [← h1]; simp
        have := ih p.1 π p.2 st' tr' h
        omega
  cases hr : fRoundsD 11 (σ, []) π tr with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    have hp : p.1.2.length = 11 := by simpa using hlen 11 (σ, []) π tr p.1 p.2 hr
    cases hh : fE2Reads 35 π p.2 with
    | none => rfl
    | some ph =>
      simp only [Option.bind_some]
      rw [dotTerms_eq terms p.1.2 hp ph.1]

def fFinPQTerm (terms : List Term) (σ : FE2) (sv v : List FE2) : VF Bool :=
  VF.bind (fInnerTerm terms σ) fun bo => fTermPQH sv v bo

theorem fFinPQTerm_eq (terms : List Term) (σ : FE2) (sv v : List FE2) (π : ByteArray) (tr : List NV) :
    fFinPQTerm terms σ sv v π tr = fFinPQ pvF respF (weight terms) σ sv v π tr := by
  rw [← fFinPQH_eq]
  unfold fFinPQTerm fFinPQH VF.bind
  rw [fInnerTerm_eq]

def finishF (chi pins h r zs qv sv v values : List FE2) : VF Bool :=
  let cols := columns chi qv
  VF.bind fReadF fun σ =>
  VF.guard (decide (σ = nextTargetH cols pins h zs values)) <|
    fFinPQTerm (nextTerms cols r zs) σ sv v

noncomputable def finishP (chi pins h r zs qv sv v values : List FE2) : VerifierProgram Bool :=
  let cols := columns chi qv
  e2Read >>= fun σ =>
  VerifierProgram.require (σ = FE2.toE2 (nextTarget cols pins h zs values)) >>= fun _ =>
  Lvm6.Whir.PQ.finPQP Lvm6.Whir.chalE2T
    (Lvm6.Whir.PQ.TermP1.V2 Lvm6.Whir.PQ.BLD.bFmt)
    (wt (nextTerms cols r zs)) σ (Lvm6.Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2)

theorem tw_finish (chi pins h r zs qv sv v values : List FE2) (hsv : smpOKF sv = true) :
    TwinF id (finishP chi pins h r zs qv sv v values) (finishF chi pins h r zs qv sv v values) := by
  unfold finishP finishF
  rw [nextTargetH_eq]
  refine tw_bind tw_e2Read fun σ => tw_guard _ _ (toE2_eq_iff _ _) ?_
  intro π tr
  rw [fFinPQTerm_eq]
  exact tw_finPQ Lvm6.Whir.PQ.BLD.bFmt pvF respF pvOK (respOK _) _ _ σ sv v (weight_ok _) hsv π tr

/-- The reference interpreter uses the verifier's abstract rows. The fast interpreter
reads lanes from the raw proof at the offsets supplied by the compact driver. -/
noncomputable def valuesP (rs : List RndF) (hi qv : List FE2) (rows : List (List K)) : List FE2 :=
  List.ofFn fun k : Fin 31 =>
    Fast.valAtF 16 6 rs hi (posNF 23 5 qv k)
      (fun s => FE2.ofE2 (Deployed.laneVal true (rows.getD k []) s))

theorem values_eq (π : ByteArray) (rows : RowsF) (rs : List RndF) (hi qv : List FE2) :
    valuesP rs hi qv (rows.dec π) = Fast.valsMidF true 16 6 23 5 31 rs π hi qv rows := by
  unfold valuesP Fast.valsMidF
  exact congrArg List.ofFn (funext fun k => by
    simp only [laneVal64_eq, FE2.ofE2_toE2])

def afterF (rs : List RndF) (hi chi pins h r zs sv v qv : List FE2) : VF Bool :=
  VF.bind (fQuery 0 (posListF 23 5 31 qv)) fun rows => fun π tr =>
    finishF chi pins h r zs qv sv v (Fast.valsMidFB true 16 6 23 5 31 rs π hi qv rows) π tr

noncomputable def afterP (rs : List RndF) (hi chi pins h r zs sv v qv : List FE2) : VerifierProgram Bool :=
  VerifierProgram.queryOpenings 0 (posListF 23 5 31 qv) >>= fun rows =>
    finishP chi pins h r zs qv sv v (valuesP rs hi qv rows)

theorem tw_after (rs : List RndF) (hi chi pins h r zs sv v qv : List FE2)
    (hsv : smpOKF sv = true) :
    TwinF id (afterP rs hi chi pins h r zs sv v qv) (afterF rs hi chi pins h r zs sv v qv) := by
  unfold afterP afterF
  refine tw_bindR (twin_query 0 (posListF 23 5 31 qv)) fun π rows a ha tr => ?_
  subst a
  rw [values_eq, Fast.valsMidFB_eq, Fast.valsMidFH_eq]
  exact tw_finish _ _ _ _ _ _ _ _ _ hsv π tr

noncomputable def wordsF (l : List E2) := l.map FE2.ofE2
theorem words_roundtrip (l : List FE2) : wordsF (l.map FE2.toE2) = l := by
  simp [wordsF, List.map_map, Function.comp_def, FE2.ofE2_toE2]

noncomputable def rnd (r : Lvm6.Whir.Rnd E2) : RndF :=
  ⟨FE2.ofE2 r.u₀, FE2.ofE2 r.w, FE2.ofE2 r.c₀, FE2.ofE2 r.c₁, FE2.ofE2 r.α, FE2.ofE2 r.β⟩
theorem rnd_roundtrip (rs : List RndF) : (rs.map RndF.dec).map rnd = rs := by
  have h : rnd ∘ RndF.dec = id := by
    funext r
    cases r
    simp [rnd, RndF.dec, FE2.ofE2_toE2]
  rw [List.map_map, h, List.map_id]

def sampleF (rs : List RndF) (hi chi pins h r zs : List FE2) : VF Bool :=
  VF.bind fRead fun _ =>
  VF.bind (fCommit 22 64) fun _ =>
  VF.bind (fDraws 304) fun sv =>
  VF.guard (smpOKF sv) <|
  VF.bind (fE2Reads 152) fun v =>
  VF.bind fSep fun _ =>
  VF.bind (fGrpT 6658239364540 7) fun qv =>
  afterF rs hi chi pins h r zs sv v qv

noncomputable def sampleP (rs : List RndF) (hi chi pins h r zs : List FE2) : VerifierProgram Bool :=
  VerifierProgram.readScalar >>= fun _ =>
  VerifierProgram.readCommitment 22 64 >>= fun _ =>
  drawsE2 304 >>= fun sv =>
  VerifierProgram.require (smpOKF (wordsF sv) = true) >>= fun _ =>
  e2Reads 152 >>= fun v =>
  Lvm6.Whir.chalE2.sep >>= fun _ =>
  Lvm6.Whir.chalE2T.grpT 6658239364540 7 >>= fun qv =>
  afterP rs hi chi pins h r zs (wordsF sv) (wordsF v) (wordsF qv)

theorem tw_sampleH (rs : List RndF) (hi chi pins h r zs : List FE2) :
    TwinF id (sampleP rs hi chi pins h r zs) (sampleF rs hi chi pins h r zs) := by
  unfold sampleP sampleF
  refine tw_skipRead (tw_bind (tw_commit 22 64) fun _ => tw_bind (tw_draws 304) fun sv => ?_)
  simp only [words_roundtrip]
  refine tw_guardP _ _ Iff.rfl fun hsv => tw_bind (tw_e2Reads 152) fun v =>
    tw_bind tw_sep fun _ => tw_bind (tw_grpT 6658239364540 7) fun qv => ?_
  simp only [words_roundtrip]
  exact tw_after _ _ _ _ _ _ _ _ _ _ hsv

def validPins (chi : List FE2) : Bool := chi.all (fun x => decide (x.im ≠ 0))

abbrev CheckH := List RndF → FE2 × List FE2 → List FE2 → Bool

def scWith (test : CheckH) (v : FE2) (rs : List RndF) (hi chi pins : List FE2) : VF Bool :=
  VF.bind (fRoundsD 10 (foldsCF 6 rs v, [])) fun st =>
  VF.bind (fE2Reads 64) fun h =>
  VF.guard (test rs st h) <|
  VF.bind (fGrpT (2 ^ 54) 15) fun zs =>
  VF.guard (decide ((zs.getD 0 0).im ≠ 0)) <|
  sampleF rs hi chi pins h st.2 zs

def scF (f : List FE2 → FE2) := scWith (checkSC f)

noncomputable def scP (f : List FE2 → FE2) (v : FE2) (rs : List RndF) (hi chi pins : List FE2) :
    VerifierProgram Bool :=
  Lvm6.Whir.PQ.CNPD.roundsD 10 (dSt (foldsCF 6 rs v, [])) >>= fun st =>
  e2Reads 64 >>= fun h =>
  VerifierProgram.require (checkSC f rs (FE2.ofE2 st.1, wordsF st.2) (wordsF h) = true) >>= fun _ =>
  Lvm6.Whir.chalE2T.grpT (2 ^ 54) 15 >>= fun zs =>
  VerifierProgram.require ((wordsF zs |>.getD 0 0).im ≠ 0) >>= fun _ =>
  sampleP rs hi chi pins (wordsF h) (wordsF st.2) (wordsF zs)

theorem tw_scH (f : List FE2 → FE2) (v : FE2) (rs : List RndF) (hi chi pins : List FE2) :
    TwinF id (scP f v rs hi chi pins) (scF f v rs hi chi pins) := by
  unfold scP scF scWith
  refine twP_bind (tw_roundsD 10 (foldsCF 6 rs v, [])) fun st _ => tw_bind (tw_e2Reads 64) fun h => ?_
  simp only [dSt, FE2.ofE2_toE2, words_roundtrip, Prod.mk.eta]
  refine tw_guard _ _ Iff.rfl (tw_bind (tw_grpT (2 ^ 54) 15) fun zs => ?_)
  simp only [words_roundtrip]
  exact tw_guard _ _ decide_eq_true_iff.symm (tw_sampleH _ _ _ _ _ _ _)

def fwWith (test : CheckH) (v : FE2) : VF Bool :=
  VF.bind (fRoundsT 5706722233742883 6) fun rs =>
  VF.bind (fE2Reads 6) fun hi =>
  VF.bind (fGrpT (2 ^ 64) 7) fun chi =>
  VF.guard (validPins chi) <|
  VF.bind (fE2Reads 32) fun pins =>
  scWith test v rs hi chi pins

def fwStepH (f : List FE2 → FE2) := fwWith (checkSC f)

noncomputable def whirStepH (cl : StackClaim6) : VerifierProgram Bool :=
  Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T 5706722233742883 6 >>= fun rs =>
  e2Reads 6 >>= fun hi =>
  Lvm6.Whir.chalE2T.grpT (2 ^ 64) 7 >>= fun chi =>
  VerifierProgram.require (validPins (wordsF chi) = true) >>= fun _ =>
  e2Reads 32 >>= fun pins =>
  scP (fun x => FE2.ofE2 (cl.1 (x.map FE2.toE2))) (FE2.ofE2 cl.2)
    (rs.map rnd) (wordsF hi) (wordsF chi) (wordsF pins)

theorem openTwin_stepH : Lvm6.KBB.Four.Fast.OpenTwin whirStepH fwStepH := by
  intro c _
  unfold whirStepH fwStepH fwWith
  refine tw_bind (tw_roundsT 5706722233742883 6) fun rs => tw_bind (tw_e2Reads 6) fun hi =>
    tw_bind (tw_grpT (2 ^ 64) 7) fun chi => ?_
  simp only [words_roundtrip]
  refine tw_guard _ _ Iff.rfl (tw_bind (tw_e2Reads 32) fun pins => ?_)
  rw [rnd_roundtrip]
  simp only [words_roundtrip, FClaim.dec, FE2.ofE2_toE2, List.map_map,
    Function.comp_def, List.map_id']
  exact tw_scH _ _ _ _ _ _

end Lvm6.Subfield32.Fast.StepH

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast.StepH

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Params17BS (mchgDrawC mchgDrawKq queryT mchgQT)
open Lvm6.Whir (drawDig)
open Lvm6.BipBridge

/-- A program that commits and opens nothing meets the invariant at any index. -/
theorem mchgSubOK_of_noCapOpn {α : Type} {p : VerifierProgram α} {n0 : ℕ} (hp : NoCapOpn p) :
    MchgSubOK p n0 :=
  ⟨fun _ l ht w k _ ha => absurd ha (hp.noCommit l ht w k), fun _ l i ps k _ ha => absurd ha (hp.noQuery l i ps k),
    fun l i ps k ha => absurd ha (hp.noQuery l i ps k)⟩

theorem noCapOpn_ite (c : Prop) [Decidable c] {α : Type} (a : α) :
    NoCapOpn (if c then VerifierProgram.ret a else (VerifierProgram.fail : VerifierProgram α)) := by
  split
  · exact noCapOpn_ret a
  · exact noCapOpn_fail

/-- **A query group followed by its openings**: the group `grpT TQ k` at tree `i`, the openings at positions
`pos qv` read from the group's draws, then `afterQ`. -/
theorem mchgSubOK_grpQuery {β : Type} (TQ k i n0 : ℕ) (pos : List E2 → List ℕ)
    (afterQ : List E2 → List (List K) → VerifierProgram β)
    (hi3 : i < 2) (hin : i < n0) (hk : mchgDrawKq i ≤ k) (hTQ : TQ = mchgQT.getD i 0)
    (hlenP : ∀ qv, (pos qv).length ≤ (mchgDrawKq i + 1) * mchgDrawC i)
    (hpos : ∀ qv r (hr : r < (pos qv).length), (pos qv)[r] % 2 ^ mchgTreeHt i =
        (drawDig (mchgTreeHt i) (qv.getD (r / mchgDrawC i) 0) (r % mchgDrawC i)).val)
    (hAfterSub : ∀ qv rows, MchgSubOK (afterQ qv rows) n0)
    (hshape : ∀ qv rows, (∃ k', afterQ qv rows = .read k') ∨ (∃ b, afterQ qv rows = .ret b) ∨
      afterQ qv rows = .fail)
    (hdet : ∀ qv rows₁ rows₂ e, (afterQ qv rows₁).after [Ev.read e] ≠ some .fail →
      (afterQ qv rows₂).after [Ev.read e] ≠ some .fail →
      (afterQ qv rows₁).after [Ev.read e] = (afterQ qv rows₂).after [Ev.read e]) :
    MchgSubOK (Lvm6.Whir.chalE2T.grpT TQ k >>= fun qv =>
      VerifierProgram.queryOpenings i (pos qv) >>= afterQ qv) n0 := by
  let cont : List E2 → VerifierProgram β := fun qv => VerifierProgram.queryOpenings i (pos qv) >>= afterQ qv
  change MchgSubOK (Lvm6.Whir.chalE2T.grpT TQ k >>= cont) n0
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k' hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, l₁, l₂, rfl, h1, hl2, h2⟩
    · cases q with
      | ret qv => simp [cont, VerifierProgram.queryOpenings, VerifierProgram.bind] at heq
      | commit ht'' w'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noCommit l ht'' w'' k'')
      | fail | grind _ _ | read _ | sample _ | query _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2
          have hlen : (commits (h_pre ++ l₁ ++ [Ev.query rows])).length = n0 := by
            rw [VerifierProgram.commits_app, VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits, hn0]
          simpa [List.append_assoc] using
            (hAfterSub qv rows).hCommit (h_pre ++ l₁ ++ [Ev.query rows]) l₂' ht' w' k' hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro h_pre l i' ps k' hn0 ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, l₁, l₂, rfl, h1, hl2, h2⟩
    · cases q with
      | ret qv =>
        obtain ⟨hc, x, c0, cs, hlen, hpow, rfl, rfl⟩ := grp6T_after_ret TQ k hq
        simp only [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨hi', rfl, -⟩ := heq
        have htr : trailingSamples (h_pre ++ Ev.read x :: Ev.sample c0 :: cs.map Ev.sample) = c0 :: cs :=
          trailingSamples_grp6T h_pre x c0 cs
        rw [htr, VerifierProgram.commits_app, hc, List.append_nil, hn0, hi']
        refine ⟨hi3, hin, hlenP _, by simp only [List.length_cons, hlen]; omega, by rwa [← hTQ], ?_⟩
        intro r hr
        rw [hpos _ r hr]
        have hdiv : r / mchgDrawC i < mchgDrawKq i + 1 := by
          have hcpos : 0 < mchgDrawC i := by
            rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
          exact (Nat.div_lt_iff_lt_mul hcpos).mpr (lt_of_lt_of_le hr (hlenP _))
        have hgd : (e2OfE c0 :: cs.map e2OfE).getD (r / mchgDrawC i) 0 =
            e2OfE ((c0 :: cs).getD (r / mchgDrawC i) 0) := by
          cases hq' : r / mchgDrawC i with
          | zero => rfl
          | succ m =>
            have hm : m < cs.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
              List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
        rw [hgd]
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2
          have hlen : (commits (h_pre ++ l₁ ++ [Ev.query rows])).length = n0 := by
            rw [VerifierProgram.commits_app, VerifierProgram.commits_app,
              (noCapOpn_grpT _ _).retNC l₁ qv h1]; simp [commits, hn0]
          simpa [List.append_assoc] using
            (hAfterSub qv rows).hQuery (h_pre ++ l₁ ++ [Ev.query rows]) l₂' i' ps k' hlen h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2
  · intro l i' ps k' ha
    rcases VerifierProgram.after_bind_cases cont ha with ⟨q, hq, heq⟩ | ⟨qv, _, l₂, _, _, hl2, h2⟩
    · cases q with
      | ret qv =>
        simp only [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind,
          VerifierProgram.query.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        exact ⟨fun rows => hshape qv rows, fun rows₁ rows₂ e => hdet qv rows₁ rows₂ e⟩
      | query i'' ps'' k'' => exact absurd hq ((noCapOpn_grpT _ _).noQuery l i'' ps'' k'')
      | fail | grind _ _ | read _ | sample _ | commit _ _ _ => simp [VerifierProgram.bind] at heq
    · cases l₂ with
      | nil => exact absurd rfl hl2
      | cons e l₂' =>
        cases e with
        | query rows =>
          simp only [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2
          exact (hAfterSub qv rows).hAfterQ l₂' i' ps k' h2
        | read _ | sample _ | grind _ | commit _ _ _ =>
          simp [cont, VerifierProgram.queryOpenings, Bind.bind, VerifierProgram.bind, VerifierProgram.after] at h2

/-- **Level 1's terminal** meets the invariant at index `2`. -/
theorem termPQ_subOK {n' ℓ' ks : ℕ} (V2 : Lvm6.Whir.PQ.FinPQ Lvm6.Subfield32.Deployed.WtE n' ℓ' ks)
    (hi : V2.i = 1) (hTq : V2.Tq = mchgQT.getD 1 0) (hkq : mchgDrawKq 1 ≤ V2.kq)
    (ht : V2.t ≤ (mchgDrawKq 1 + 1) * mchgDrawC 1)
    (hpos : ∀ (qv : List E2) (k : Fin V2.t), (V2.pos (Lvm6.Whir.gv qv) k : ℕ) % 2 ^ mchgTreeHt 1 =
      (drawDig (mchgTreeHt 1) (qv.getD (k.val / mchgDrawC 1) 0) (k.val % mchgDrawC 1)).val)
    (s : Fin (ks + 1) → E2) (v : List E2) (b : V2.β) :
    MchgSubOK (Lvm6.Whir.PQ.termPQ Lvm6.Whir.chalE2T V2 s v b) 2 := by
  rw [Lvm6.Whir.PQ.termPQ, hi]
  refine mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun γv =>
    mchgSubOK_bind_noCapOpn (noCapOpn_readFs _) fun rv =>
      mchgSubOK_bind_noCapOpn noCapOpn_sep fun _ =>
        mchgSubOK_grpQuery V2.Tq V2.kq 1 2 _ _ (by decide) (by decide) hkq hTq ?_ ?_ ?_ ?_ ?_
  · intro qv; simpa [List.length_ofFn] using ht
  · intro qv r hr
    simp only [List.length_ofFn] at hr
    simp only [List.getElem_ofFn]
    exact hpos qv ⟨r, hr⟩
  · intro qv rows
    exact mchgSubOK_of_noCapOpn (noCapOpn_ite _ _)
  · intro qv rows
    split_ifs
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr rfl)
  · intro qv rows₁ rows₂ e _ _
    split_ifs <;> rfl

theorem mchgCommitSample {β : Type} (ht wd n0 : ℕ)
    (f : E → VerifierProgram β)
    (hsh : n0 < 2 ∧ ht = mchgTreeHt n0 ∧ V.capOfL Cert.levs3 ht wd = 0 ∧
      8 * min (V.occL Cert.levs3 ht wd) wd = mchgLeafBytes n0)
    (hf : ∀ u, MchgSubOK (f u) (n0 + 1)) :
    MchgSubOK (.commit ht wd (.sample f)) n0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h_pre l ht' w' k hn0 ha
    cases l with
    | nil =>
      simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.commit.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      rw [List.append_nil, hn0]
      exact ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2, ⟨f, rfl⟩⟩
    | cons e l' =>
      cases e with
      | commit ht'' w'' W'' =>
        simp only [VerifierProgram.after] at ha
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | sample c =>
            simp only [VerifierProgram.after] at ha
            split_ifs at ha with hhw
            have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c])).length = n0 + 1 := by
              rw [VerifierProgram.commits_app]; simp [commits, hn0]
            simpa [List.append_assoc] using (hf c).hCommit (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c]) l'' ht' w' k hlen ha
          | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha
  · intro h_pre l i ps k hn0 ha
    cases l with
    | nil => simp [VerifierProgram.after] at ha
    | cons e l' =>
      cases e with
      | commit ht'' w'' W'' =>
        simp only [VerifierProgram.after] at ha
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | sample c =>
            simp only [VerifierProgram.after] at ha
            split_ifs at ha with hhw
            have hlen : (commits (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c])).length = n0 + 1 := by
              rw [VerifierProgram.commits_app]; simp [commits, hn0]
            simpa [List.append_assoc] using (hf c).hQuery (h_pre ++ [Ev.commit ht'' w'' W'', Ev.sample c]) l'' i ps k hlen ha
          | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha
  · intro l i ps k ha
    cases l with
    | nil => simp [VerifierProgram.after] at ha
    | cons e l' =>
      cases e with
      | commit _ _ _ =>
        simp only [VerifierProgram.after] at ha
        cases l' with
        | nil => simp [VerifierProgram.after] at ha
        | cons e2 l'' =>
          cases e2 with
          | sample c =>
            simp only [VerifierProgram.after] at ha
            split_ifs at ha with hhw
            exact (hf c).hAfterQ l'' i ps k ha
          | read _ | grind _ | commit _ _ _ | query _ => simp [VerifierProgram.after] at ha
      | read _ | sample _ | grind _ | query _ => simp [VerifierProgram.after] at ha

open Lvm.E2V Lvm6.Whir.PQ

theorem noRoundsD (n : ℕ) (st : E2 × List E2) : NoCapOpn (CNPD.roundsD n st) := by
  induction n generalizing st with
  | zero => exact noCapOpn_ret _
  | succ k ih =>
    rw [CNPD.roundsD]
    refine noCapOpn_bind ?_ ih
    unfold CNPD.roundD
    exact noCapOpn_bind (noCapOpn_readFs _) fun _ =>
      noCapOpn_bind (noCapOpn_grpT _ _) fun _ => noCapOpn_ret _

theorem noInnerD (w σ s v) : NoCapOpn (TermP1.innerD w σ s v) := by
  unfold TermP1.innerD
  exact noCapOpn_bind (noRoundsD _ _) fun _ =>
    noCapOpn_bind (noCapOpn_readFs _) fun _ =>
    noCapOpn_bind (noCapOpn_require _) fun _ =>
    noCapOpn_bind (noCapOpn_grpT _ _) fun _ =>
    noCapOpn_bind (noCapOpn_require _) fun _ =>
    noCapOpn_bind (noCapOpn_readFs _) fun _ =>
    noCapOpn_bind (noCapOpn_require _) fun _ => noCapOpn_ret _

theorem finOK (w σ s v) :
    MchgSubOK (finPQP Lvm6.Whir.chalE2T (TermP1.V2 BLD.bFmt) w σ s v) 2 := by
  unfold finPQP
  refine mchgSubOK_bind_noCapOpn (noInnerD w σ s v) fun b =>
    termPQ_subOK (TermP1.V2 BLD.bFmt) rfl (by decide) (by decide) (by decide) ?_ s v b
  intro qv k
  simp only [TermP1.V2, Lvm6.Whir.posE2, Lvm6.Whir.gv, Lvm.Bip.mchgTreeHt, mchgDrawC, drawDig]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))

theorem noReads (n : ℕ) : NoCapOpn (e2Reads n) := by
  induction n with
  | zero => exact noCapOpn_ret _
  | succ n ih =>
    rw [e2Reads]
    exact noCapOpn_bind (show NoCapOpn e2Read from noCapOpn_readF) fun _ =>
      noCapOpn_bind ih fun _ => noCapOpn_ret _

theorem noDraws (n : ℕ) : NoCapOpn (drawsE2 n) := by
  induction n with
  | zero => exact noCapOpn_ret _
  | succ n ih =>
    rw [drawsE2]
    refine noCapOpn_bind ?_ fun _ => noCapOpn_bind ih fun _ => noCapOpn_ret _
    exact noCapOpn_of_follows (os := [Op.smp]) ⟨rfl, fun _ => rfl⟩ rfl

open Lvm6.V Lvm6.Subfield32.Deployed

theorem afterOK (rs : List RndF) (hi chi pins h r zs sv v : List FE2) :
    MchgSubOK (Lvm6.Whir.chalE2T.grpT 6658239364540 7 >>= fun qv =>
      afterP rs hi chi pins h r zs sv v (wordsF qv)) 2 := by
  unfold afterP
  refine mchgSubOK_grpQuery 6658239364540 7 0 2
    (fun qv => posListF 23 5 31 (wordsF qv))
    (fun qv rows => finishP chi pins h r zs (wordsF qv) sv v (valuesP rs hi (wordsF qv) rows))
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro qv
    simp only [posListF, List.length_ofFn]
    decide
  · intro qv i hi'
    simp only [posListF, List.length_ofFn] at hi'
    simp only [posListF, List.getElem_ofFn]
    rw [← posE2_val 23 5 7 31 (by decide) (by decide) (wordsF qv) ⟨i, hi'⟩]
    simp only [wordsF, List.map_map, Function.comp_def, FE2.toE2_ofE2, List.map_id',
      Lvm6.Whir.posE2, Lvm.Bip.mchgTreeHt, mchgDrawC, drawDig]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  · intro qv rows
    unfold finishP
    exact mchgSubOK_bind_noCapOpn (show NoCapOpn e2Read from noCapOpn_readF) fun _ =>
      mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ => finOK _ _ _ _
  · intro qv rows
    exact .inl ⟨_, rfl⟩
  · intro qv rows₁ rows₂ e hne1 hne2
    simp only [finishP, e2Read, VerifierProgram.readScalar, Bind.bind, Pure.pure,
      VerifierProgram.bind, VerifierProgram.after, VerifierProgram.require] at hne1 hne2 ⊢
    split_ifs at hne1 hne2 ⊢ <;> first | rfl | exact absurd rfl hne1 | exact absurd rfl hne2

/-- The cap's binding sample is also the first of the 304 field draws. -/
theorem drawCommitOK (f : List E2 → VerifierProgram Bool) (hf : ∀ sv, MchgSubOK (f sv) 2) :
    MchgSubOK (VerifierProgram.readCommitment 22 64 >>= fun _ => drawsE2 304 >>= f) 1 := by
  have hProg : (VerifierProgram.readCommitment 22 64 >>= fun _ => drawsE2 304 >>= f) =
      .commit 22 64 (.sample fun c => drawsE2 303 >>= fun cs => f (e2OfE c :: cs)) := by
    rw [show 304 = Nat.succ 303 from rfl, drawsE2]
    simp only [VerifierProgram.readCommitment, VerifierProgram.sampleChallenge, Bind.bind, Pure.pure,
      VerifierProgram.bind_assoc, VerifierProgram.bind]
  rw [hProg]
  exact mchgCommitSample 22 64 1 _ (by decide +kernel) fun c =>
    mchgSubOK_bind_noCapOpn (noDraws 303) fun cs => hf _

theorem sampleOK (rs : List RndF) (hi chi pins h r zs : List FE2) :
    MchgSubOK (sampleP rs hi chi pins h r zs) 1 := by
  have hread : NoCapOpn VerifierProgram.readScalar :=
    noCapOpn_of_follows (os := [Op.rd]) ⟨rfl, fun _ => rfl⟩ rfl
  unfold sampleP
  exact mchgSubOK_bind_noCapOpn hread fun _ =>
    drawCommitOK _ fun _ =>
    mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ =>
    mchgSubOK_bind_noCapOpn (noReads _) fun _ =>
    mchgSubOK_bind_noCapOpn noCapOpn_sep fun _ => afterOK _ _ _ _ _ _ _ _ _

theorem whirStepH_mchgSubOK (cl : StackClaim6) : MchgSubOK (whirStepH cl) 1 := by
  unfold whirStepH scP
  exact mchgSubOK_bind_noCapOpn (noCapOpn_roundsPT _ _) fun _ =>
    mchgSubOK_bind_noCapOpn (noReads _) fun _ =>
    mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun _ =>
    mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ =>
    mchgSubOK_bind_noCapOpn (noReads _) fun _ =>
    mchgSubOK_bind_noCapOpn (noRoundsD _ _) fun _ =>
    mchgSubOK_bind_noCapOpn (noReads _) fun _ =>
    mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ =>
    mchgSubOK_bind_noCapOpn (noCapOpn_grpT _ _) fun _ =>
    mchgSubOK_bind_noCapOpn (noCapOpn_require _) fun _ => sampleOK _ _ _ _ _ _ _

end Lvm6.Subfield32.Fast.StepH

namespace Lvm6.KBB.Four.Fast
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.SPB Lvm.Typed Lvm.Loop Lvm.M3 Lvm6.Subfield32.Fast.StepH

/-! For fixed low eight and high six coordinates, each of the 64 entries
selects exactly four middle slots. Contract all 64 against a single dot. -/
private theorem fk_add_self' (a : FK) : a + a = 0 := by
  cases a with
  | mk v => show FK.mk (v ^^^ v) = FK.mk 0; rw [UInt64.xor_self]

private theorem fe2_add_self' (a : FE2) : a + a = 0 := by
  cases a with
  | mk re im => show FE2.mk (re + re) (im + im) = FE2.mk 0 0; rw [fk_add_self', fk_add_self']

private theorem alphasF_length : ∀ (n : ℕ) (rs : List RndF), (alphasF n rs).length = n
  | 0, _ => rfl
  | n + 1, rs => by simp [alphasF, alphasF_length n rs.tail]
private theorem eqAtF_eq_eqPtFB_bitsF' : ∀ (xs : List FE2) (n : ℕ),
    Lvm.E2V.eqAtF xs n = eqPtFB (Lvm.E2V.bitsF n xs.length) xs
  | [], _ => rfl
  | x :: xs, n => by
    rw [List.length_cons, eqAtF_succ, Lvm.E2V.bitsF, eqPtFB, m2B_mul, eqAtF_eq_eqPtFB_bitsF' xs (n / 2)]
    congr 1
    by_cases h : n % 2 = 1
    · simp only [h, ↓reduceIte]; rw [fe2_add_self', zero_add]
    · simp only [h, ↓reduceIte]; ring

def midH (u h : List FE2) : List FE2 :=
  (List.range 256).map fun j => Lvm.E2V.eqAtF u j * h.getD (j / 4) 0

theorem midDot (f : List FE2 → FE2) (lo u hi h : List FE2)
    (hl : lo.length = 8) (hu : u.length = 2) (hh : hi.length = 6) :
    sumR (fun i => interpF f (lo ++ u ++ cubePtF 6 i ++ hi) * h.getD i 0) 64 =
      dot8 f lo hi (midH u h) := by
  have part (i : ℕ) :
      interpF f (lo ++ u ++ cubePtF 6 i ++ hi) =
        dot8 f lo hi ((List.range 256).map fun j => Lvm.E2V.eqAtF (u ++ cubePtF 6 i) j) := by
    have hm : (u ++ cubePtF 6 i).length = 8 := by simp [hu, cubePtF_length]
    rw [List.append_assoc lo u, interpF, ite_eq_left (by simp [hl, hu, hh, cubePtF_length])]
    have htake : (lo ++ (u ++ cubePtF 6 i) ++ hi).take 8 = lo := by
      rw [List.append_assoc, ← hl, List.take_left]
    have hdrop : (lo ++ (u ++ cubePtF 6 i) ++ hi).drop 16 = hi := by
      rw [show 16 = (lo ++ (u ++ cubePtF 6 i)).length by simp [hl, hm], List.drop_left]
    rw [htake, hdrop, sMid]
    simp only [List.append_assoc lo, ← hl, List.drop_left]
    congr 1
    apply List.map_congr_left
    intro j _
    rw [hl, show 8 = (u ++ cubePtF 6 i).length from hm.symm, List.take_left,
      cubePtF_eq_bitsF, eqAtF_eq_eqPtFB_bitsF']
  simp only [part, dot8, sumR_eq_sum', Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hj4 : j / 4 < 2 ^ 6 := by omega
  simp only [midH, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj',
    Option.map_some, Option.getD_some, eqAtF_append, hu, show (2 : ℕ) ^ 2 = 4 from rfl, cubePtF_eq_bitsF]
  rw [Finset.sum_eq_single (j / 4)]
  · rw [eqAtF_bitsF_lt hj4 hj4, ite_eq_left rfl, mul_one, mul_assoc]
  · intro i hi' hne
    rw [eqAtF_bitsF_lt (mem_range.mp hi') hj4, ite_eq_right (Ne.symm hne)]
    simp
  · exact fun hbad => (hbad (mem_range.mpr hj4)).elim

def checkDot (f : List FE2 → FE2) (D : List FE2 → List FE2 → List FE2 → FE2) : CheckH :=
  fun rs st h =>
    if st.2.length = 10 then
      decide (st.1 = D (st.2.take 8) (alphasF 6 rs) (midH (st.2.drop 8) h))
    else checkSC (interpF f) rs st h

theorem checkDot_eq (f : List FE2 → FE2) (D : List FE2 → List FE2 → List FE2 → FE2)
    (hd : ∀ l a s, l.length = 8 → a.length = 6 → D l a s = dot8 f l a s) :
    checkDot f D = checkSC (interpF f) := by
  funext rs st h
  unfold checkDot
  split_ifs with hs
  · have hl : (st.2.take 8).length = 8 := by simp [hs]
    have hu : (st.2.drop 8).length = 2 := by simp [hs]
    rw [hd _ _ _ hl (alphasF_length _ _), ← midDot _ _ _ _ _ hl hu (alphasF_length _ _),
      List.take_append_drop]
    rfl
  · rfl

def terminalH (c0 c1 : PointValue) (p : FrontWord) (mu : FE2)
    (rl : List (FE2 × FE2)) (gamma : FE2) : VF Bool :=
  let sp := endWord p.1.1.1
  let w := wBitOfFB p.2
  let a := p.1.1.2.2
  let cs := Six.Fast.accCoefficients a
  let eqs := eqArrB 7 a.zs
  let coeffs := powersF gamma 6
  let value := dotF coeffs [c0.2,c1.2,FrobK.valFoldF 64 rl (sp.value + mu * w.v),
    0,Six.Fast.leafValue a cs eqs,sumF p.2.rv]
  let f := batchF gamma (pcFB c0 :: pcFB c1 :: mergedClaim sp w mu rl :: residues p)
  fwWith (checkDot f.f (fun lo hi s => terminalDot c0 c1 p mu rl gamma lo hi s s.toArray)) value

theorem terminalH_eq (c0 c1 : PointValue) (p : FrontWord) (mu : FE2)
    (rl : List (FE2 × FE2)) (gamma : FE2) :
    terminalH c0 c1 p mu rl gamma = terminalW fwStepH c0 c1 p mu rl gamma := by
  rw [terminalW_eq]
  unfold terminalH fwStepH
  simp only [Six.Fast.leafValue_eq]
  rw [checkDot_eq _ _ (fun lo hi s hl hh => terminalDot_eq _ _ _ _ _ _ lo hi s hl hh)]
  rfl

def directH (x : Hdr) : VF Bool :=
  VF.bind fReadF fun y =>
  VF.bind fCommitBD fun c =>
  VF.bind (frontF x y) fun p =>
  VF.bind (fE2Sample gC1) fun mu =>
  VF.bind (fFrobRounds 6) fun rl =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ - 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (fGrpT Params17BS.batchT 0) fun v => terminalH c.1 c.2 p mu rl (v.getD 0 0)

def decisionH (π : ByteArray) (acc : List NV) : Bool :=
  match directH (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem decisionH_eq : decisionH = decisionWD fwStepH := by
  funext π acc
  simp only [decisionH, decisionWD, directH, directProgramW, terminalH_eq]

end Lvm6.KBB.Four.Fast
namespace Lvm6.Whir.PQ.VS
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast.StepH
open LeanVM.Protocol.Compile hiding Proof Bytes Word

def VSBStepH : SProg := VSPQWith KBB.Four.Fast.decisionH

theorem VSBStepH_off (h : ¬ V.guard6 = true) : VSBStepH = W.VSoff := VSPQWith_off _ h

theorem queries_VSBStepH (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VSBStepH vk c π).queries H).length ≤ qVlvm := queries_VSPQWith _ H vk c π

theorem VSBStepH_replays (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (VSBStepH vk c π).runLog L = some true) :
    SizeBC π.size ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.Bip.VBip (Cert.schemeBU Φ vk (KBB.Four.progW whirStepH V.base6.Ti) (Lvm6.Subfield32.Snd.ok₂ vk))
          (fun _ => .mchg) c raw).runLog L = some true := by
  rw [VSBStepH, KBB.Four.Fast.decisionH_eq, KBB.Four.Fast.decisionWD_eq] at hacc
  exact VSPQWith_replays (KBB.Four.Fast.openTwin_interp openTwin_stepH) Φ L vk c π hacc
end Lvm6.Whir.PQ.VS

