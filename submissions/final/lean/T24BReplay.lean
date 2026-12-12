/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): the truncated replay
  theorem of the T24 compact step-16 verifier (`hRepT` of PR #78's `certifiedCompactG`, at T24).

  * `VB.R11F.P₂24 Ti`: the T24 shape-B interactive program at R11's deployed instance map (`progB24`);
    `VB.R11F.ok₂24 Ti`: shape B's header check with the T24 cap-table check `capInB24 Ti`.
  * `V_schemeBU_T_eq24` (PR #78's `V_schemeBU_T_eq` via the generic `V_schemeBU_T_gen`).
  * **`VSBcompact24_replaysT`**: every proof accepted by `T24B.VSBcompact24 Ti P` on log `L` has size `pzBC`,
    and its canonical expanded front and unpacked raw proof (same four front segments) are accepted by
    `VT (schemeBU Φ vk (P₂24 Ti) (ok₂24 Ti vk))` on `L`. This is PR #78's `VSBcompact_replaysT` with the T24
    program.

    Hypotheses: the start-up flag `flagB24 Ti P = true` (the entry checks it), and
    `∀ x, InstOkB (iBfast24 Ti x) P.eval8` (open; from the flag through G3-R's concrete guard).

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24BRefine

set_option autoImplicit false

namespace Lvm6.VB.R11F

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6)

/-- **The T24 shape-B interactive program** at the deployed instance map. -/
noncomputable def P₂24 (Ti : TInst6) : List UInt8 → VerifierProgram Bool :=
  ProgB.R11F.progB24 (V.T24B.iBfast24 Ti) (fun x o => V.T24B.claimsOnStackB24 (V.T24B.iBfast24 Ti x).Ti o)

/-- **The T24 shape-B header check**: the T24 table guard, `b = 1`, and the version-3 header check. -/
def ok₂24 (Ti : TInst6) (vk : Digest) (c : Digest) (x : List UInt8) : Bool :=
  V.T24B.capInB24 Ti && (Lvm.u64At ⟨x.toArray⟩ 8 == 1) &&
    V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c ⟨x.toArray⟩

end Lvm6.VB.R11F

namespace Lvm6.CompactB.R11F

section SchemeEq
open RecursionFast LeanVM.Parameters Lvm Lvm.FS Lvm.FST Lvm.Replay Lvm6.V Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6)

theorem V_schemeBU_T_eq24 (Φ : Phases) (vk : Digest) (Ti : TInst6) (hcap : V.T24B.capInB24 Ti = true)
    (c : Digest) (π : Proof) (hb : (Lvm.u64At π 8 == 1) = true) :
    VT (schemeBU Φ vk (Lvm6.VB.R11F.P₂24 Ti) (Lvm6.VB.R11F.ok₂24 Ti vk)) (fun _ => true) c π =
      VT (schemePM Cert.magicB (toVB P17B) vk (Lvm6.VB.R11F.P₂24 Ti)) (fun _ => true) c π := by
  refine V_schemeBU_T_gen Φ vk (Lvm6.VB.R11F.P₂24 Ti) (Lvm6.VB.R11F.ok₂24 Ti vk) c π fun x body e => ?_
  have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [Lvm6.Cert.hdr6_some e, Lvm6.VB.u64At_take]
  unfold Lvm6.VB.R11F.ok₂24
  rw [hcap, hb', hb, Bool.true_and, Bool.true_and]

end SchemeEq

section Replay
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
open Lvm6.Ty (TInst6)

/-- **The truncated replay theorem of the T24 compact step-16 verifier** (PR #78's `VSBcompact_replaysT`). -/
theorem VSBcompact24_replaysT (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof) (Ti : TInst6) (P : PT)
    (hflag : V.T24B.flagB24 Ti P = true) (hi : ∀ x, InstOkB (V.T24B.iBfast24 Ti x) P.eval8)
    (hacc : (V.T24B.VSBcompact24 Ti P vk c π).runLog L = some true) :
    π.size = pzBC ∧
      ∃ front raw : Proof,
        expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches front raw ∧
        (Lvm.FST.VT (Cert.schemeBU Φ vk (Lvm6.VB.R11F.P₂24 Ti) (Lvm6.VB.R11F.ok₂24 Ti vk)) (fun _ => true) c
          raw).runLog L = some true := by
  have hf' : (V.T24N.staticOkT24 Ti P && V.T24B.capInB24 Ti && V.T24B.regChkB24 Ti) = true := hflag
  simp only [Bool.and_eq_true] at hf'
  unfold V.T24B.VSBcompact24 VB.bOneB at hacc
  split at hacc
  · rename_i hb1
    unfold V.T24B.VSBcompactRaw24 at hacc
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
            (V.T24B.FBcB24 (V.T24B.iBfast24 Ti) P.eval8 (V.T24B.tyFfastB24 Ti) (V.T24B.pwSdep24 Ti)) vk c π front
            dec hszπ hb1 (expandedFront_hdr824 hexp) hver
          refine ⟨hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hFBeq : V.T24B.FBcB24 (V.T24B.iBfast24 Ti) P.eval8 (V.T24B.tyFfastB24 Ti) (V.T24B.pwSdep24 Ti) =
              ProgB.R11F.FBspec24 (V.T24B.iBfast24 Ti)
                (fun x o => V.T24B.claimsOnStackB24 (V.T24B.iBfast24 Ti x).Ti o) := by
            funext π' acc
            exact V.T24B.R11F.FBcB24_deployed Ti P hf'.2 hi π' acc
          have hspec : (VS6MT Cert.magicB (toVB P17B) (ProgB.R11F.FBspec24 (V.T24B.iBfast24 Ti)
              (fun x o => V.T24B.claimsOnStackB24 (V.T24B.iBfast24 Ti x).Ti o)) vk c dec.1).runLog L =
                some true := by
            rw [← hFBeq]; exact h.2.2.2.2.2
          rw [VS6MT_eq Cert.magicB (toVB P17B) vk (fun x acc => V.replay (Lvm6.VB.R11F.P₂24 Ti x) acc.reverse)
            (ProgB.R11F.FBspec24 (V.T24B.iBfast24 Ti)
              (fun x o => V.T24B.claimsOnStackB24 (V.T24B.iBfast24 Ti x).Ti o)) (fun _ _ => rfl)] at hspec
          rw [V_schemeBU_T_eq24 Φ vk Ti hf'.1.2 c dec.1 h.2.2.2.2.1]
          exact replay_refinesMT Cert.magicB (toVB P17B) vk (Lvm6.VB.R11F.P₂24 Ti) L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

end Replay

end Lvm6.CompactB.R11F
