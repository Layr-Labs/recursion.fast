-- New for H6 (shape B, helper L3): a composed shape-B program (the proposal for L1's `P₂`, SPEC-B v1 §2 rows 1–12:
-- `p_B`, §6.1 at `levsB P17B`, the sponge body, the typed phase, §6.5 with the sponge's ring map only (map 0 drawn and
-- unused), §6.6 `whirPB`) and its computable twin, the fast decision `FBc` and `FBc_eq` (= the replay of the program).
import Lvm6VTwBSp
import Lvm6VTwBTy
import Lvm6VTwBW
import Lvm6VTwF
import Lvm6FormatP17B

/-!
# The composed shape-B program and its fast decision

Spec side (namespace `Lvm6.ProgB`; plain definitions, the phases are L1b's/L2's):
* `commitB` (§6.1 on `levsB P17B`'s level 0: `CAP`, `B`, `G(18) D(22)`, `E(1)`), `ringOKB`, `claimOfB` (claim 0, the
  sponge ring claim at index 1, the rest; ring map 1 of the 33 draws), `ringBodyB`, `ringPhaseB`.
* `InstB` (the typed data a header determines: `Ti`, `pwA`, `pwB`, the mini-bus tables, `acc_A`); the typed phase's
  stack claims are a parameter `tyC : Hdr → OutB → List StackClaim6` (SPEC-B §4 rows 32–39, L1b's plan item B).
* **`progB iB tyC x`**: `E(43)` (p_B) → `commitB` → `spongeBodyB` → `typedProgB` → `J₀` check → `ringPhaseB P17B`
  → `whirPB`. **`FBspec iB tyC π acc`**: `V.replay (progB iB tyC (take hdrLen π)) acc.reverse` (L1b's planned VSB form).

Fast side (namespace `Lvm6.V`):
* `fCommitB`/`tw_commitB`, `fRingPhaseB`/`tw_ringPhaseB`, **`fProgB`**, **`tw_progB`** (under `MAOKB`, the multiaffinity
  the opening's twin needs, and `InstOkB`, the layout/evaluator facts of the instance), **`FBc`**, **`FBc_eq`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.ProgB

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.Ring

/-- **§6.1 at shape B**: the level-0 commitment of `levsB P17B` (`2^22` rows of 64 words), `B`, `G(18) D(22)`,
`E(1)`; claim 0 is `q̃(z₀) = y₀`. -/
def commitB : VerifierProgram StackClaim6 :=
  VerifierProgram.readCommitment ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd >>=
    fun _ ↦ e2Sep >>= fun _ ↦ grp6 (P17B.lvl 0).gOod (P17B.M - 1) >>= fun z ↦
      e2Read >>= fun y ↦ pure (fun pt ↦ eqPt z pt, y)

/-- §6.5's static conditions at shape B: the batch row admitted, the grind within a lane, the sponge's slice point
of `M` coordinates. -/
def ringOKB (sh : Shape) (s : SliceClaim) : Prop :=
  Params.admits ((sh.J₀ + 3) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64 ∧ s.pt.length = sh.M

instance (sh : Shape) (s : SliceClaim) : Decidable (ringOKB sh s) := by
  unfold ringOKB; infer_instance

/-- **The batched claim at shape B**: claim 0, the sponge ring claim (ring map 1 of the 33 draws; map 0 unused), the
rest; batched by `λ₀`. -/
def claimOfB (s : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) : StackClaim6 :=
  batch o.2 (st.take 1 ++ ringOf s o.1.2.1 o.1.2.2 :: st.drop 1)

/-- The draws, the proof of work and the claim. -/
def ringBodyB (g : ℕ) (s : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 33 >>= fun cs ↦
    VerifierProgram.require (powOK g (cs.headD 0)) >>= fun _ ↦ pure (claimOfB s st (ringOut6 cs))

/-- **§6.5 at shape B** (P17's item list `B, G(g_batch), D(32)` verbatim). -/
def ringPhaseB (sh : Shape) (s : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOKB sh s) >>= fun _ ↦ e2Sep >>= fun _ ↦
    VerifierProgram.readScalar >>= fun _ ↦ ringBodyB sh.gRing s st

/-- The typed data a shape-B header determines. -/
structure InstB where
  /-- The typed instance (`Q`, its layout and regions). -/
  Ti : TInst6
  /-- Copy A's public words. -/
  pwA : ℕ → FK
  /-- Copy B's public words at `p_B` and `y_B` (copy B's PUB carries `accIn := (p_B, y_B)`). -/
  pwB : List E2 → E2 → ℕ → FK
  /-- The doubled mini-bus tables. -/
  tabs : List Lvm.M3.Tab
  /-- `acc_A` (the header's `accIn`). -/
  acc : List E2 × E2

/-- After `p_B` and claim 0: the sponge body, the typed phase, the `J₀` bound, §6.5, §6.6. -/
noncomputable def restB (i : InstB) (ty : PhB.OutB → List StackClaim6) (pB : List E2) (c0 : StackClaim6) :
    VerifierProgram Bool :=
  SPB.spongeBodyB >>= fun s ↦ PhB.typedProgB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB >>= fun o ↦
    VerifierProgram.require (1 + (c0 :: (s.claims ++ ty o)).length ≤ P17B.J₀) >>= fun _ ↦
      ringPhaseB P17B s.slices (c0 :: (s.claims ++ ty o)) >>= fun cl ↦ Whir.whirPB cl

/-- **The composed shape-B program** of header bytes `x` (SPEC-B v1 §2 order). -/
noncomputable def progB (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    VerifierProgram Bool :=
  e2Reads phiVarsE >>= fun pB ↦ commitB >>= fun c0 ↦ restB (iB (hdrView P17B x)) (tyC (hdrView P17B x)) pB c0

/-- **The decision of `progB`** on the driver's transcript (newest first). -/
noncomputable def FBspec (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (π : ByteArray)
    (acc : List V.NV) : Bool :=
  V.replay (progB iB tyC ((Lvm.Replay.bl π).take (V.hdrLen (toVB P17B)))) (acc.map (V.NV.val π)).reverse

end Lvm6.ProgB

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.QD (TyLayOk StreamRegs6)

/-! ## §6.1 at shape B -/

/-- **Fast `ProgB.commitB`.** -/
def fCommitB : VF FClaim :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.pure (pcF (z, y))

theorem tw_commitB : TwinF FClaim.dec ProgB.commitB fCommitB := by
  unfold ProgB.commitB
  refine tw_bind (tw_commit _ _) fun _ => ?_
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_bind (tw_grp _ _ : TwinF _ (grp6 _ _) _) fun z => tw_bind tw_e2Read fun y => tw_pure ?_
  exact pcF_dec (z, y)

/-! ## §6.5 at shape B -/

/-- The batched claim in the word field. -/
def claimOfBF (s : SliceF) (st : List FClaim) (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) :
    FClaim :=
  batchF o.2 (st.take 1 ++ ringOfF s o.1.2.1 o.1.2.2 :: st.drop 1)

theorem claimOfBF_dec (s : SliceF) (st : List FClaim) (as : List Digest) :
    (claimOfBF s st (ringOut6F as)).dec = ProgB.claimOfB s.dec (st.map FClaim.dec) (ringOut6 (as.map chalOf)) := by
  simp only [claimOfBF, ProgB.claimOfB, batchF_dec, ringOfF_dec, ringOut6F, ringOut6, map_fe2OfAns, List.map_take,
    List.map_drop, List.map_append, List.map_cons, decAns]

/-- **Fast `ProgB.ringPhaseB sh`.** -/
def fRingPhaseB (sh : Lvm6.Shape) (s : SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Lvm6.Params.admits ((sh.J₀ + 3) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
      s.pt.length = sh.M)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHead sh.gRing as) (VF.pure (claimOfBF s st (ringOut6F as)))

theorem tw_ringPhaseB (sh : Lvm6.Shape) (s : SliceF) (st : List FClaim) :
    TwinF FClaim.dec (ProgB.ringPhaseB sh s.dec (st.map FClaim.dec)) (fRingPhaseB sh s st) := by
  unfold ProgB.ringPhaseB
  refine tw_guard _ _ ?_ ?_
  · simp only [ProgB.ringOKB, decide_eq_true_iff, SliceF.dec, List.length_map]
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_skipRead ?_
  unfold ProgB.ringBodyB
  refine tw_bindR (twin_samples 33) fun π as cs hcs tr => ?_
  subst hcs
  exact tw_guard _ _ (powHead_iff _ as) (tw_pure (claimOfBF_dec s st as)) π tr

end Lvm6.V
