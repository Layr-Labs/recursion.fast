-- New for H6 (shape B, helper L3); C12 (H+, task S3): a composed shape-B program (SPEC-B v1 §2 rows 1–12: `p_B`,
-- §6.1 at `levsB P17B`, the sponge body, the typed phase with the one-hot lookup, §6.5 with two slice sets (the
-- sponge's at ring map 1, the lookup's pointer slices at ring map 0), §6.6 `whirPB`) and the computable twins of
-- §6.1 and §6.5.
import Lvm6VTwBSp
import Lvm6VTwBTy
import Lvm6VTwBW
import Lvm6VTwF
import Lvm6FormatP17B
import Lvm6VTwThr

/-!
# The composed shape-B program and its fast decision

Spec side (namespace `Lvm6.ProgB`; plain definitions, the phases are L1b's/L2's):
* `commitB` (§6.1 on `levsB P17B`'s level 0: `CAP`, `B`, `G(0) D(45)`, `E(2)`: claims 0 and 1), `claimOfBH` (claims
  0 and 1, the sponge ring claim at index 2 (ring map 1 of the 33 draws), the rest, the pointer ring claim last (ring
  map 0)), `ringBodyB` (threshold `T`), `ringOKB`, `ringPhaseB` (the static check `ringOKB sh [s, p]`, the batch
  group at `batchT`).
* `InstB` (the typed data a header determines: `Ti`, `pwA`, `pwB`, the mini-bus tables, `acc_A`); the typed phase's
  stack claims are a parameter `tyC : Hdr → OutB → List StackClaim6` (SPEC-B §4 rows 32–39, L1b's plan item B).
* **`progB iB tyC x`**: `E(43)` (p_B) → `commitB` → `spongeBodyB` → `typedProgB` → `J₀ = 40` check (the stacked claims
  and the two ring claims) → `ringPhaseB P17B` over the sponge's slices and the pointer slices → `whirPB`.
  **`FBspec iB tyC π acc`**: `V.replay (progB iB tyC (take hdrLen π)) acc.reverse` (L1b's planned VSB form).

Fast side (namespace `Lvm6.V`):
* `fCommitB`/`tw_commitB`, `claimOfBHF`/`claimOfBHF_dec`, `fRingPhaseB`/`tw_ringPhaseB` (the composed fast program
  and decision are `Lvm6VTwBF`'s).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.ProgB

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.Ring

/-- **§6.1 at shape B with two OOD points** (L14, B_OOD2 at level 0, independent points): the level-0 commitment
of `levsB P17B` (`2^24` rows of 64 words), `B`, one group `G(0) D(45)` (grind 0: `z₀`, the first 23 draws, `z₀'`, the
next 23), `E(2)`; claim 0 is `q̃(z₀) = y₀`, claim 1 is `q̃(z₀') = y₀'`. -/
def commitB : VerifierProgram (StackClaim6 × StackClaim6) :=
  VerifierProgram.readCommitment ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd >>=
    fun _ ↦ e2Sep >>= fun _ ↦ grp6 (P17B.lvl 0).gOod (2 * P17B.M - 1) >>= fun z ↦
      e2Read >>= fun y ↦ e2Read >>= fun y' ↦
        pure ((fun pt ↦ eqPt (z.take P17B.M) pt, y), (fun pt ↦ eqPt (z.drop P17B.M) pt, y'))

/-- **The batched claim at shape B with the lookup** (refv `vs.rs` push order): claims 0 and 1 (§6.1's two OOD
claims), the sponge ring claim (ring map 1 of the 33 draws), the rest, the pointer ring claim (ring map 0); batched by
`λ₀`. -/
def claimOfBH (s p : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) : StackClaim6 :=
  batch o.2 (st.take 2 ++ ringOf s o.1.2.1 o.1.2.2 :: st.drop 2 ++ [ringOf p o.1.1.1 o.1.1.2])

/-- The draws, the proof of work at threshold `T` and the claim. -/
def ringBodyB (T : ℕ) (s p : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 33 >>= fun cs ↦
    VerifierProgram.require (powOKT T (cs.headD 0)) >>= fun _ ↦ pure (claimOfBH s p st (ringOut6 cs))

/-- **§6.5's static conditions at shape B** (L14): the batch row `(J₀ + 3)·L₀` admitted at the batch threshold
`batchT` (`Params17BS.admitsT`), `batchT ≤ 2^64`, two slice claims on `M` variables. -/
def ringOKB (sh : Shape) (sl : List SliceClaim) : Prop :=
  Params17BS.admitsT ((sh.J₀ + 3) * sh.L₀) Params17BS.batchT = true ∧ Params17BS.batchT ≤ 2 ^ 64 ∧
    (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 2

instance (sh : Shape) (sl : List SliceClaim) : Decidable (ringOKB sh sl) := by
  unfold ringOKB; infer_instance

/-- Controls: `ringOKB` holds at `P17B` for two slice claims on 23 variables; it fails at `J₀ = 41` (the batch row is
tight at `J₀ = 40`) and with one slice claim. -/
theorem ringOKB_ctl (s p : SliceClaim) (hs : s.pt.length = 23) (hp : p.pt.length = 23) :
    ringOKB P17B [s, p] ∧ ¬ ringOKB { P17B with J₀ := 41 } [s, p] ∧ ¬ ringOKB P17B [s] := by
  refine ⟨⟨by decide +kernel, by decide +kernel, ?_, rfl⟩, fun h ↦ absurd h.1 (by decide +kernel),
    fun h ↦ absurd h.2.2.2 (by simp)⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hs
  · exact hp

/-- **§6.5 at shape B** (item list `B, G(0), D(32)`: the batch group at threshold `batchT`), the sponge's slices `s`
and the lookup's pointer slices `p`, the static conditions `ringOKB` on the two. -/
def ringPhaseB (sh : Shape) (s p : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOKB sh [s, p]) >>= fun _ ↦ e2Sep >>= fun _ ↦
    VerifierProgram.readScalar >>= fun _ ↦ ringBodyB Params17BS.batchT s p st

/-- The typed data a shape-B header determines. -/
structure InstB where
  /-- The typed instance (`Q`, its layout and regions). -/
  Ti : TInst6
  /-- Copy A's public words. -/
  pwA : ℕ → FK
  /-- Copy B's public words at `p_B` and `y_B` (copy B's PUB carries `accIn := (p_B, y_B)`). -/
  pwB : List E2 → E2 → ℕ → FK
  /-- The doubled mini-bus tables (not read by the program). -/
  tabs : List Lvm.M3.Tab
  /-- `acc_A` (the header's `accIn`). -/
  acc : List E2 × E2

/-- After `p_B` and claims 0 and 1: the sponge body, the typed phase, the `J₀` bound (the stacked claims and the
two ring claims), §6.5 over the sponge's slices and the pointer slices, §6.6. -/
noncomputable def restB (i : InstB) (ty : PhB.OutB → List StackClaim6) (pB : List E2) (c0 c1 : StackClaim6) :
    VerifierProgram Bool :=
  SPB.spongeBodyB >>= fun s ↦ PhB.typedProgB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB >>= fun o ↦
    VerifierProgram.require (2 + (c0 :: c1 :: (s.claims ++ ty o)).length ≤ P17B.J₀) >>= fun _ ↦
      ringPhaseB P17B s.slices o.ptr (c0 :: c1 :: (s.claims ++ ty o)) >>= fun cl ↦ Whir.whirPB cl

/-- **The composed shape-B program** of header bytes `x` (SPEC-B v1 §2 order). -/
noncomputable def progB (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    VerifierProgram Bool :=
  e2Reads phiVarsE >>= fun pB ↦ commitB >>= fun c ↦
    restB (iB (hdrView P17B x)) (tyC (hdrView P17B x)) pB c.1 c.2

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

/-- **Fast `ProgB.commitB`** (both OOD claims). -/
def fCommitB : VF (FClaim × FClaim) :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (2 * P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure (pcF (z.take P17B.M, y), pcF (z.drop P17B.M, y'))

theorem tw_commitB : TwinF (fun c : FClaim × FClaim => (c.1.dec, c.2.dec)) ProgB.commitB fCommitB := by
  unfold ProgB.commitB
  refine tw_bind (tw_commit _ _) fun _ => ?_
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_bind (tw_grp _ _ : TwinF _ (grp6 _ _) _) fun z => tw_bind tw_e2Read fun y =>
    tw_bind tw_e2Read fun y' => tw_pure ?_
  rw [pcF_dec, pcF_dec]
  simp only [pcDec, List.map_take, List.map_drop]

/-! ## §6.5 at shape B -/

/-- The batched claim in the word field. -/
def claimOfBHF (s p : SliceF) (st : List FClaim) (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) :
    FClaim :=
  batchF o.2 (st.take 2 ++ ringOfF s o.1.2.1 o.1.2.2 :: st.drop 2 ++ [ringOfF p o.1.1.1 o.1.1.2])

theorem claimOfBHF_dec (s p : SliceF) (st : List FClaim) (as : List Digest) :
    (claimOfBHF s p st (ringOut6F as)).dec =
      ProgB.claimOfBH s.dec p.dec (st.map FClaim.dec) (ringOut6 (as.map chalOf)) := by
  simp only [claimOfBHF, ProgB.claimOfBH, batchF_dec, ringOfF_dec, ringOut6F, ringOut6, map_fe2OfAns, List.map_take,
    List.map_drop, List.map_append, List.map_cons, List.map_nil, decAns]

/-- **Fast `ProgB.ringPhaseB sh`** (the batch group's threshold test `powHeadT batchT`). -/
def fRingPhaseB (sh : Lvm6.Shape) (s p : SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Params17BS.admitsT ((sh.J₀ + 3) * sh.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64 ∧ s.pt.length = sh.M ∧ p.pt.length = sh.M)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) (VF.pure (claimOfBHF s p st (ringOut6F as)))

theorem tw_ringPhaseB (sh : Lvm6.Shape) (s p : SliceF) (st : List FClaim) :
    TwinF FClaim.dec (ProgB.ringPhaseB sh s.dec p.dec (st.map FClaim.dec)) (fRingPhaseB sh s p st) := by
  unfold ProgB.ringPhaseB
  refine tw_guard _ _ ?_ ?_
  · simp only [ProgB.ringOKB, decide_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, SliceF.dec, List.length_map, List.length_cons, List.length_nil, and_true]
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_skipRead ?_
  unfold ProgB.ringBodyB
  refine tw_bindR (twin_samples 33) fun π as cs hcs tr => ?_
  subst hcs
  exact tw_guard _ _ (powHeadT_iff _ as) (tw_pure (claimOfBHF_dec s p st as)) π tr

end Lvm6.V
