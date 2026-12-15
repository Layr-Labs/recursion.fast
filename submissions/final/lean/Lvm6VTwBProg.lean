-- Shape B (§6.1 and §6.5 for `M = 22`, zero Hotwire, 1 ring-switch map `ringPartB`):
-- `commitB` (two OOD points of 22 coordinates at grind 0), `ringOutB1`, `claimOfBH`, `ringBodyB`,
-- `ringOKB`, `ringPhaseB`, `InstB`, and the computable twins `fCommitB`, `claimOfBHF`, `fRingPhaseB`.
import Lvm6VTwBSp
import Lvm6VTwBTy
import Lvm6VTwF
import Lvm6FormatP17B
import Lvm6VTwThr

/-!
# Shape B §6.1, §6.5, and `InstB` (`M = 22`, 1 ring-switch map)

Spec side (namespace `Lvm6.ProgB`):
* `commitB` (§6.1 on `levsB P17B`'s level 0: `CAP`, `B`, `G(0) D(43)`, `E(2)`: claims 0 and 1).
* `ringOutB1` (17 draws: `f, g` of 8 + `λ₀`), `claimOfBH` (claims 0 and 1, sponge ring claim at index 2, rest),
  `ringBodyB` (17 draws at threshold `T`), `ringOKB`, `ringPhaseB`.
* `InstB` (`Ti`, `pwA`, `pwB`, `acc`).

Fast side (namespace `Lvm6.V`):
* `fCommitB`/`tw_commitB`, `ringOutB1F`, `claimOfBHF`/`claimOfBHF_dec`, `fRingPhaseB`/`tw_ringPhaseB`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.ProgB

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.Ring

/-- **§6.1 at shape B with two OOD points** (`M = 22`): the level-0 commitment of `levsB P17B`
(`2^24` rows of 64 words), `B`, one group `G(0) D(43)` (grind 0: `z₀` first 22 draws, `z₀'` next 22),
`E(2)`; claim 0 is `q̃(z₀) = y₀`, claim 1 is `q̃(z₀') = y₀'`. -/
def commitB : VerifierProgram (StackClaim6 × StackClaim6) :=
  VerifierProgram.readCommitment ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd >>=
    fun _ ↦ e2Sep >>= fun _ ↦ grp6 (P17B.lvl 0).gOod (2 * P17B.M - 1) >>= fun z ↦
      e2Read >>= fun y ↦ e2Read >>= fun y' ↦
        pure ((fun pt ↦ eqPt (z.take P17B.M) pt, y), (fun pt ↦ eqPt (z.drop P17B.M) pt, y'))

/-- The 17 draws of Shape B §6.5 read as `((sponge f, sponge g), λ₀)`. -/
def ringOutB1 (cs : List E) : (List E2 × List E2) × E2 :=
  (((cs.take 8).map e2OfE, ((cs.drop 8).take 8).map e2OfE), e2OfE (cs.getD 16 0))

/-- **The batched claim at shape B** (1 slice set: sponge): claims 0 and 1 (§6.1's two OOD claims),
the sponge ring claim at index 2, then the rest; batched by `λ₀`. -/
def claimOfBH (s : SliceClaim) (st : List StackClaim6) (o : (List E2 × List E2) × E2) : StackClaim6 :=
  batch o.2 (st.take 2 ++ ringOf s o.1.1 o.1.2 :: st.drop 2)

/-- The 17 draws, the proof of work at threshold `T`, and the batched claim. -/
def ringBodyB (T : ℕ) (s : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 17 >>= fun cs ↦
    VerifierProgram.require (powOKT T (cs.headD 0)) >>= fun _ ↦ pure (claimOfBH s st (ringOutB1 cs))

/-- **§6.5's static conditions at shape B** (`M = 22`, 1 slice set): the batch row `(J₀ + 1)·L₀` admitted
at `batchT` (`Params17BS.admitsT`), `batchT ≤ 2^64`, one slice claim on `M` variables. -/
def ringOKB (sh : Shape) (sl : List SliceClaim) : Prop :=
  Params17BS.admitsT ((sh.J₀ + 1) * sh.L₀) Params17BS.batchT = true ∧ Params17BS.batchT ≤ 2 ^ 64 ∧
    (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 1

instance (sh : Shape) (sl : List SliceClaim) : Decidable (ringOKB sh sl) := by
  unfold ringOKB; infer_instance

/-- Controls: `ringOKB` holds at `P17B` for one slice claim on 22 variables; it fails at `J₀ = 8`
and with two slice claims. -/
theorem ringOKB_ctl (s p : SliceClaim) (hs : s.pt.length = 22) :
    ringOKB P17B [s] ∧ ¬ ringOKB { P17B with J₀ := 8 } [s] ∧ ¬ ringOKB P17B [s, p] := by
  refine ⟨⟨by decide +kernel, by decide +kernel, ?_, rfl⟩, fun h ↦ absurd h.1 (by decide +kernel),
    fun h ↦ absurd h.2.2.2 (by simp)⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  exact hs

/-- **§6.5 at shape B** (item list `B, G(0), D(16)`: the batch group at threshold `batchT`),
for the sponge's slice claim `s`. -/
def ringPhaseB (sh : Shape) (s : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOKB sh [s]) >>= fun _ ↦ e2Sep >>= fun _ ↦
    VerifierProgram.readScalar >>= fun _ ↦ ringBodyB Params17BS.batchT s st

/-- The typed data a shape-B header determines (zero mini-bus). -/
structure InstB where
  /-- The typed instance (`Q`, its layout and regions). -/
  Ti : TInst6
  /-- Copy A's public words. -/
  pwA : ℕ → FK
  /-- Copy B's public words at `p_B` and `y_B` (copy B's PUB carries `accIn := (p_B, y_B)`). -/
  pwB : List E2 → E2 → ℕ → FK
  /-- `acc_A` (the header's `accIn`). -/
  acc : List E2 × E2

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

/-- The 17 answers in the word field: `((f, g), λ₀)`. -/
def ringOutB1F (as : List Digest) : (List FE2 × List FE2) × FE2 :=
  (((as.take 8).map fe2OfAns, ((as.drop 8).take 8).map fe2OfAns), ansAt as 16)

/-- The batched claim in the word field. -/
def claimOfBHF (s : SliceF) (st : List FClaim) (o : (List FE2 × List FE2) × FE2) : FClaim :=
  batchF o.2 (st.take 2 ++ ringOfF s o.1.1 o.1.2 :: st.drop 2)

theorem claimOfBHF_dec (s : SliceF) (st : List FClaim) (as : List Digest) :
    (claimOfBHF s st (ringOutB1F as)).dec =
      ProgB.claimOfBH s.dec (st.map FClaim.dec) (ProgB.ringOutB1 (as.map chalOf)) := by
  simp only [claimOfBHF, ProgB.claimOfBH, batchF_dec, ringOfF_dec, ringOutB1F, ProgB.ringOutB1,
    map_fe2OfAns, List.map_take, List.map_drop, List.map_append, List.map_cons, decAns]

/-- **Fast `ProgB.ringPhaseB sh`** (17 draws, threshold test `powHeadT batchT`). -/
def fRingPhaseB (sh : Lvm6.Shape) (s : SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Params17BS.admitsT ((sh.J₀ + 1) * sh.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64 ∧ s.pt.length = sh.M)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 17) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) (VF.pure (claimOfBHF s st (ringOutB1F as)))

theorem tw_ringPhaseB (sh : Lvm6.Shape) (s : SliceF) (st : List FClaim) :
    TwinF FClaim.dec (ProgB.ringPhaseB sh s.dec (st.map FClaim.dec)) (fRingPhaseB sh s st) := by
  unfold ProgB.ringPhaseB
  refine tw_guard _ _ ?_ ?_
  · simp only [ProgB.ringOKB, decide_eq_true_iff, List.mem_singleton, forall_eq, SliceF.dec,
      List.length_map, List.length_singleton, and_true]
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_skipRead ?_
  unfold ProgB.ringBodyB
  refine tw_bindR (twin_samples 17) fun π as cs hcs tr => ?_
  subst hcs
  exact tw_guard _ _ (powHeadT_iff _ as) (tw_pure (claimOfBHF_dec s st as)) π tr

end Lvm6.V
