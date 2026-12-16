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

/-- **The sponge ring claim on the committed stack** (`d2`): `ringOf c f g` holds of the logical stack `Dup.dupS q`
iff this claim holds of `q` (`Dup.pushR`). -/
def ringOfD (c : SliceClaim) (f g : List E2) : StackClaim6 :=
  (Dup.pushR (ringOf c f g).1, (ringOf c f g).2)

/-- **The batched claim at shape B** (2 slice sets sharing `(f, g)`: sponge + `W = h42`): claims 0 and 1
(§6.1's two OOD claims), the sponge ring claim at index 2, the `W = h42` ring claim at index 3, then the rest;
batched by `λ₀`. -/
def claimOfBH (s1 s2 : SliceClaim) (st : List StackClaim6) (o : (List E2 × List E2) × E2) : StackClaim6 :=
  batch o.2 (st.take 2 ++ ringOfD s1 o.1.1 o.1.2 :: ringOf s2 o.1.1 o.1.2 :: st.drop 2)

/-- The 17 draws, the proof of work at threshold `T`, and the batched claim. -/
def ringBodyB (T : ℕ) (s1 s2 : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 17 >>= fun cs ↦
    VerifierProgram.require (powOKT T (cs.headD 0)) >>= fun _ ↦ pure (claimOfBH s1 s2 st (ringOutB1 cs))

/-- **§6.5's static conditions at shape B** (`M = 22`, 2 slice sets sharing `(f, g)`): the batch row
`(J₀ + 1)·L₀` admitted at `batchT` (`Params17BS.admitsT`), `batchT ≤ 2^64`, two slice claims on `M` variables. -/
def ringOKB (sh : Shape) (sl : List SliceClaim) : Prop :=
  Params17BS.admitsT ((sh.J₀ + 1) * sh.L₀) Params17BS.batchT = true ∧ Params17BS.batchT ≤ 2 ^ 64 ∧
    (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 2

instance (sh : Shape) (sl : List SliceClaim) : Decidable (ringOKB sh sl) := by
  unfold ringOKB; infer_instance

/-- Controls: `ringOKB` holds at `P17B` (`J₀ = 8`) for two slice claims on 22 variables; it fails at `J₀ = 9`
and with one slice claim. -/
theorem ringOKB_ctl (s p : SliceClaim) (hs : s.pt.length = 22) (hp : p.pt.length = 22) :
    ringOKB P17B [s, p] ∧ ¬ ringOKB { P17B with J₀ := 9 } [s, p] ∧ ¬ ringOKB P17B [s] := by
  refine ⟨⟨by decide +kernel, by decide +kernel, ?_, rfl⟩, fun h ↦ absurd h.1 (by decide +kernel),
    fun h ↦ absurd h.2.2.2 (by simp)⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hs
  · exact hp

/-- **§6.5 at shape B** (item list `B, G(0), D(16)`: the batch group at threshold `batchT`),
for the sponge slice claim `s1` and the `W = h42` slice claim `s2` sharing `(f, g)`. -/
def ringPhaseB (sh : Shape) (s1 s2 : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOKB sh [s1, s2]) >>= fun _ ↦ e2Sep >>= fun _ ↦
    VerifierProgram.readScalar >>= fun _ ↦ ringBodyB Params17BS.batchT s1 s2 st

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

/-- **`ProgB.ringOfD` in the word field** (`d2`): the sponge ring claim's weight on the committed stack. -/
def ringOfDF (c : SliceF) (f g : List FE2) : FClaim :=
  ⟨pushRF (ringOfF c f g).f, (ringOfF c f g).v⟩

theorem ringOfDF_dec (c : SliceF) (f g : List FE2) :
    (ringOfDF c f g).dec = ProgB.ringOfD c.dec (f.map FE2.toE2) (g.map FE2.toE2) := by
  have h := ringOfF_dec c f g
  refine Prod.ext (funext fun x => ?_)
    (show FE2.toE2 (ringOfF c f g).v = (ringOf c.dec (f.map FE2.toE2) (g.map FE2.toE2)).2 from congrArg Prod.snd h)
  show FE2.toE2 (pushRF (ringOfF c f g).f (x.map FE2.ofE2)) =
    Dup.pushR (ringOf c.dec (f.map FE2.toE2) (g.map FE2.toE2)).1 x
  rw [pushRF_dec, ← h]
  rfl

/-- The batched claim in the word field (2 slice claims sharing `(f, g)`; the sponge's on the committed stack). -/
def claimOfBHF (s1 s2 : SliceF) (st : List FClaim) (o : (List FE2 × List FE2) × FE2) : FClaim :=
  batchF o.2 (st.take 2 ++ ringOfDF s1 o.1.1 o.1.2 :: ringOfF s2 o.1.1 o.1.2 :: st.drop 2)

theorem claimOfBHF_dec (s1 s2 : SliceF) (st : List FClaim) (as : List Digest) :
    (claimOfBHF s1 s2 st (ringOutB1F as)).dec =
      ProgB.claimOfBH s1.dec s2.dec (st.map FClaim.dec) (ProgB.ringOutB1 (as.map chalOf)) := by
  simp only [claimOfBHF, ProgB.claimOfBH, batchF_dec, ringOfF_dec, ringOfDF_dec, ringOutB1F, ProgB.ringOutB1,
    map_fe2OfAns, List.map_take, List.map_drop, List.map_append, List.map_cons, decAns]

/-- **Fast `ProgB.ringPhaseB sh`** (17 draws, 2 shared-`(f, g)` slice claims, threshold test `powHeadT batchT`). -/
def fRingPhaseB (sh : Lvm6.Shape) (s1 s2 : SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Params17BS.admitsT ((sh.J₀ + 1) * sh.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64 ∧ s1.pt.length = sh.M ∧ s2.pt.length = sh.M)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 17) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) (VF.pure (claimOfBHF s1 s2 st (ringOutB1F as)))

theorem tw_ringPhaseB (sh : Lvm6.Shape) (s1 s2 : SliceF) (st : List FClaim) :
    TwinF FClaim.dec (ProgB.ringPhaseB sh s1.dec s2.dec (st.map FClaim.dec)) (fRingPhaseB sh s1 s2 st) := by
  unfold ProgB.ringPhaseB
  refine tw_guard _ _ ?_ ?_
  · simp only [ProgB.ringOKB, decide_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, SliceF.dec, List.length_map, List.length_cons, List.length_nil, and_true]
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_skipRead ?_
  unfold ProgB.ringBodyB
  refine tw_bindR (twin_samples 17) fun π as cs hcs tr => ?_
  subst hcs
  exact tw_guard _ _ (powHeadT_iff _ as) (tw_pure (claimOfBHF_dec s1 s2 st as)) π tr

end Lvm6.V
