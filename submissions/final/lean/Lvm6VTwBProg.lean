-- Shape B §6.1, Direct-Frobenius end (`subTB.bus = [.G 1, .E 31]`), and §6.5
-- (`A3b` Wave 6: `M_32 = 22`, `256 B` `2p` L0, NO `e2Sep` in `commitB`, `4×8` `frobCombine` 13 draws):
-- `commitB`, `frobBundleOf`, `frobEndB`, `ringOutB1`, `claimOfBH`, `ringBodyB`, `ringOKB`, `ringPhaseB`,
-- `InstB` (`Ti0`, `Ti1`, `pwA`, `pwB`, `acc`), and computable twins.
import Lvm6VTwBSp
import Lvm6VTwBClaims
import Lvm6VTwF
import Lvm6FormatP17B
import Lvm6VTwThr

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.ProgB

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.Ring Lvm6.Tower32

/-- **§6.1 at shape B (`M_32 = 22`)**: level-0 commitment of `levsB P17B` (`2^26` rows of `32` `u64` words = `256 B`),
one group `G(0) D(43)` (no `.B` separator so `fsLenOKB = true`: `32 + 32 + 8 = 72 ≠ 64, 256`), `E(2)`:
claim 0 is `q̃(z₀) = y₀`, claim 1 is `q̃(z₀') = y₀'`. -/
def commitB : VerifierProgram (StackClaim6 × StackClaim6) :=
  VerifierProgram.readCommitment ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd >>=
    fun _ ↦ grp6 (P17B.lvl 0).gOod (2 * P17B.M - 1) >>= fun z ↦
      e2Read >>= fun y ↦ e2Read >>= fun y' ↦
        pure ((fun pt ↦ eqPt (z.take P17B.M) pt, y), (fun pt ↦ eqPt (z.drop P17B.M) pt, y'))

/-- The 32-conjugate `FrobBundle32` merging `spBot`, `μ · spTop`, and `μ² · W` (`t₀` derived in char 2). -/
noncomputable def frobBundleOf (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) (μ : E2) (ts : List E2) : FrobBundle32 :=
  let tK : Fin 32 → E2 := fun k ↦
    if k.1 = 0 then
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval + ∑ j : Fin 31, frobE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k ↦ (fun pt ↦
    KBB.spFrobWtB 0 13 sp.1 k pt + invFrobE2 k.1 μ * KBB.spFrobWtB 25 13 sp.2 k pt +
      invFrobE2 k.1 (μ * μ) * PhB.wFrobWtB o k pt, tK k)⟩

/-- **Merged Direct-Frobenius end phase (`subTB.bus = [.G 2, .E 31]`)**:
draws `μ` (`G(2)`), reads 31 conjugate evaluations `t_1..t_31` (`E(31)`), and returns the
32-conjugate bundle `frobBundleOf sp o μ ts`. -/
noncomputable def frobEndB (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) : VerifierProgram FrobBundle32 :=
  e2Sample 2 >>= fun μ ↦
  e2Reads 31 >>= fun ts ↦
  pure (frobBundleOf sp o μ ts)

/-- The 13 draws of Shape B §6.5 (`4×8` `frobCombine`) read as `((f[4], g[8]), λ₀)`. -/
def ringOutB1 (cs : List E) : (List E2 × List E2) × E2 :=
  (((cs.take 4).map e2OfE, ((cs.drop 4).take 8).map e2OfE), e2OfE (cs.getD 12 0))

/-- **The batched claim at shape B** (1 merged 32-conjugate `FrobBundle32` combined via `(f[4], g[8])`):
claims 0 and 1 (§6.1's two OOD claims), `frobCombine fb f g` at index 2, rest; batched by `λ₀`. -/
def claimOfBH (fb : FrobBundle32) (st : List StackClaim6) (o : (List E2 × List E2) × E2) : StackClaim6 :=
  batch o.2 (st.take 2 ++ frobCombine fb o.1.1 o.1.2 :: st.drop 2)

/-- The 13 draws, proof of work at threshold `T`, and the batched claim. -/
def ringBodyB (T : ℕ) (fb : FrobBundle32) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 13 >>= fun cs ↦
    VerifierProgram.require (powOKT T (cs.headD 0)) >>= fun _ ↦ pure (claimOfBH fb st (ringOutB1 cs))

/-- **§6.5's static conditions at shape B** (`M_32 = 22`, single merged `FrobBundle32`). -/
def ringOKB (sh : Shape) : Prop :=
  Params17BS.admitsT ((sh.J₀ + 1) * sh.L₀) Params17BS.batchT = true ∧ Params17BS.batchT ≤ 2 ^ 64

instance (sh : Shape) : Decidable (ringOKB sh) := by
  unfold ringOKB; infer_instance

/-- Controls: `ringOKB` holds at `P17B` (`J₀ = 7`). -/
theorem ringOKB_ctl : ringOKB P17B ∧ ¬ ringOKB { P17B with J₀ := 9 } := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, fun h ↦ absurd h.1 (by decide +kernel)⟩

/-- **§6.5 at shape B** (`ringPartB`: `B, G(0), D(12)` — 13 draws at threshold `batchT`),
for the merged 32-conjugate bundle `fb`. -/
def ringPhaseB (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOKB sh) >>= fun _ ↦ e2Sep >>= fun _ ↦
    VerifierProgram.readScalar >>= fun _ ↦ ringBodyB Params17BS.batchT fb st

/-- The two-circuit typed data a shape-B header determines (`Ti0` Copy 0 `P17`, `Ti1` Copy 1 `Pure-Leaf_16`, zero `p_B`). -/
structure InstB where
  /-- Copy 0 (`P17`) typed instance. -/
  Ti0 : TInst6
  /-- Copy 1 (`Pure-Leaf_16`) typed instance. -/
  Ti1 : TInst6
  /-- Copy 0 public words. -/
  pwA : ℕ → FK
  /-- Copy 1 public words (`hdrLeafOf x`). -/
  pwB : ℕ → FK
  /-- `acc_A` (the parent header's `accIn`). -/
  acc : List E2 × E2

end Lvm6.ProgB

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring Lvm6.Tower32
open Lvm6.Ty (TInst6 phiVarsE)

/-! ## §6.1 at shape B (no `.B` separator) -/

/-- **Fast `ProgB.commitB`** (both OOD claims, no `e2Sep`). -/
def fCommitB : VF (FClaim × FClaim) :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (2 * P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure (pcF (z.take P17B.M, y), pcF (z.drop P17B.M, y'))

theorem tw_commitB : TwinF (fun c : FClaim × FClaim => (c.1.dec, c.2.dec)) ProgB.commitB fCommitB := by
  unfold ProgB.commitB fCommitB
  refine tw_bind (tw_commit _ _) fun _ => ?_
  refine tw_bind (tw_grp _ _ : TwinF _ (grp6 _ _) _) fun z => tw_bind tw_e2Read fun y =>
    tw_bind tw_e2Read fun y' => tw_pure ?_
  rw [pcF_dec, pcF_dec]
  simp only [pcDec, List.map_take, List.map_drop]

/-! ## Direct-Frobenius end phase (`subTB.bus = [.G 2, .E 31]`) -/

/-- Computable `frobBundleOf` in `FE2`. -/
def frobBundleOfF (sp : KClaimF × KClaimF) (o : OutBF) (μ : FE2) (ts : List FE2) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k => ⟨fun pt =>
    spFrobWtBF 0 sp.1 k pt + invFrobFE2 k.1 μ * spFrobWtBF 25 sp.2 k pt +
      invFrobFE2 k.1 (μ * μ) * wFrobWtBF o k pt, tK k⟩⟩

theorem frobBundleOfF_dec (sp : KClaimF × KClaimF) (o : OutBF) (μ : FE2) (ts : List FE2) :
    (frobBundleOfF sp o μ ts).dec = ProgB.frobBundleOf (sp.1.dec, sp.2.dec) (outBD o) (FE2.toE2 μ) (ts.map FE2.toE2) := by
  unfold FrobBundleF32.dec frobBundleOfF ProgB.frobBundleOf
  congr 1
  funext k
  refine Prod.ext (funext fun x => ?_) ?_
  · simp only [FClaim.dec, toE2_add', toE2_mul', toE2_spFrobWtBF, toE2_invFrobFE2, toE2_wFrobWtBF]
  · simp only [FClaim.dec]
    split_ifs
    · rw [toE2_add', toE2_add', toE2_add', toE2_mul', toE2_mul', toE2_mul', ← coe_tE, map_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
      rw [coe_tE, toE2_frobFE2, toE2_getD]
    · exact toE2_getD ts (k.1 - 1)

/-- **Fast `ProgB.frobEndB`** (`G(2) E(31)`). -/
def fFrobEndB (sp : KClaimF × KClaimF) (o : OutBF) : VF FrobBundleF32 :=
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.pure (frobBundleOfF sp o μ ts)

theorem tw_frobEndB (sp : KClaimF × KClaimF) (o : OutBF) :
    TwinF FrobBundleF32.dec (ProgB.frobEndB (sp.1.dec, sp.2.dec) (outBD o)) (fFrobEndB sp o) := by
  unfold ProgB.frobEndB fFrobEndB
  exact tw_bind (tw_e2Sample 2) fun μ =>
    tw_bind (tw_e2Reads 31) fun ts =>
      tw_pure (frobBundleOfF_dec sp o μ ts)

/-! ## §6.5 at shape B (`4×8` `frobCombine`, 13 draws) -/

/-- The 13 answers in the word field: `((f[4], g[8]), λ₀)`. -/
def ringOutB1F (as : List Digest) : (List FE2 × List FE2) × FE2 :=
  (((as.take 4).map fe2OfAns, ((as.drop 4).take 8).map fe2OfAns), ansAt as 12)

/-- The batched claim in the word field (1 merged 32-conjugate `FrobBundleF32`). -/
def claimOfBHF (fb : FrobBundleF32) (st : List FClaim) (o : (List FE2 × List FE2) × FE2) : FClaim :=
  batchF o.2 (st.take 2 ++ frobCombineF fb o.1.1 o.1.2 :: st.drop 2)

theorem claimOfBHF_dec (fb : FrobBundleF32) (st : List FClaim) (as : List Digest) :
    (claimOfBHF fb st (ringOutB1F as)).dec =
      ProgB.claimOfBH fb.dec (st.map FClaim.dec) (ProgB.ringOutB1 (as.map chalOf)) := by
  simp only [claimOfBHF, ProgB.claimOfBH, batchF_dec, frobCombineF_dec, ringOutB1F, ProgB.ringOutB1,
    map_fe2OfAns, List.map_take, List.map_drop, List.map_append, List.map_cons, decAns]

/-- **Fast `ProgB.ringPhaseB sh`** (`13` draws, 1 merged `FrobBundleF32`, threshold `batchT`). -/
def fRingPhaseB (sh : Lvm6.Shape) (fb : FrobBundleF32) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Params17BS.admitsT ((sh.J₀ + 1) * sh.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) (VF.pure (claimOfBHF fb st (ringOutB1F as)))

theorem tw_ringPhaseB (sh : Lvm6.Shape) (fb : FrobBundleF32) (st : List FClaim) :
    TwinF FClaim.dec (ProgB.ringPhaseB sh fb.dec (st.map FClaim.dec)) (fRingPhaseB sh fb st) := by
  unfold ProgB.ringPhaseB fRingPhaseB
  refine tw_guard _ _ ?_ ?_
  · simp only [ProgB.ringOKB, decide_eq_true_iff]
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_skipRead ?_
  unfold ProgB.ringBodyB
  refine tw_bindR (twin_samples 13) fun π as cs hcs tr => ?_
  subst hcs
  exact tw_guard _ _ (powHeadT_iff _ as) (tw_pure (claimOfBHF_dec fb st as)) π tr

end Lvm6.V
