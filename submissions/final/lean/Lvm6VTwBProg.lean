-- Shape B, fast side of §6.1 (`M = 22`): `fCommitB`, `tw_commitB`. The spec side (`ProgB.commitB`, the Frobenius
-- switch `frobEndB`, `ringPhaseB`, `InstB`) is in `Lvm6PhBRing`; the twins of the switch (`fFrobEndB`) and of §6.5
-- (`fRingPhaseB`) follow here, on the kernels of `Lvm6VTwBFrob` (`rf6`).
import Lvm6PhBRing
import Lvm6VTwBSp
import Lvm6VTwBTy
import Lvm6VTwF
import Lvm6FormatP17B
import Lvm6VTwThr
import Lvm6VTwBClaims

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring Lvm6.FrobK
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

/-! ## The Frobenius switch (`rf6`) -/

/-- The decoding of the halving pairs `(R_i, λ_i)`. -/
def rlD (rl : List (FE2 × FE2)) : List (E2 × E2) := rl.map fun p => (FE2.toE2 p.1, FE2.toE2 p.2)

/-- **Fast `ProgB.frobRounds n`**: `n` times `E(1)` (`R_i`), `G(1)` (`λ_i`). -/
def fFrobRounds : ℕ → VF (List (FE2 × FE2))
  | 0 => VF.pure []
  | n + 1 => VF.bind fReadF fun R => VF.bind (fE2Sample gC1) fun lam =>
      VF.bind (fFrobRounds n) fun rl => VF.pure ((R, lam) :: rl)

theorem tw_frobRounds : ∀ n, TwinP (fun rl => rl.length = n) rlD (ProgB.frobRounds n) (fFrobRounds n)
  | 0 => twP_pure rfl rfl
  | n + 1 =>
    tw_bindG (f := fun R => e2Sample gC1 >>= fun lam => ProgB.frobRounds n >>= fun rl => pure ((R, lam) :: rl))
      tw_e2Read fun R =>
    tw_bindG (f := fun lam => ProgB.frobRounds n >>= fun rl => pure ((FE2.toE2 R, lam) :: rl))
      (tw_e2Sample gC1) fun lam =>
    twP_bind (tw_frobRounds n) fun rl hrl => twP_pure rfl (by simp [hrl])

/-- **The switch's claim from the slot claim and the planes' bit claim in the word field** (`ProgB.frobClaim`):
`frobClaimSF`. -/
def frobClaimBF (sp : SlotClaimF) (w : BitClaimF) (μ : FE2) (rl : List (FE2 × FE2)) : FClaim :=
  frobClaimSF sp w μ rl

theorem frobClaimBF_dec (sp : SlotClaimF) (w : BitClaimF) (μ : FE2) (rl : List (FE2 × FE2)) (hrl : rl.length = 6) :
    (frobClaimBF sp w μ rl).dec = ProgB.frobClaim sp.dec w.dec (FE2.toE2 μ) (rlD rl) := by
  have h : ∀ om : List FE2, (fun z ↦ FE2.toE2 (om.getD z 0)) = fun z ↦ (om.map FE2.toE2).getD z 0 :=
    fun om => funext fun z => toE2_getD om z
  rw [frobClaimBF, frobClaimSF_dec _ _ _ _ hrl, h]
  rfl

/-- **Fast `ProgB.frobEndB`**: `G(1)` (`μ`), six `(R_i, λ_i)`, the claim the switch leaves. -/
def fFrobEndB (sp : SlotClaimF) (w : BitClaimF) : VF FClaim :=
  VF.bind (fE2Sample gC1) fun μ => VF.bind (fFrobRounds 6) fun rl => VF.pure (frobClaimBF sp w μ rl)

theorem tw_frobEndB (sp : SlotClaimF) (w : BitClaimF) : TwinF FClaim.dec (ProgB.frobEndB sp.dec w.dec) (fFrobEndB sp w) := by
  unfold ProgB.frobEndB fFrobEndB
  exact tw_bind (tw_e2Sample gC1) fun μ => twP_bind (tw_frobRounds 6) fun rl hrl =>
    tw_pure (frobClaimBF_dec sp w μ rl hrl)

/-! ## §6.5 at shape B (the batch group alone) -/

/-- The batched claim in the word field: the switch's claim at index 2. -/
def claimOfBHF (fin : FClaim) (st : List FClaim) (lam0 : FE2) : FClaim :=
  batchF lam0 (st.take 2 ++ fin :: st.drop 2)

theorem claimOfBHF_dec (fin : FClaim) (st : List FClaim) (lam0 : FE2) :
    (claimOfBHF fin st lam0).dec = ProgB.claimOfBH fin.dec (st.map FClaim.dec) (FE2.toE2 lam0) := by
  simp only [claimOfBHF, ProgB.claimOfBH, batchF_dec, List.map_append, List.map_cons, List.map_take,
    List.map_drop]

/-- **Fast `ProgB.ringPhaseB sh`**: the static row, the batch group at `batchT`, the batched claim. -/
def fRingPhaseB (sh : Lvm6.Shape) (fin : FClaim) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Params17BS.admitsT ((sh.J₀ - 1) * sh.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (fGrpT Params17BS.batchT 0) fun v => VF.pure (claimOfBHF fin st (v.getD 0 0))

theorem tw_ringPhaseB (sh : Lvm6.Shape) (fin : FClaim) (st : List FClaim) :
    TwinF FClaim.dec (ProgB.ringPhaseB sh fin.dec (st.map FClaim.dec)) (fRingPhaseB sh fin st) := by
  unfold ProgB.ringPhaseB
  refine tw_guard _ _ ?_ ?_
  · simp only [ProgB.ringOKB, decide_eq_true_iff]
  exact tw_bind (tw_grpT _ _ : TwinF _ (grp6T _ _) _) fun v =>
    tw_pure (by rw [claimOfBHF_dec, toE2_getD])

end Lvm6.V
