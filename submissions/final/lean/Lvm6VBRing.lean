import Lvm6VTwBSp
import Lvm6VTwBClaims
import PackedBundle0237Part1
import PackedBundle0144Part1
import Lvm6FSCert
import Lvm6VPhiRK
import Lvm6PhBTyCheck
import PackedBundle0187Part1
import PackedBundle0202
import PackedBundle0266
import LvmLog
import Lvm6VHdr
import Lvm6VM2W
import PackedBundle0204

section BroadPackedBundle0268
section ScopeLvm6VTwBProg
-- Step-16 `1-SP` §6.1, Direct-Frobenius end (`subTB.bus = [.G 2, .E 31]`), and §6.5
-- (`T0-3L-S6D4-Mid`: `M_32 = 21`, `256 B` L0, `SP-NO-SEG0` `spFrobWtB_bot` + `μ·spFrobWtB 0 12` + `μ²·wFrobWtB`,
-- `4×8` `frobCombine` 13 draws, `J₀ = 4`, `L₀ = 2527`): `commitB`, `frobBundleOf`, `frobEndB`, `ringPhaseB`, and twins.






set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.ProgB

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6)
open Lvm6.Ring Lvm6.Tower32

/-- **§6.1 at Step-16 `1-SP` (`M_32 = 21`)**: level-0 commitment of `levsB P17B` (`2^25` rows of `32` `u64` words = `256 B`),
one group `G(0) D(41)` (`2 * 21 - 1`), `E(2)`: claim 0 is `q̃(z₀) = y₀`, claim 1 is `q̃(z₀') = y₀'`. -/
def commitB : VerifierProgram (StackClaim6 × StackClaim6) :=
  VerifierProgram.readCommitment ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd >>=
    fun _ ↦ grp6 (P17B.lvl 0).gOod (2 * P17B.M - 1) >>= fun z ↦
      e2Read >>= fun y ↦ e2Read >>= fun y' ↦
        pure ((fun pt ↦ eqPt (z.take P17B.M) pt, y), (fun pt ↦ eqPt (z.drop P17B.M) pt, y'))

/-- The 32-conjugate `FrobBundle32` merging `spBot` (`SP-NO-SEG0`), `μ · spTop` (`slotOff = 0, h = 12`),
and `μ² · W` (`24` bit planes at `127 * 2^14`), with `t₀` derived in char 2. -/
noncomputable def frobBundleOf (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) (μ : E2) (ts : List E2) : FrobBundle32 :=
  let tK : Fin 32 → E2 := fun k ↦
    if k.1 = 0 then
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval + ∑ j : Fin 31, frobE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k ↦ (fun pt ↦
    SPB.spFrobWtB_bot sp.1 k pt + invFrobE2 k.1 μ * KBB.spFrobWtB 0 12 sp.2 k pt +
      invFrobE2 k.1 (μ * μ) * PhB.wFrobWtB o k pt, tK k)⟩

/-- **Merged Direct-Frobenius end phase (`subTB.bus = [.G 2, .E 31]`)**:
draws `μ` (`G(2)`), reads 31 conjugate evaluations `t_1..t_31` (`E(31)`), returns `frobBundleOf sp o μ ts`. -/
noncomputable def frobEndB (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) : VerifierProgram FrobBundle32 :=
  e2Sample 2 >>= fun μ ↦
  e2Reads 31 >>= fun ts ↦
  pure (frobBundleOf sp o μ ts)

/-- The 13 draws of Shape B §6.5 (`4×8` `frobCombine`) read as `((f[4], g[8]), λ₀)`. -/
def ringOutB1 (cs : List E) : (List E2 × List E2) × E2 :=
  (((cs.take 4).map e2OfE, ((cs.drop 4).take 8).map e2OfE), e2OfE (cs.getD 12 0))

/-- **The batched claim at Step-16 `1-SP`** (`J₀ = 4` claims: 2 OOD + `frobCombine fb` + 1 lifted typed region claim). -/
def claimOfBH (fb : FrobBundle32) (st : List StackClaim6) (o : (List E2 × List E2) × E2) : StackClaim6 :=
  batch o.2 (st.take 2 ++ frobCombine fb o.1.1 o.1.2 :: st.drop 2)

/-- The 13 draws, proof of work at threshold `T`, and the batched claim. -/
def ringBodyB (T : ℕ) (fb : FrobBundle32) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 13 >>= fun cs ↦
    VerifierProgram.require (powOKT T (cs.headD 0)) >>= fun _ ↦ pure (claimOfBH fb st (ringOutB1 cs))

/-- **§6.5's static conditions at Step-16 `1-SP`** (`M_32 = 21`, `J₀ = 4`, `L₀ = 2527`). -/
def ringOKB (sh : Shape) : Prop :=
  Params17BS.admitsT ((sh.J₀ + 1) * sh.L₀) Params17BS.batchT = true ∧ Params17BS.batchT ≤ 2 ^ 64

instance (sh : Shape) : Decidable (ringOKB sh) := by
  unfold ringOKB; infer_instance

/-- Controls: `ringOKB` holds at `P17B` (`J₀ = 4`). -/
theorem ringOKB_ctl : ringOKB P17B :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **§6.5 at Step-16 `1-SP`** (`ringPartB`: `B, G(0), D(12)` — 13 draws at threshold `batchT`). -/
def ringPhaseB (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOKB sh) >>= fun _ ↦ e2Sep >>= fun _ ↦
    VerifierProgram.readScalar >>= fun _ ↦ ringBodyB Params17BS.batchT fb st

/-- The two-circuit typed data a Step-16 `1-SP` header determines (`Ti0` = `Pure4`, `Ti1` = `Leaf4`, 44-var `acc`). -/
structure InstB where
  Ti0 : TInst6
  Ti1 : TInst6
  pwA : ℕ → FK
  pwB : ℕ → FK
  acc : List E2 × E2

end Lvm6.ProgB

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring Lvm6.Tower32
open Lvm6.Ty (TInst6)

/-! ## §6.1 at Step-16 `1-SP` -/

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

/-- Computable `frobBundleOf` in `FE2` (`SP-NO-SEG0` `spFrobWtB_botF` + `μ·spFrobWtBF 0` + `μ²·wFrobWtBF`). -/
def frobBundleOfF (sp : KClaimF × KClaimF) (o : OutBF) (μ : FE2) (ts : List FE2) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k => ⟨fun pt =>
    spFrobWtB_botF sp.1 k pt + invFrobFE2 k.1 μ * spFrobWtBF 0 sp.2 k pt +
      invFrobFE2 k.1 (μ * μ) * wFrobWtBF o k pt, tK k⟩⟩

theorem frobBundleOfF_dec (sp : KClaimF × KClaimF) (o : OutBF) (μ : FE2) (ts : List FE2) :
    (frobBundleOfF sp o μ ts).dec = ProgB.frobBundleOf (sp.1.dec, sp.2.dec) (outBD o) (FE2.toE2 μ) (ts.map FE2.toE2) := by
  unfold FrobBundleF32.dec frobBundleOfF ProgB.frobBundleOf
  congr 1
  funext k
  refine Prod.ext (funext fun x => ?_) ?_
  · simp only [FClaim.dec, toE2_add', toE2_mul', toE2_spFrobWtB_botF, toE2_spFrobWtBF,
      toE2_invFrobFE2, toE2_wFrobWtBF]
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

/-! ## §6.5 at Step-16 `1-SP` (`4×8` `frobCombine`, 13 draws) -/

def ringOutB1F (as : List Digest) : (List FE2 × List FE2) × FE2 :=
  (((as.take 4).map fe2OfAns, ((as.drop 4).take 8).map fe2OfAns), ansAt as 12)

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

end ScopeLvm6VTwBProg

section ScopeCombinedCommit
-- Step-16 `1-SP` §6.1 commit soundness (`T0-3L-S6D4-Mid`: `M_32 = 21`, `ht = [25, 24, 24]`, `L₀ = 2527`):
-- `ProgB.commitB` (`CAP(0)`, `G(0) D(41)`, `E(2)`: two independent OOD points of 21 coordinates at grind 0),
-- run after a commit-free prefix, pins `IDBc` (`= IDB`, `L₀ = 2527`, agreement `≥ 1,055,113 − 6`),
-- makes one commitment, and ties `(claim0B, claim1B)` to `IDBc.cands`.







set_option autoImplicit false

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal

/-! ## The seam with shape B's two OOD claims (`IDBc = IDB`) -/

/-- The candidates at shape B (`M = 21`). -/
abbrev candsDBc : List Ev → Set Stack := candsDB

/-- The pin at shape B (`M = 21`). -/
abbrev pinnedDBc : List Ev → Prop := pinnedDB

/-- The candidate seam at shape B (`L₀ = 2527`, definitionally equal to `IDB`). -/
noncomputable abbrev IDBc : OpeningIface := IDB

/-- **The two OOD claims tie the candidates to the list** (`OpeningIface.Tied` for a pair): a list member satisfies
both `c₀` and `c₁` exactly when it is a candidate. -/
def TiedB (c0 c1 : StackClaim6) (h : List Ev) : Prop :=
  ∀ q ∈ IDBc.ball h, ((c0.Holds 21 q ∧ c1.Holds 21 q) ↔ q ∈ IDBc.cands h)

/-- `TiedB` survives extension of a pinned history. -/
theorem TiedB.append {c0 c1 : StackClaim6} {h : List Ev} (l : List Ev) (hp : IDBc.pinned h)
    (ht : TiedB c0 c1 h) : TiedB c0 c1 (h ++ l) := by
  intro q hq
  rw [IDBc.cands_append h l hp]
  exact ht q (by rwa [IDBc.ball_append h l hp] at hq)

/-- **Doom moves from the candidates to the list** with both OOD claims (the bridge before §6.5). -/
theorem TiedB.doomed_ball {c0 c1 : StackClaim6} {h : List Ev} {A : Stack → Prop} (ht : TiedB c0 c1 h)
    (hd : Doomed IDBc.cands A h) : Doomed IDBc.ball (fun q ↦ (c0.Holds 21 q ∧ c1.Holds 21 q) ∧ A q) h :=
  fun q hq ⟨h0, ha⟩ ↦ hd q ((ht q hq).1 h0) ha

/-! ## The pin's collision count (`M = 21`, `L₀ = 2527`) -/

/-- The shape-B level-0 ball of a list of commitments (`ht = 25`, `A_end = 1055113`, `κ = 15`). -/
noncomputable def ballCB (cs : List (ℕ × ℕ × Word)) : Set Stack :=
  decDB '' ↑(tupleList (domE 25 (by norm_num)) (wordE true 0 (0 + 6) 25 cs) (1055113 - 6) (2 ^ 15 - 1 + 6))

theorem ballDB_ballCB (h : List Ev) : ballDB h = ballCB (commits h) := ballDB_eq h

/-- A weight's value on a stack (the left side of `Holds 21`). -/
noncomputable def evalSB (w : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 21), w (boolPt 21 x) * algebraMap K E2 (q x)

/-- No two distinct ball members have the same values under both `w₀` and `w₁`. -/
def GoodWB2 (w0 w1 : List E2 → E2) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∀ q ∈ ballCB cs, ∀ q' ∈ ballCB cs, q ≠ q' → evalSB w0 q ≠ evalSB w0 q' ∨ evalSB w1 q ≠ evalSB w1 q'

/-- A stack's cube table on 21 bits. -/
noncomputable def tabQB (q : Stack) : (Fin 21 → Bool) → E2 := fun b ↦ algebraMap K E2 (q (bitsToNat b))

theorem boolPt_bitsB (b : Fin 21 → Bool) :
    boolPt 21 (bitsToNat b) = List.ofFn fun i : Fin 21 ↦ if b i then (1 : E2) else 0 := by
  rw [Lvm6.Whir.boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i ↦ by rw [testBit_bitsToNat])

theorem evalSB_eq_mle (u : Fin 21 → E2) (q : Stack) :
    evalSB (fun pt ↦ eqPt (List.ofFn u) pt) q = mleEval u (tabQB q) := by
  unfold evalSB
  rw [← (bitsEquiv 21).sum_comp]
  simp only [mleEval, mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bitsEquiv_val, boolPt_bitsB, eqPt_ofFn, mul_comm]
  unfold tabQB
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases hb : b i
  · simp only [hb, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero,
      MvPolynomial.eval_X]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_sub, MvPolynomial.eval_X, map_one]
    rw [CharTwo.sub_eq_add]

theorem decDB_periodic (U : Tup E2 (0 + 6)) (x : ℕ) :
    decDB U x = decDB U (bitsToNat fun i : Fin 21 ↦ x.testBit i) := by
  unfold decDB plainDecDB
  have h1 : (fun i : Fin (0 + 6) ↦ x.testBit (15 + i)) =
      (fun i : Fin (0 + 6) ↦ (bitsToNat fun j : Fin 21 ↦ x.testBit j).testBit (15 + i)) := by
    funext i
    exact (testBit_bitsToNat (fun j : Fin 21 ↦ x.testBit j) ⟨15 + i, by omega⟩).symm
  have h2 : (fun i : Fin 15 ↦ x.testBit i) =
      (fun i : Fin 15 ↦ (bitsToNat fun j : Fin 21 ↦ x.testBit j).testBit i) := by
    funext i
    exact (testBit_bitsToNat (fun j : Fin 21 ↦ x.testBit j) ⟨i, by omega⟩).symm
  rw [h1, h2]

theorem tabQB_ne {cs : List (ℕ × ℕ × Word)} {q q' : Stack} (hq : q ∈ ballCB cs) (hq' : q' ∈ ballCB cs)
    (hne : q ≠ q') : tabQB q ≠ tabQB q' := by
  obtain ⟨U, -, rfl⟩ := hq
  obtain ⟨U', -, rfl⟩ := hq'
  intro ht
  apply hne
  funext x
  rw [decDB_periodic U x, decDB_periodic U' x]
  exact (algebraMap K E2).injective (congrFun ht _)

theorem ballCB_finite (cs : List (ℕ × ℕ × Word)) : (ballCB cs).Finite :=
  Set.Finite.image _ (Finset.finite_toSet _)

theorem ballCB_card (cs : List (ℕ × ℕ × Word)) : (ballCB_finite cs).toFinset.card ≤ 2527 := by
  rw [← Set.ncard_eq_toFinset_card _ (ballCB_finite cs)]
  unfold ballCB
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

/-- The first point of a 42-draw group (its first 21 values). -/
def lftB (u : Fin 42 → E2) : Fin 21 → E2 := fun i ↦ u ⟨i, by omega⟩

/-- The second point of a 42-draw group (its last 21 values). -/
def rgtB (u : Fin 42 → E2) : Fin 21 → E2 := fun i ↦ u ⟨21 + i, by omega⟩

theorem ofFn_lftB {z : List E2} (hz : z.length = 42) : List.ofFn (lftB (gv (k := 42) z)) = z.take 21 :=
  List.ext_getElem (by simp [hz]) fun i h1 h2 ↦ by
    simp only [List.getElem_ofFn, lftB, gv, List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

theorem ofFn_rgtB {z : List E2} (hz : z.length = 42) : List.ofFn (rgtB (gv (k := 42) z)) = z.drop 21 :=
  List.ext_getElem (by simp [hz]) fun i h1 h2 ↦ by
    simp only [List.getElem_ofFn, rgtB, gv, List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

/-- Independent halves: the 42-tuples whose halves satisfy `A` and `B` number at most `|A|·|B|`. -/
theorem card_halves_le (A B : (Fin 21 → E2) → Prop) [DecidablePred A] [DecidablePred B] :
    (univ.filter fun u : Fin 42 → E2 ↦ A (lftB u) ∧ B (rgtB u)).card ≤
      (univ.filter A).card * (univ.filter B).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun u ↦ (lftB u, rgtB u)) (fun u hu ↦ ?_) (fun u _ u' _ he ↦ ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact hu
  · funext t
    obtain ⟨t, ht⟩ := t
    by_cases h : t < 21
    · exact congrFun (congrArg Prod.fst he) ⟨t, h⟩
    · have := congrFun (congrArg Prod.snd he) ⟨t - 21, by omega⟩
      simp only [rgtB] at this
      rwa [show (⟨21 + (t - 21), by omega⟩ : Fin 42) = ⟨t, ht⟩ from Fin.ext (by simp; omega)] at this

open Classical in
/-- **The pin's bad points at shape B**: at most `C(2527, 2)·(21·|E2|^20)²` of the `|E2|^42` group values. -/
theorem card_collide_leB2 (cs : List (ℕ × ℕ × Word)) :
    (univ.filter fun u : Fin 42 → E2 ↦ ¬ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs).card ≤
      Nat.choose 2527 2 * (21 * Fintype.card E2 ^ 20) ^ 2 := by
  set B := (ballCB_finite cs).toFinset
  let bad : Finset Stack → Finset (Fin 42 → E2) := fun s ↦
    univ.filter fun u ↦ ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧ mleEval (lftB u) (tabQB q) = mleEval (lftB u) (tabQB q') ∧
      mleEval (rgtB u) (tabQB q) = mleEval (rgtB u) (tabQB q')
  have hsub : (univ.filter fun u : Fin 42 → E2 ↦ ¬ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs) ⊆ (B.powersetCard 2).biUnion bad := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodWB2, not_forall, not_or, not_not,
      exists_prop] at hu
    obtain ⟨q, hq, q', hq', hne, he0, he1⟩ := hu
    refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (ballCB_finite cs).mem_toFinset.mpr hq
      · rw [Finset.mem_singleton.mp hr]; exact (ballCB_finite cs).mem_toFinset.mpr hq'
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, by simp, q', by simp, hne, ?_, ?_⟩
      · rwa [evalSB_eq_mle, evalSB_eq_mle] at he0
      · rwa [evalSB_eq_mle, evalSB_eq_mle] at he1
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ (21 * Fintype.card E2 ^ 20) ^ 2 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (ballCB_finite cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (ballCB_finite cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    let P : (Fin 21 → E2) → Prop := fun v ↦ mleEval v (tabQB q) = mleEval v (tabQB q')
    have hP : (univ.filter P).card ≤ 21 * Fintype.card E2 ^ 20 := card_mle_eq_le (tabQB_ne hq hq' hne)
    refine le_trans (Finset.card_le_card fun u hu ↦ ?_)
      ((card_halves_le P P).trans (by rw [sq]; exact Nat.mul_le_mul hP hP))
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨a, ha, b, hb, hab, he0, he1⟩ := hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨he0, he1⟩
    · exact ⟨he0.symm, he1.symm⟩
    · exact absurd rfl hab
  calc _ ≤ ((B.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B.powersetCard 2, (21 * Fintype.card E2 ^ 20) ^ 2 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (21 * Fintype.card E2 ^ 20) ^ 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose 2527 2 * (21 * Fintype.card E2 ^ 20) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (ballCB_card cs))

/-- The OOD group's escape at shape B: `C(2527, 2)·21²/2^256` (two independent points, grind 0). -/
noncomputable def eOodB2 : ℝ≥0∞ := ((Nat.choose 2527 2 * 21 * 21 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)

theorem eOodB2_le : eOodB2 ≤ Lvm6.εI := by
  have e : ((25 * 2 ^ 123 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) = (25 : ℝ≥0∞) * 2⁻¹ ^ 133 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, div_eq_mul_inv,
      ENNReal.inv_pow, show (2 : ℝ≥0∞)⁻¹ ^ 256 = 2⁻¹ ^ (123 + 133) from rfl, mul_assoc,
      mul_comm ((2 : ℝ≥0∞) ^ 123), Lvm6.two_inv_pow_mul_two_pow']
  change eOodB2 ≤ (25 : ℝ≥0∞) * 2⁻¹ ^ 133
  rw [← e]
  unfold eOodB2
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  rw [Nat.choose_two_right]
  norm_num

open Classical in
theorem grpE_good_leB2 (cs : List (ℕ × ℕ × Word)) :
    grpE E2 0 41 (fun u ↦ ¬ (cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs)) ≤ eOodB2 ∨ cs.length ≠ 1 := by
  by_cases hl : cs.length = 1
  · left
    unfold grpE eOodB2
    have hn : Nat.choose 2527 2 * (21 * Fintype.card E2 ^ 20) ^ 2 =
        (Nat.choose 2527 2 * 21 * 21) * (2 ^ 128) ^ 40 := by rw [card_E2]; ring
    have hd : (Fintype.card E2 : ℝ≥0∞) ^ (41 + 1) = ((2 ^ 256 : ℕ) : ℝ≥0∞) * (((2 ^ 128) ^ 40 : ℕ) : ℝ≥0∞) := by
      rw [card_E2]; push_cast; ring
    calc _ ≤ ((Nat.choose 2527 2 * (21 * Fintype.card E2 ^ 20) ^ 2 : ℕ) : ℝ≥0∞) /
            (Fintype.card E2 : ℝ≥0∞) ^ (41 + 1) := by
          rw [pow_zero, one_mul]
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := univ.filter fun u ↦
            ¬ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt) (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs)
            fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact fun h ↦ hu ⟨hl, h⟩
          · exact_mod_cast card_collide_leB2 cs
      _ = _ := by
          rw [hn, hd, Nat.cast_mul]
          exact ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)
  · exact Or.inr hl

noncomputable def cGrp0B : Spec (grp6 0 41) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ ((commits h).length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB (gv (k := 42) z))) pt)
      (fun pt ↦ eqPt (List.ofFn (rgtB (gv (k := 42) z))) pt) (commits h)) ∧ z.length = 42) Lvm6.εI 0 0 :=
  ((chalE2.grpSpec 0 41 (by show 0 ≤ 64; norm_num) (fun cs ↦ cs.length = 1)
      (fun u cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (List.ofFn (lftB u)) pt)
        (fun pt ↦ eqPt (List.ofFn (rgtB u)) pt) cs) eOodB2
      (eOodB2_le.trans_lt Lvm6.εI_lt_one)
      (fun cs hl ↦ (grpE_good_leB2 cs).resolve_right fun h ↦ h hl)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) eOodB2_le le_rfl le_rfl).traceAnd (fun z _ ↦ z.length = 42)
    (fun _ _ _ _ _ ha ↦ by
      obtain ⟨x, c, cs, -, hl, rfl⟩ := grp6_run ha
      simp [hl])

noncomputable def cGrpB : Spec (grp6 0 41) (fun h ↦ (commits h).length = 1)
    (fun z h ↦ (commits h).length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 21) pt) (fun pt ↦ eqPt (z.drop 21) pt)
      (commits h)) Lvm6.εI 0 0 :=
  cGrp0B.mono (fun _ h ↦ h) (fun z h hp ↦ by
      obtain ⟨⟨hl, hg⟩, hz⟩ := hp
      rw [ofFn_lftB hz, ofFn_rgtB hz] at hg
      exact ⟨hl, hg⟩) le_rfl le_rfl le_rfl

/-- A read keeps an invariant of the commitments. -/
noncomputable def cReadB (P : List (ℕ × ℕ × Word) → Prop) : Spec e2Read
    (fun h ↦ P (commits h)) (fun _ h ↦ P (commits h)) Lvm6.εI 0 0 :=
  readFSpec chalE2 (εmax := Lvm6.εI) (Inv := P) (by positivity)

/-- The commitment after a commit-free prefix. -/
noncomputable def cCommitB (ht wd : ℕ) :
    Spec (VerifierProgram.readCommitment ht wd) (fun h ↦ commits h = [])
      (fun _ h ↦ (commits h).length = 1) Lvm6.εI 0 0 :=
  Spec.commitP (Pre := fun h ↦ commits h = []) (Post := fun _ h ↦ (commits h).length = 1) ht wd
    (fun h₀ W hP _ ↦ by rw [commits_app, hP]; rfl) (by positivity)

/-- The core's postcondition: one commitment, and the two claims' weights jointly separate the ball. -/
def CorePostB (c : StackClaim6 × StackClaim6) (h : List Ev) : Prop :=
  (commits h).length = 1 ∧ ∃ z0 z1 : List E2, ∃ y0 y1 : E2,
    c = ((fun pt ↦ eqPt z0 pt, y0), (fun pt ↦ eqPt z1 pt, y1)) ∧
    GoodWB2 (fun pt ↦ eqPt z0 pt) (fun pt ↦ eqPt z1 pt) (commits h)

theorem commitB_eq : ProgB.commitB = (VerifierProgram.readCommitment 25 32 >>= fun _ ↦
    grp6 0 41 >>= fun z ↦ e2Read >>= fun y ↦ e2Read >>= fun y' ↦
      (pure ((fun pt ↦ eqPt (z.take 21) pt, y), (fun pt ↦ eqPt (z.drop 21) pt, y')) :
        VerifierProgram (StackClaim6 × StackClaim6))) := rfl

noncomputable def commitCoreB :
    Spec ProgB.commitB (fun h ↦ commits h = []) CorePostB Lvm6.εI 0 0 := by
  rw [commitB_eq]
  exact (cCommitB 25 32).bind' fun _ ↦ cGrpB.bind' fun z ↦
    (cReadB fun cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 21) pt) (fun pt ↦ eqPt (z.drop 21) pt)
      cs).bind' fun y ↦
    (cReadB fun cs ↦ cs.length = 1 ∧ GoodWB2 (fun pt ↦ eqPt (z.take 21) pt) (fun pt ↦ eqPt (z.drop 21) pt)
      cs).bind' fun y' ↦
    (Spec.ret (Post := CorePostB) ((fun pt ↦ eqPt (z.take 21) pt, y), (fun pt ↦ eqPt (z.drop 21) pt, y'))).mono
      (fun _ hp ↦ ⟨hp.1, z.take 21, z.drop 21, y, y', rfl, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem commitB_run {l : List Ev} {c : StackClaim6 × StackClaim6} (h : ProgB.commitB.after l = some (.ret c)) :
    ∃ (W : Word) (x : E) (ds : List E) (y y' : E),
      l = [Ev.commit 25 32 W, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']) ∧
      ds.length = 42 ∧
      c = ((fun pt ↦ eqPt ((ds.map e2OfE).take 21) pt, e2OfE y),
        (fun pt ↦ eqPt ((ds.map e2OfE).drop 21) pt, e2OfE y')) := by
  rw [commitB_eq] at h
  obtain ⟨_, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨W, rfl⟩ := readCommitment_run h1
  obtain ⟨z, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hA
  obtain ⟨x, c, cs, rfl, hlen, rfl⟩ := grp6_run h3
  obtain ⟨y, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨y0, rfl, rfl⟩ := e2Read_run h4
  obtain ⟨y', l₅, r₅, rfl, h5, hE⟩ := after_bind_ret hD
  obtain ⟨y1, rfl, rfl⟩ := e2Read_run h5
  obtain ⟨rfl, hc⟩ := after_ret_eq hE
  refine ⟨W, x, c :: cs, y0, y1, by simp, by simp [hlen], ?_⟩
  simpa using hc

theorem claimB_run {p : List Ev} (hp : commits p = []) {ht wd : ℕ} (W : Word) (x y y' : E) (ds : List E)
    (hds : ds.length = 42) :
    claim0B (p ++ ([Ev.commit ht wd W, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) =
      (fun pt ↦ eqPt ((ds.map e2OfE).take 21) pt, e2OfE y) ∧
    claim1B (p ++ ([Ev.commit ht wd W, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) =
      (fun pt ↦ eqPt ((ds.map e2OfE).drop 21) pt, e2OfE y') ∧
    HasOodB (p ++ ([Ev.commit ht wd W, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']))) := by
  set L := [Ev.commit ht wd W, Ev.read x] ++ (ds.map Ev.sample ++ [Ev.read y, Ev.read y']) with hL
  have hf : firstCommit (p ++ L) = p.length := by
    rw [firstCommit_pre _ hp]; rfl
  have hLl : L.length = 46 := by simp [hL, hds]
  have hd2 : L.drop 2 = ds.map Ev.sample ++ [Ev.read y, Ev.read y'] := by simp [hL]
  have hd23 : L.drop 23 = (ds.map Ev.sample).drop 21 ++ [Ev.read y, Ev.read y'] := by
    rw [show 23 = 2 + 21 from rfl, ← List.drop_drop, hd2, List.drop_append_of_le_length (by simp [hds])]
  have h44 : L[44]? = some (Ev.read y) := by
    rw [hL, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hds])]
    simp [hds]
  have h45 : L[45]? = some (Ev.read y') := by
    rw [hL, List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hds])]
    simp [hds]
  refine ⟨?_, ?_, ⟨by simp [hL, commits_app, hp, commits], by rw [hf, List.length_append, hLl]⟩⟩
  · unfold claim0B oodZB oodYB
    rw [hf, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, hd2,
      List.take_append_of_le_length (by simp [hds]), h44]
    simp [evVal, List.map_take, Function.comp_def]
  · unfold claim1B oodZB1 oodYB1
    rw [hf, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, hd23,
      List.take_append_of_le_length (by simp [hds]), List.take_of_length_le (by simp [hds]), h45]
    simp [evVal, List.map_drop, Function.comp_def]

/-- **T3a at shape B**: after a commit-free prefix, `commitB` pins, commits once and ties both OOD claims. -/
noncomputable def commitSpecB :
    Spec ProgB.commitB (fun h ↦ commits h = [])
      (fun c h ↦ IDBc.pinned h ∧ (commits h).length = 1 ∧ TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
  (commitCoreB.traceAnd (fun c h ↦ c.1 = claim0B h ∧ c.2 = claim1B h ∧ HasOodB h)
    (fun h₀ l c hp _ ha ↦ by
      obtain ⟨W, x, ds, y, y', rfl, hds, rfl⟩ := commitB_run ha
      obtain ⟨h1, h2, h3⟩ := claimB_run hp W x y y' ds hds
      exact ⟨h1.symm, h2.symm, h3⟩)).mono (fun _ h ↦ h)
    (fun c h hp ↦ by
      obtain ⟨⟨hl, z0, z1, y0, y1, hc, hg⟩, hc0, hc1, hood⟩ := hp
      have e0 : (claim0B h).1 = fun pt ↦ eqPt z0 pt := by rw [← hc0, hc]
      have e1 : (claim1B h).1 = fun pt ↦ eqPt z1 pt := by rw [← hc1, hc]
      refine ⟨⟨hood, fun q hq q' hq' ↦ ?_⟩, hl, fun q hqb ↦ ?_⟩
      · by_contra hne
        have hb := ballDB_ballCB h
        have a0 : evalSB (claim0B h).1 q = (claim0B h).2 := hq.2.1
        have a0' : evalSB (claim0B h).1 q' = (claim0B h).2 := hq'.2.1
        have a1 : evalSB (claim1B h).1 q = (claim1B h).2 := hq.2.2
        have a1' : evalSB (claim1B h).1 q' = (claim1B h).2 := hq'.2.2
        rw [e0] at a0 a0'
        rw [e1] at a1 a1'
        rcases hg q (hb ▸ hq.1) q' (hb ▸ hq'.1) hne with h0 | h1
        · exact h0 (a0.trans a0'.symm)
        · exact h1 (a1.trans a1'.symm)
      · rw [hc0, hc1]
        exact ⟨fun hh ↦ ⟨hqb, hh.1, hh.2⟩, fun hh ↦ hh.2⟩) le_rfl le_rfl le_rfl

/-- Both claims of `commitB` are multiaffine on 21 variables (any `eqPt` weight). -/
theorem commitB_ma : RetAll (fun c : StackClaim6 × StackClaim6 ↦ c.1.Multiaffine 21 ∧ c.2.Multiaffine 21)
    ProgB.commitB := by
  rw [commitB_eq]
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y' ↦ ?_) _)
  exact ⟨eqClaim_multiaffine 21 _ y, eqClaim_multiaffine 21 _ y'⟩

end Lvm6.Subfield32.Deployed

end ScopeCombinedCommit

section ScopeSubfield32Spec
-- Shape B composed verifier program (`A3b`: `M_32 = 22`, zero `p_B`, `Phi_two` (`Ti0` + `Ti1`),
-- `W = h31` `E(13)`, 2 shared-`(f[4], g[8])` `Ring32` 32-slice claims).




set_option autoImplicit false

namespace Lvm6.Subfield32.SpecB
open Lvm6.ProgB Lvm6.V
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.Ring

noncomputable def restB (i : InstB) (ty : PhB.OutB → List StackClaim6) (c0 c1 : StackClaim6) :
    VerifierProgram Bool :=
  SPB.spongeBodyB >>= fun sp ↦ PhB.typedProgB i.Ti0 i.Ti1 i.pwA i.pwB i.acc >>= fun o ↦
    frobEndB sp o >>= fun fb ↦
    VerifierProgram.require (1 + (c0 :: c1 :: ty o).length ≤ P17B.J₀) >>= fun _ ↦
      ringPhaseB P17B fb (c0 :: c1 :: ty o) >>= fun cl ↦
        Lvm6.Subfield32.Deployed.whirPB cl

/-- **The composed shape-B program** of header bytes `x` (zero `p_B`: starts directly at `commitB`). -/
noncomputable def progB (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (x : List UInt8) :
    VerifierProgram Bool :=
  commitB >>= fun c ↦ restB (iB (hdrView P17B x)) (tyC (hdrView P17B x)) c.1 c.2

/-- **The decision of `progB`** on the driver's transcript (newest first). -/
noncomputable def FBspec (iB : Hdr → InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (π : ByteArray)
    (acc : List V.NV) : Bool :=
  V.replay (progB iB tyC ((Lvm.Replay.bl π).take (V.hdrLen (toVB P17B)))) (acc.map (V.NV.val π)).reverse

end Lvm6.Subfield32.SpecB

end ScopeSubfield32Spec

section ScopeSubfield32Badge




set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)

@[inline] def kOfNat (n : ℕ) : FK := ⟨(Lvm6.Subfield32.encode n).toUInt64⟩

@[inline] def eF (n : ℕ) : FK := kOfNat (2 ^ n)

def rootsUpTo : ℕ → List FK
  | 0 => []
  | n + 1 => rootsUpTo n ++ [(vanL (rootsUpTo n) (eF n)).getD n 0]

def rootsN : List FK := rootsUpTo 20

def invRootsN : List FK := rootsN.map (·⁻¹)

def nwFH (a : FK) : List FK := List.zipWith fkMulB (vanL rootsN a) invRootsN

def valAtFB (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowFB (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

@[inline] def laneF64 (z : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o => if z then FE2.ofK (rowWordF π r o (63 - s))
      else ⟨rowWordF π r o (2 * s), rowWordF π r o (2 * s + 1)⟩

def valsMidFB (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFB κ ℓ rs hi (posNF h c qv k) (laneF64 z π r r.os[(k : ℕ)]?)

def glueFB (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

end Lvm6.Subfield32.Fast

end ScopeSubfield32Badge
end BroadPackedBundle0268

section BroadLvm6VBRing
-- Direct-Frobenius end phase (`frobEndB`, `subTB.bus = [.G 2, .E 31]`) and T4' at Step-16 `1-SP`
-- (`T0-3L-S6D4-Mid`: `M_32 = 21`, `h = 12`, `SP-NO-SEG0`, single merged `FrobBundle32`, `4×8` `frobCombine`,
-- 13 draws = `B, G(0), D(12)`, threshold `batchT`), sound on `Subfield32.low`-valued stacks.




set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset Polynomial
open Lvm6.Ring Lvm6.Tower32
open scoped ENNReal

/-! ## Multiaffinity, schedule, and soundness of `frobEndB` (`subTB.bus = [.G 2, .E 31]`) -/

theorem isMA_spFrobWtB (slotOff : ℕ) (claim : KClaim E2) (k : Fin 32) : IsMA 21 (KBB.spFrobWtB slotOff 12 claim k) := by
  unfold KBB.spFrobWtB
  exact isMA_finsetSum _ _ fun _ _ ↦ isMA_finsetSum _ _ fun _ _ ↦
    isMA_finsetSum _ _ fun _ _ ↦ isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem frobBundleOf_ma (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) (μ : E2) (ts : List E2) :
    (ProgB.frobBundleOf sp o μ ts).Multiaffine 21 := by
  intro k
  refine (multiaffine_iff_mle 21 _).mp (IsMA.multiaffine ?_)
  exact ((SPB.isMA_spFrobWtB_bot sp.1 k).add ((isMA_spFrobWtB 0 sp.2 k).smul _)).add
    ((PhB.isMA_wFrobWtB o k).smul _)

private theorem frobEndB_ma_n (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) (n : ℕ) :
    RetAll (fun fb : FrobBundle32 ↦ fb.Multiaffine 21)
      (e2Sample 2 >>= fun μ ↦ e2Reads n >>= fun ts ↦ pure (ProgB.frobBundleOf sp o μ ts)) :=
  RetAll.bind (RetAll.of_forall (fun μ ↦
    RetAll.bind (RetAll.of_forall (fun ts ↦ frobBundleOf_ma sp o μ ts) (e2Reads n))) (e2Sample 2))

theorem frobEndB_ma (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) :
    RetAll (fun fb : FrobBundle32 ↦ fb.Multiaffine 21) (ProgB.frobEndB sp o) :=
  frobEndB_ma_n sp o 31

private theorem e2_add_self (a : E2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- Summing Frobenius conjugates of `frobBundleOf` recovers
`spBotTrue + μ * spTopTrue + (μ * μ) * wTrue = sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval`. -/
theorem frobBundleOf_holds_imp (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : PhB.OutB) (hry : o.ry.length = Lvm.Typed.yVars) (μ : E2) (ts : List E2)
    (q32 : Stack) (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low)
    (hfb : (ProgB.frobBundleOf sp o μ ts).Holds 21 q32) :
    KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 q32))) 4) 12 sp.1.point sp.1.weights +
      μ * KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 q32)) (SPB.yOfB (unpackStack32 q32))) 12 sp.2.point sp.2.weights +
      (μ * μ) * PhB.wBitTrue q32 o.ry o.c0 o.c1 =
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval := by
  have hsumK : ∀ k : Fin 32,
      frobE2 k.1 (∑ idx : Fin (2 ^ 21), SPB.spFrobWtB_bot sp.1 k (boolPt 21 idx) * ofK2 (q32 idx)) +
      μ * frobE2 k.1 (∑ idx : Fin (2 ^ 21), KBB.spFrobWtB 0 12 sp.2 k (boolPt 21 idx) * ofK2 (q32 idx)) +
      (μ * μ) * frobE2 k.1 (∑ idx : Fin (2 ^ 21), PhB.wFrobWtB o k (boolPt 21 idx) * ofK2 (q32 idx)) =
      frobE2 k.1 ((ProgB.frobBundleOf sp o μ ts).claims k).2 := by
    intro k
    have hk := hfb k
    unfold StackClaim6.Holds ProgB.frobBundleOf at hk
    dsimp only at hk
    have hsplit : ∑ idx : Fin (2 ^ 21),
        (SPB.spFrobWtB_bot sp.1 k (boolPt 21 idx) + invFrobE2 k.1 μ * KBB.spFrobWtB 0 12 sp.2 k (boolPt 21 idx) +
          invFrobE2 k.1 (μ * μ) * PhB.wFrobWtB o k (boolPt 21 idx)) *
          algebraMap K E2 (q32 idx) =
        (∑ idx : Fin (2 ^ 21), SPB.spFrobWtB_bot sp.1 k (boolPt 21 idx) * ofK2 (q32 idx)) +
        invFrobE2 k.1 μ * (∑ idx : Fin (2 ^ 21), KBB.spFrobWtB 0 12 sp.2 k (boolPt 21 idx) * ofK2 (q32 idx)) +
        invFrobE2 k.1 (μ * μ) * (∑ idx : Fin (2 ^ 21), PhB.wFrobWtB o k (boolPt 21 idx) * ofK2 (q32 idx)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ by unfold ofK2; ring
    rw [hsplit] at hk
    have hfk := congrArg (frobE2 k.1) hk
    rw [frobE2_add, frobE2_add, frobE2_mul, frobE2_mul, frobE2_invFrobE2, frobE2_invFrobE2] at hfk
    exact hfk
  have htot := Finset.sum_congr (s₁ := (univ : Finset (Fin 32))) rfl fun k _ ↦ hsumK k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    SPB.spFrobWtB_bot_sum q32 sp.1 hsp.1 hlow,
    SPB.spFrobWtB_top_sum q32 sp.2 hsp.2 hlow,
    PhB.wFrobWtB_sum o (by simp only [Lvm.Typed.yVars] at hry; omega) q32 hlow] at htot
  have hrhs : ∑ k : Fin 32, frobE2 k.1 ((ProgB.frobBundleOf sp o μ ts).claims k).2 =
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval := by
    rw [Fin.sum_univ_succ]
    simp only [ProgB.frobBundleOf, Fin.val_zero, ↓reduceIte, Fin.val_succ,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have h0 : ∀ x : E2, frobE2 0 x = x := fun x ↦ by simp [frobE2]
    rw [h0, add_assoc, e2_add_self, add_zero]
  rw [hrhs] at htot
  exact htot

section FrobSpecB

variable {β : Type} [Finite β] {C : List Ev → Set β}

private theorem frobMu_escape (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) (stk : β → Stack) (R : β → Prop)
    (q : β) (hq : ¬ ((KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
        sp.1.point sp.1.weights = sp.1.value ∧
      KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
        sp.2.point sp.2.weights = sp.2.value ∧
      PhB.wBitTrue (stk q) o.ry o.c0 o.c1 = o.wEval) ∧ R q)) :
    avgE (fun c ↦ indE (powOK 2 c ∧
      (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
          sp.1.point sp.1.weights +
        e2OfE c * KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
          sp.2.point sp.2.weights +
        (e2OfE c * e2OfE c) * PhB.wBitTrue (stk q) o.ry o.c0 o.c1 =
        sp.1.value + e2OfE c * sp.2.value + (e2OfE c * e2OfE c) * o.wEval ∧ R q))) ≤ errG 2 2 := by
  by_cases hR : R q
  · set a0 := KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
      sp.1.point sp.1.weights
    set a1 := KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
      sp.2.point sp.2.weights
    set a2 := PhB.wBitTrue (stk q) o.ry o.c0 o.c1
    have hne : ¬ (a0 = sp.1.value ∧ a1 = sp.2.value ∧ a2 = o.wEval) := fun h ↦ hq ⟨h, hR⟩
    let P : E2[X] := Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2
    let Q : E2[X] := Polynomial.C sp.1.value + Polynomial.C sp.2.value * Polynomial.X +
      Polynomial.C o.wEval * Polynomial.X ^ 2
    have hPQ : P ≠ Q := by
      intro heq
      apply hne
      have h0 : P.coeff 0 = Q.coeff 0 := congrArg (fun f : E2[X] ↦ f.coeff 0) heq
      have h1 : P.coeff 1 = Q.coeff 1 := congrArg (fun f : E2[X] ↦ f.coeff 1) heq
      have h2 : P.coeff 2 = Q.coeff 2 := congrArg (fun f : E2[X] ↦ f.coeff 2) heq
      simp only [P, Q, coeff_add, coeff_C_mul, coeff_C, coeff_X_zero, coeff_X_one, coeff_X_pow,
        mul_zero, mul_one, add_zero, zero_add,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
        ite_true, ite_false] at h0 h1 h2
      have hX2 : (Polynomial.X : E2[X]).coeff 2 = 0 := by rw [coeff_X]; simp
      simp only [hX2, mul_zero, add_zero, zero_add] at h2
      exact ⟨h0, h1, h2⟩
    have hPdeg : P.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_C]; omega
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X]; omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow])
    have hQdeg : Q.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_C]; omega
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X]; omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow])
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (sampleG_escape (g := 2) (by norm_num) hPQ hPdeg hQdeg)
    simp only [P, Q, eval_add, eval_mul, eval_pow, eval_C, eval_X, sq]
    have hEq : a0 + e2OfE c * a1 + (e2OfE c * e2OfE c) * a2 =
        sp.1.value + e2OfE c * sp.2.value + (e2OfE c * e2OfE c) * o.wEval := hc.2.1
    rw [mul_comm a1 (e2OfE c), mul_comm sp.2.value (e2OfE c),
      mul_comm a2 (e2OfE c * e2OfE c), mul_comm o.wEval (e2OfE c * e2OfE c)]
    exact hEq
  · have hz : ∀ c, indE (powOK 2 c ∧
      (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
          sp.1.point sp.1.weights +
        e2OfE c * KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
          sp.2.point sp.2.weights +
        (e2OfE c * e2OfE c) * PhB.wBitTrue (stk q) o.ry o.c0 o.c1 =
        sp.1.value + e2OfE c * sp.2.value + (e2OfE c * e2OfE c) * o.wEval ∧ R q)) = 0 :=
      fun c ↦ by unfold indE; rw [ite_eq_right fun h ↦ absurd h.2.2 hR]
    simp only [hz, avgE, Finset.sum_const_zero, mul_zero, zero_le]

open Classical in
/-- **Direct-Frobenius end soundness on subsingleton candidates (`L₀ = 1`, `εS`)**:
from doom of `spBotTrue = sp.1.value ∧ spTopTrue = sp.2.value ∧ wBitTrue = o.wEval ∧ R`
to doom of `fb.Holds 21 q ∧ R` (`Subfield32.low`-valued candidates). -/
noncomputable def frobEndSpecB (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : PhB.OutB) (hry : o.ry.length = Lvm.Typed.yVars)
    (stk : β → Stack) (R : β → Prop)
    (hlow : ∀ q, R q → ∀ idx < 2 ^ 21, stk q idx ∈ Lvm6.Subfield32.low) :
    Spec (ProgB.frobEndB sp o)
      (Doomed C fun q ↦ (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
          sp.1.point sp.1.weights = sp.1.value ∧
        KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
          sp.2.point sp.2.weights = sp.2.value ∧
        PhB.wBitTrue (stk q) o.ry o.c0 o.c1 = o.wEval) ∧ R q)
      (fun fb h ↦ Doomed C (fun q ↦ fb.Holds 21 (stk q) ∧ R q) h) Lvm.ASM.εS 0 0 :=
  (doomE2SampleSpec (εmax := Lvm.ASM.εS) (T := 0) hst hcard (g := 2)
    (fun q ↦ (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
        sp.1.point sp.1.weights = sp.1.value ∧
      KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
        sp.2.point sp.2.weights = sp.2.value ∧
      PhB.wBitTrue (stk q) o.ry o.c0 o.c1 = o.wEval) ∧ R q)
    (fun μ q ↦ (KBB.claimSumB (KBB.statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (SPB.colOfB (unpackStack32 (stk q)))) 4) 12
        sp.1.point sp.1.weights +
      μ * KBB.claimSumB (KBB.topStateOf 12 (SPB.colOfB (unpackStack32 (stk q))) (SPB.yOfB (unpackStack32 (stk q)))) 12
        sp.2.point sp.2.weights +
      (μ * μ) * PhB.wBitTrue (stk q) o.ry o.c0 o.c1 =
      sp.1.value + μ * sp.2.value + (μ * μ) * o.wEval) ∧ R q)
    (errG 2 2) (frobMu_escape sp o stk R)
    (by simpa using errG_le_εS (c := 2) (g := 2) (by unfold grpEps epsS; norm_num))).bind' fun μ ↦
  (e2ReadsSpec (εmax := Lvm.ASM.εS) (T := 0) hst _ zero_le 30).bind' fun ts ↦
  (Spec.ret (Post := fun fb h ↦ Doomed C (fun q ↦ fb.Holds 21 (stk q) ∧ R q) h)
    (ProgB.frobBundleOf sp o μ ts)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hfb, hR⟩ ↦
      ⟨frobBundleOf_holds_imp sp hsp o hry μ ts (stk q) (hlow q hR) hfb, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end FrobSpecB

theorem busOpsB (L : List V.Lev) : opsOf L P17B.subT.bus =
    [.rd, .smp] ++ List.replicate 31 .rd := rfl

theorem frobEndB_follows (L : List V.Lev) (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) :
    Follows (ProgB.frobEndB sp o) (opsOf L P17B.subT.bus) := by
  rw [show P17B.subT.bus = [.G 2] ++ [.E 31] from rfl, opsOf_append]
  exact QK.FollowsQ.follows (Q := fun _ ↦ True)
    ((QK.fq_e2Sample L 2 2).bind fun _ _ ↦ (QK.fq_e2Reads L 31).bind_ret fun _ _ ↦ trivial)

theorem frobEndB_noCommit (sp : KClaim E2 × KClaim E2) (o : PhB.OutB) :
    Stmt.noCommit (ProgB.frobEndB sp o) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((frobEndB_follows (levsB P17B) sp o).noCommit fun ht w hm ↦ by
    rw [busOpsB] at hm; simp at hm) hr

/-! ## The count (`4×8` `frobCombine`, 13 draws) -/

section CountB

/-- §6.5's order at shape B: two commit claims, merged `frobCombine`, rest. -/
def placeRingBH1 (r : StackClaim6) (st : List StackClaim6) : List StackClaim6 :=
  st.take 2 ++ r :: st.drop 2

theorem claimOfBH_eq (fb : FrobBundle32) (st : List StackClaim6) (o : (List E2 × List E2) × E2) :
    ProgB.claimOfBH fb st o = batch o.2 (placeRingBH1 (frobCombine fb o.1.1 o.1.2) st) :=
  rfl

theorem mem_placeRingBH1 {r x : StackClaim6} {st : List StackClaim6} (hx : x ∈ placeRingBH1 r st) :
    x = r ∨ x ∈ st := by
  simp only [placeRingBH1, List.mem_append, List.mem_cons] at hx
  rcases hx with h | h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl h
  · exact Or.inr (List.mem_of_mem_drop h)

theorem placeRingBH1_mem {r x : StackClaim6} {st : List StackClaim6} (hx : x ∈ st) :
    x ∈ placeRingBH1 r st := by
  unfold placeRingBH1
  rw [← List.take_append_drop 2 st] at hx
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem r_mem_placeRingBH1 (r : StackClaim6) (st : List StackClaim6) : r ∈ placeRingBH1 r st :=
  List.mem_append_right _ List.mem_cons_self

theorem length_placeRingBH1 (r : StackClaim6) (st : List StackClaim6) :
    (placeRingBH1 r st).length = st.length + 1 := by
  unfold placeRingBH1
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-- Challenge space for `4×8` `frobCombine`: `f ∈ E2^4`, `g ∈ E2^8`. -/
abbrev X6_1 : Type := (Fin 4 → E2) × (Fin 8 → E2)

/-- Convert `(X6_1 × E2)` to `ProgB.ringOutB1`'s list form. -/
def outL1 (y : X6_1 × E2) : (List E2 × List E2) × E2 :=
  ((List.ofFn y.1.1, List.ofFn y.1.2), y.2)

/-- Project 13 `E` challenges to `X6_1 × E2`. -/
def outOf13 (f : Fin 13 → E) : X6_1 × E2 :=
  ((fun i ↦ e2OfE (f ⟨i, by omega⟩), fun j ↦ e2OfE (f ⟨4 + j, by omega⟩)), e2OfE (f 12))

theorem ringOutB1_ofFn (f : Fin 13 → E) : ProgB.ringOutB1 (List.ofFn f) = outL1 (outOf13 f) := by
  unfold ProgB.ringOutB1 outL1 outOf13
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
  · apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  · simp [List.getD_eq_getElem?_getD]

variable (M : ℕ)

/-- **The count behind `ringSpecBH`**: for any stack whose `FrobBundle32` or stack claims are false,
at most `(|st| + 2)·|E2|^12` challenge tuples out of `|E2|^13` make the batched claim true. -/
theorem card_badBH_le (fb : FrobBundle32) (st : List StackClaim6) (q : Stack)
    (h : ¬ (fb.Holds M q ∧ ∀ c ∈ st, c.Holds M q)) :
    (univ.filter fun y : X6_1 × E2 ↦ (ProgB.claimOfBH fb st (outL1 y)).Holds M q).card ≤
      (st.length + 2) * (2 ^ 128) ^ 12 := by
  classical
  let D : X6_1 → List E2 := fun x ↦
    (placeRingBH1 (frobCombine fb (List.ofFn x.1) (List.ofFn x.2)) st).map fun c ↦ sdef M c q
  have hDlen : ∀ x, (D x).length = st.length + 1 := fun x ↦ by simp [D, length_placeRingBH1]
  have hcard : (univ.filter fun y : X6_1 × E2 ↦ (ProgB.claimOfBH fb st (outL1 y)).Holds M q) =
      univ.filter fun y : X6_1 × E2 ↦ polyEvalF (D y.1) y.2 = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff_sdef, claimOfBH_eq, outL1,
      sdef_batch, D]
  rw [hcard, card_filter_prod_fst']
  have hE : Fintype.card E2 = 2 ^ 128 := card_E2
  have hx : ∀ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card ≤
      st.length + (if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) := by
    intro x
    split_ifs with h0
    · exact (Finset.card_le_univ _).trans (by rw [hE]; omega)
    · have hex : ∃ d ∈ D x, d ≠ 0 := by
        by_contra hall; push_neg at hall; exact h0 hall
      have := card_polyEvalF_zero_le _ hex
      rw [hDlen] at this
      omega
  have hZ : (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0).card ≤ 2 * (2 ^ 128) ^ 11 := by
    by_cases hst : ∀ c ∈ st, c.Holds M q
    · have hnfb : ¬ fb.Holds M q := fun hfb ↦ h ⟨hfb, hst⟩
      have hsub : (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0) ⊆ univ.filter fun x : X6_1 ↦
          sdef M (frobCombine fb (List.ofFn x.1) (List.ofFn x.2)) q = 0 := by
        intro x hx0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
        exact hx0 _ (List.mem_map_of_mem (r_mem_placeRingBH1 _ _))
      exact (Finset.card_le_card hsub).trans (card_frobCombineBad_le M fb q hnfb)
    · have : (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact hst fun c hc ↦ (holds_iff_sdef M c q).mpr
          (hall _ (List.mem_map_of_mem (placeRingBH1_mem hc)))
      rw [this, Finset.card_empty]; exact Nat.zero_le _
  have huniv : Fintype.card X6_1 = (2 ^ 128) ^ 12 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, hE, ← pow_add]
  calc ∑ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card
      ≤ ∑ x : X6_1, (st.length + if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) :=
        Finset.sum_le_sum fun x _ ↦ hx x
    _ = (2 ^ 128) ^ 12 * st.length +
          (univ.filter fun x : X6_1 ↦ ∀ d ∈ D x, d = 0).card * 2 ^ 128 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, huniv, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ 128) ^ 12 * st.length + 2 * (2 ^ 128) ^ 11 * 2 ^ 128 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hZ) _
    _ = (st.length + 2) * (2 ^ 128) ^ 12 := by ring

/-- **The batched claim's weight is multiaffine** when `fb` and the stacked claims' weights are. -/
theorem claimOfBH_mleV (fb : FrobBundle32) (st : List StackClaim6) (o : (List E2 × List E2) × E2)
    (hfb : fb.Multiaffine M) (hst : ∀ c ∈ st, Claim.Mle M c) :
    Claim.Mle M (ProgB.claimOfBH fb st o) := by
  rw [claimOfBH_eq]
  refine mle_batch M _ _ fun c hc ↦ ?_
  rcases mem_placeRingBH1 hc with rfl | hc'
  · exact frobCombine_mle M fb hfb _ _
  · exact hst c hc'

end CountB

/-- **The threshold group's count for 13 draws**: at most `T·(2^64)^12·|B|`. -/
theorem card_powOKT_outOf13_le {T : ℕ} (hT : T ≤ 2 ^ 64) (B : X6_1 × E2 → Prop) [DecidablePred B] :
    (univ.filter fun c : Fin 13 → E ↦ powOKT T (c 0) ∧ B (outOf13 c)).card ≤
      T * (2 ^ 64) ^ 12 * (univ.filter B).card := by
  classical
  let Ψ : (Fin 13 → E2) → X6_1 × E2 := fun y ↦
    ((fun i ↦ y ⟨i, by omega⟩, fun j ↦ y ⟨4 + j, by omega⟩), y 12)
  let Y := univ.filter fun y : Fin 13 → E2 ↦ B (Ψ y)
  let Ks := univ.filter fun k : Fin 13 → K ↦ kToNat (k 0) < T
  have h1 : (univ.filter fun c : Fin 13 → E ↦ powOKT T (c 0) ∧ B (outOf13 c)).card ≤
      (Y ×ˢ Ks).card := by
    refine Finset.card_le_card_of_injOn (fun c ↦ (fun i ↦ e2OfE (c i), fun i ↦ (c i).limb 2))
      (fun c hc ↦ ?_) (fun c _ c' _ he ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Y, Ks]
      exact ⟨hc.2, hc.1⟩
    · funext i
      have e1 := congrFun (congrArg Prod.fst he) i
      have e2 := congrFun (congrArg Prod.snd he) i
      exact eSplit.injective (Prod.ext e1 e2)
  have hY : Y.card ≤ (univ.filter B).card := by
    refine Finset.card_le_card_of_injOn Ψ (fun y hy ↦ ?_) (fun y _ y' _ he ↦ ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Y] at hy ⊢
      exact hy
    · have e1 := congrArg (fun p ↦ p.1.1) he
      have e2 := congrArg (fun p ↦ p.1.2) he
      have e3 := congrArg (fun p ↦ p.2) he
      simp only [Ψ] at e1 e2 e3
      funext t
      obtain ⟨k, hk⟩ := t
      rcases (show k < 4 ∨ (4 ≤ k ∧ k < 12) ∨ k = 12 by omega) with h | h | h
      · exact congrFun e1 ⟨k, h⟩
      · have := congrFun e2 ⟨k - 4, by omega⟩
        simp only at this
        rwa [show (⟨4 + (k - 4), by omega⟩ : Fin 13) = ⟨k, hk⟩ from Fin.ext (by simp; omega)] at this
      · subst h; exact e3
  have hK : Ks.card ≤ T * (2 ^ 64) ^ 12 := by
    refine (Finset.card_le_card_of_injOn (fun k ↦ (k 0, fun i : Fin 12 ↦ k i.succ))
      (t := (univ.filter fun x : K ↦ kToNat x < T) ×ˢ univ)
      (fun k hk ↦ ?_) (fun k _ k' _ he ↦ ?_)).trans ?_
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Ks] at hk
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Finset.coe_univ]
      exact ⟨hk, Set.mem_univ _⟩
    · funext t
      refine Fin.cases ?_ (fun i ↦ ?_) t
      · exact congrArg Prod.fst he
      · exact congrFun (congrArg Prod.snd he) i
    · rw [Finset.card_product, card_kToNat_ltT hT, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      simp only [BF64.card_bf64, le_refl]
  rw [Finset.card_product] at h1
  calc _ ≤ Y.card * Ks.card := h1
    _ ≤ (univ.filter B).card * (T * (2 ^ 64) ^ 12) := Nat.mul_le_mul hY hK
    _ = _ := by ring

/-- **The 13-draw threshold group's escape is at most `εIB`**:
`|E|^-13·L·T·(2^64)^12·n·(2^128)^12 = L·n·T·2^-192 ≤ εIB` when `L·n ≤ c` and `admitsT c T`. -/
theorem escape_arith13T_le (L n T c : ℕ) (hc : L * n ≤ c) (h : Params17BS.admitsT c T = true) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 *
        ((L : ℝ≥0∞) * ((T * (2 ^ 64) ^ 12 * (n * (2 ^ 128) ^ 12) : ℕ) : ℝ≥0∞)) ≤ Params17BS.εIB_enn := by
  have key : ((2 : ℝ≥0∞) ^ 192)⁻¹ ^ 13 * ((2 ^ 64) ^ 12 * (2 ^ 128) ^ 12) = 2⁻¹ ^ 192 := by
    rw [ENNReal.inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      show 192 * 13 = (64 * 12 + 128 * 12) + 192 by norm_num, two_inv_pow_mul_two_pow']
  have e : (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 *
        ((L : ℝ≥0∞) * ((T * (2 ^ 64) ^ 12 * (n * (2 ^ 128) ^ 12) : ℕ) : ℝ≥0∞)) =
      ((L * n * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
    rw [card_E, ← key]
    push_cast
    ring
  have h2 := ENNReal.coe_le_coe.mpr (Params17BS.groupT_le_εI h)
  rw [e, ← Params17BS.εIB_coe]
  have h3 : ((L * n * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 ≤ ((c * T : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
    gcongr
  refine h3.trans (le_of_eq_of_le ?_ h2)
  push_cast
  rfl

section DslB

variable {β : Type}

/-- **§6.5 in doom shape** (`4×8` `frobCombine`, single merged `FrobBundle32`, 13 draws, threshold `batchT`). -/
theorem ringSpecBHv24 [Finite β] {C : List Ev → Set β} {L₀ : ℕ} (hst : Stable C)
    (hcard : ∀ h, (C h).ncard ≤ L₀) (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6)
    (hJ : 1 + st.length ≤ sh.J₀) (hL : L₀ ≤ sh.L₀)
    (hfb : fb.Multiaffine sh.M) (hma : ∀ c ∈ st, Claim.Mle sh.M c) (stk : β → Stack) (R : β → Prop) :
    Nonempty (Spec (ProgB.ringPhaseB sh fb st)
      (Doomed C fun q ↦ (fb.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q)
      (fun out h ↦ Claim.Mle sh.M out ∧ Doomed C (fun q ↦ out.Holds sh.M (stk q) ∧ R q) h)
      Params17BS.εIB_enn 0 0) := by
  classical
  let A : β → Prop := fun q ↦ (fb.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q
  let A' : StackClaim6 → β → Prop := fun out q ↦ out.Holds sh.M (stk q) ∧ R q
  let e : ℝ≥0∞ := (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ((L₀ : ℝ≥0∞) *
    ((Params17BS.batchT * (2 ^ 64) ^ 12 * ((st.length + 2) * (2 ^ 128) ^ 12) : ℕ) : ℝ≥0∞))
  refine ⟨(Spec.require (c := ProgB.ringOKB sh) (Post := fun _ h ↦ Doomed C A h ∧ ProgB.ringOKB sh)
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_⟩
  by_cases hok : ProgB.ringOKB sh
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hadm, hT⟩ := hok
  have hmle : ∀ o, Claim.Mle sh.M (ProgB.claimOfBH fb st o) := fun o ↦
    claimOfBH_mleV sh.M fb st o hfb hma
  have heI : e ≤ Params17BS.εIB_enn :=
    escape_arith13T_le L₀ (st.length + 2) Params17BS.batchT ((sh.J₀ + 1) * sh.L₀)
      (by rw [mul_comm]; exact Nat.mul_le_mul (by omega) hL) hadm
  have he1 : e < 1 := lt_of_le_of_lt heI Params17BS.εIB_lt_one
  have he : e + 0 ≤ Params17BS.εIB_enn := by rw [add_zero]; exact heI
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _
    unfold VerifierProgram.require
    split
    · exact NoMoves.ret ()
    · exact NoMoves.fail
  have hnm : NoMoves (ProgB.ringBodyB Params17BS.batchT fb st) :=
    (noMoves_sampleN 13).bind fun l ↦ (hreq _).bind fun _ ↦ NoMoves.ret _
  have hesc : ∀ h₀, Doomed C A h₀ → VerifierProgram.escRet
      (fun o h ↦ Claim.Mle sh.M o ∧ Doomed C (A' o) h) h₀ [] (ProgB.ringBodyB Params17BS.batchT fb st) ≤ e := by
    intro h₀ hpre
    have hfin : (C h₀).Finite := Set.toFinite _
    rw [escRet_doomed_stableP hst (Claim.Mle sh.M) A' h₀ _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ProgB.ringBodyB Params17BS.batchT fb st = (VerifierProgram.sampleChallenges 13).bind
        (fun cs ↦ (VerifierProgram.require (powOKT Params17BS.batchT (cs.headD 0))).bind fun _ ↦
          VerifierProgram.ret (ProgB.claimOfBH fb st (ProgB.ringOutB1 cs))) from rfl, retExp_bind]
    let G : List E → ℝ≥0∞ := fun l ↦ if powOKT Params17BS.batchT (l.headD 0) then
      (if Doomed C (A' (ProgB.claimOfBH fb st (ProgB.ringOutB1 l))) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) ↦ VerifierProgram.retExp (fun o (_ : List Ev) ↦
        @ite _ (Claim.Mle sh.M o ∧ Doomed C (A' o) h₀) (Classical.propDecidable _) (0 : ℝ≥0∞) 1)
          h []
          ((VerifierProgram.require (powOKT Params17BS.batchT (l.headD 0))).bind fun _ ↦
            VerifierProgram.ret (ProgB.claimOfBH fb st (ProgB.ringOutB1 l)))) = fun l _ ↦ G l := by
      funext l h
      simp only [G, VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 13 → E, G (List.ofFn f) ≤ ∑ q ∈ hfin.toFinset,
        (if powOKT Params17BS.batchT (f 0) ∧ A' (ProgB.claimOfBH fb st (outL1 (outOf13 f))) q then 1 else 0 :
          ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G, hhead, ringOutB1_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ (if powOKT Params17BS.batchT (f 0) ∧
          A' (ProgB.claimOfBH fb st (outL1 (outOf13 f))) q then 1 else 0 : ℝ≥0∞)) (fun _ _ ↦ zero_le)
            (hfin.mem_toFinset.2 hq))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ C h₀, (univ.filter fun f : Fin 13 → E ↦ powOKT Params17BS.batchT (f 0) ∧
        A' (ProgB.claimOfBH fb st (outL1 (outOf13 f))) q).card ≤
          Params17BS.batchT * (2 ^ 64) ^ 12 * ((st.length + 2) * (2 ^ 128) ^ 12) := by
      intro q hq
      refine (card_powOKT_outOf13_le hT (fun y ↦ A' (ProgB.claimOfBH fb st (outL1 y)) q)).trans
        (Nat.mul_le_mul_left _ ?_)
      by_cases hR : R q
      · refine (Finset.card_le_card fun y hy ↦ ?_).trans
          (card_badBH_le sh.M fb st (stk q) fun hsc ↦ hpre q hq ⟨hsc, hR⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
        exact hy.1
      · have : (univ.filter fun y : X6_1 × E2 ↦ A' (ProgB.claimOfBH fb st (outL1 y)) q) = ∅ := by
          ext y; simp [A', hR]
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ∑ f : Fin 13 → E, G (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ∑ f : Fin 13 → E, ∑ q ∈ hfin.toFinset,
            (if powOKT Params17BS.batchT (f 0) ∧ A' (ProgB.claimOfBH fb st (outL1 (outOf13 f))) q
              then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ∑ q ∈ hfin.toFinset,
            ((univ.filter fun f : Fin 13 → E ↦ powOKT Params17BS.batchT (f 0) ∧
              A' (ProgB.claimOfBH fb st (outL1 (outOf13 f))) q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ∑ _q ∈ hfin.toFinset,
            ((Params17BS.batchT * (2 ^ 64) ^ 12 * ((st.length + 2) * (2 ^ 128) ^ 12) : ℕ) :
              ℝ≥0∞) := by
          gcongr with q hq
          exact_mod_cast hone q (hfin.mem_toFinset.1 hq)
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 13 * ((L₀ : ℝ≥0∞) *
            ((Params17BS.batchT * (2 ^ 64) ^ 12 * ((st.length + 2) * (2 ^ 128) ^ 12) : ℕ) :
              ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast hcard h₀
      _ = e := rfl
  exact ((doomSep6 (εmax := Params17BS.εIB_enn) (T := 0) hst hcard A).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun _ ↦
    (doomRead hst A he).bind' fun _ ↦ Spec.ofNoMove hnm.noMove he1 hesc

end DslB

open Classical in
private theorem listSpec_ofB {α : Type} {p : VerifierProgram α} {L₀ : ℕ} {Pre' R' : Stack → Prop}
    {Post' : α → Stack → Prop} {Q : α → Prop}
    (H : ∀ {β : Type} [Finite β] (C : List Ev → Set β), Stable C → (∀ hh, (C hh).ncard ≤ L₀) →
      ∀ (stk : β → Stack),
        Nonempty (Spec p (Doomed C (fun q ↦ Pre' (stk q) ∧ R' (stk q)))
          (fun out hist ↦ Q out ∧ Doomed C (fun q ↦ Post' out (stk q) ∧ R' (stk q)) hist) Params17BS.εIB_enn 0 0))
    (C : List Ev → Set Stack) (G : List Ev → Prop) (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀)
    (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ L₀) :
    Nonempty (Spec p (fun h ↦ G h ∧ Doomed C (fun q ↦ Pre' q ∧ R' q) h)
      (fun out h ↦ Q out ∧ Doomed C (fun q ↦ Post' out q ∧ R' q) h)
      Params17BS.εIB_enn 0 0) := by
  let C' : List Ev → Set Stack := fun h₀ ↦ {q | G h₀ ∧ q ∈ C h₀}
  have hsub (h₀ : List Ev) : C' h₀ ⊆ C h₀ := fun _ hq ↦ hq.2
  have hfin' : ∀ h₀, (C' h₀).Finite := fun h₀ ↦ by
    by_cases hg : G h₀
    · exact (hfin h₀ hg).1.subset (hsub h₀)
    · exact Set.finite_empty.subset fun q hq ↦ hg hq.1
  have hcard : ∀ h₀ (hh : List Ev), (Set.univ : Set ↥(C' h₀)).ncard ≤ L₀ := fun h₀ _ ↦ by
    rw [Set.ncard_univ, Nat.card_coe_set_eq]
    by_cases hg : G h₀
    · exact (Set.ncard_le_ncard (hsub h₀) (hfin h₀ hg).1).trans (hfin h₀ hg).2
    · rw [show C' h₀ = ∅ from Set.eq_empty_of_forall_notMem fun q hq ↦ hg hq.1]; simp
  let S : ∀ h₀ : List Ev, Spec p
      (Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Pre' q.1 ∧ R' q.1))
      (fun out hist ↦ Q out ∧
        Doomed (fun _ ↦ (Set.univ : Set ↥(C' h₀))) (fun q ↦ Post' out q.1 ∧ R' q.1) hist) Params17BS.εIB_enn 0 0 :=
    fun h₀ ↦ (@H ↥(C' h₀) (hfin' h₀).to_subtype (fun _ ↦ Set.univ) (fun _ _ _ ↦ rfl) (hcard h₀)
      Subtype.val).some
  refine ⟨{
    D := fun h₀ l ↦ G h₀ ∧ (S h₀).D h₀ l
    V := fun h₀ l ↦ if G h₀ then (S h₀).V h₀ l else 1
    le_one := ?_, start_D := ?_, start_V := ?_, read := ?_, grind := ?_, commit := ?_,
    sample := ?_, query := ?_, moveEnd := ?_, retEnd := ?_, retDoom := ?_, post := ?_,
    bound := ?_ }⟩
  · intro h₀ l
    split_ifs
    · exact (S h₀).le_one h₀ l
    · exact le_rfl
  · intro h₀ hP; exact ⟨hP.1, (S h₀).start_D h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq⟩
  · intro h₀ hP; simp only [if_pos hP.1]; exact (S h₀).start_V h₀ fun q _ hq ↦ hP.2 q.1 q.2.2 hq
  · intro h₀ l k x hl ha hD; exact ⟨hD.1, (S h₀).read x hl ha hD.2⟩
  · intro h₀ l b k hl ha hD; exact ⟨hD.1, (S h₀).grind hl ha hD.2⟩
  · intro h₀ l ht w k word hl ha hw hD; exact ⟨hD.1, (S h₀).commit word hl ha hw hD.2⟩
  · intro h₀ l k hl ha
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).sample hl ha
    · simp only [if_neg hg]; rw [Finset.sum_const, Finset.card_univ, nsmul_one]
      exact le_of_eq (ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _))
  · intro h₀ l i ps k rows hl ha hans
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).query hl ha hans
    · simp only [if_neg hg, le_refl]
  · intro h₀ l q hl ha hm hD
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).moveEnd hl ha hm fun h ↦ hD ⟨hg, h⟩
    · simp only [if_neg hg, le_refl]
  · intro h₀ l a hl ha hD
    by_cases hg : G h₀
    · simp only [if_pos hg]; exact (S h₀).retEnd hl ha fun h ↦ hD ⟨hg, h⟩
    · simp only [if_neg hg, le_refl]
  · intro h₀ l a hl ha hD; simp only [if_pos hD.1]; exact (S h₀).retDoom hl ha hD.2
  · intro h₀ l a hl ha hD
    refine ⟨((S h₀).post hl ha hD.2).1, fun q hq hh ↦ ?_⟩
    rw [hG h₀ l hD.1] at hq
    exact ((S h₀).post hl ha hD.2).2 ⟨q, hD.1, hq⟩ (Set.mem_univ _) hh
  · intro h₀ l hl hne hm hD; simp only [if_pos hD.1]; exact (S h₀).bound hl hne hm hD.2

/-- **T4' at shape B (`4×8` `frobCombine`)**: transfers doom from the merged `FrobBundle32` and stack claims
to the batched claim for every `Subfield32.low`-valued stack in `C`. -/
theorem ringSpecBH (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6) (hJ : 1 + st.length ≤ sh.J₀)
    (hfb : fb.Multiaffine sh.M) (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Nonempty (Spec (ProgB.ringPhaseB sh fb st)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ (fb.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) ∧
        (∀ x : Fin (2 ^ sh.M), q x ∈ Lvm6.Subfield32.low)) h)
      (fun out h ↦ out.Multiaffine sh.M ∧ Doomed C (fun q ↦ out.Holds sh.M q ∧
        (∀ x : Fin (2 ^ sh.M), q x ∈ Lvm6.Subfield32.low)) h) Params17BS.εIB_enn 0 0) := by
  have hma' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc ↦ (multiaffine_iff_mle sh.M c).mp (hma c hc)
  obtain ⟨S⟩ := listSpec_ofB (L₀ := sh.L₀) (Q := Claim.Mle sh.M)
    (Pre' := fun q ↦ fb.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
    (R' := fun q ↦ ∀ x : Fin (2 ^ sh.M), q x ∈ Lvm6.Subfield32.low)
    (Post' := fun (out : StackClaim6) q ↦ out.Holds sh.M q) (fun {β} _ C' hst hcard stk ↦
      ringSpecBHv24 hst hcard sh fb st hJ le_rfl hfb hma' stk
        (fun q ↦ ∀ x : Fin (2 ^ sh.M), stk q x ∈ Lvm6.Subfield32.low)) C G hG hfin
  exact ⟨S.mono (fun _ h ↦ h) (fun out _ h ↦ ⟨(multiaffine_iff_mle sh.M out).mpr h.1, h.2⟩)
    le_rfl le_rfl le_rfl⟩

open Classical in
/-- **The ring phase at shape B without doom** (unconditional on `low`-valued candidates in `C`). -/
noncomputable def ringSpecBHU (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6) (hJ : 1 + st.length ≤ sh.J₀)
    (hfb : fb.Multiaffine sh.M) (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (ProgB.ringPhaseB sh fb st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h,
      (∀ x : Fin (2 ^ sh.M), q x ∈ Lvm6.Subfield32.low) → out.Holds sh.M q →
      fb.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) Params17BS.εIB_enn 0 0 :=
  (ringSpecBH sh fb st hJ hfb hma
    (fun h ↦ {q | q ∈ C h ∧ ¬ (fb.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub := Set.sep_subset (C h) fun q ↦ ¬ (fb.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
      exact ⟨(hcard h hg).1.subset hsub, (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
    (fun _ hg ↦ ⟨hg, fun _ hq hA ↦ hq.2 hA.1⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq hlow ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq, hn⟩ ⟨ho, hlow⟩⟩) le_rfl le_rfl le_rfl

theorem ringOpsL (sh : Shape) (L : List V.Lev) : opsOf L (ringPartB sh) =
    [] ++ ([.smp] ++ ([.rd] ++ (List.replicate 13 .smp ++ ([] ++ [])))) := by
  simp only [opsOf, ringPartB, V.Prims.walk, V.Prims.item, po_rep_draw]
  simp [PO, List.replicate_succ]

theorem ringPhaseB_follows (sh : Shape) (L : List V.Lev) (fb : FrobBundle32) (st : List StackClaim6) :
    Follows (ProgB.ringPhaseB sh fb st) (opsOf L (ringPartB sh)) := by
  rw [ringOpsL]
  exact Follows.bind' (follows_require _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_sampleChallenges 13) fun _ ↦
      Follows.bind' (follows_require _) fun _ ↦ rfl

theorem ringPhaseB_noCommit (sh : Shape) (fb : FrobBundle32) (st : List StackClaim6) :
    Stmt.noCommit (ProgB.ringPhaseB sh fb st) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((ringPhaseB_follows sh sh.levs fb st).noCommit fun ht w hm ↦ by
    rw [ringOpsL] at hm; simp [List.mem_replicate] at hm) hr

theorem retAll_require_bind {α : Type} {c : Prop} {inst : Decidable c} {f : Unit → VerifierProgram α} {Q : α → Prop}
    (h : c → RetAll Q (f ())) : RetAll Q (@VerifierProgram.require c inst >>= f) := by
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · rename_i hc
    exact h hc
  · trivial

end Lvm6
end BroadLvm6VBRing
