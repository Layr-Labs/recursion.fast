import Lvm6VTwBSp
import Lvm6VTwBClaims
import PackedBundle0237Part1
import PackedBundle0134Part2
import PackedBundle0185Part1
import PackedBundle0216
import PackedBundle0200
import PackedBundle0187Part1
import PackedBundle0202
import Lvm6PhBClaims
import PackedBundle0078
import PackedBundle0183Part1
import Lvm6VM2W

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
