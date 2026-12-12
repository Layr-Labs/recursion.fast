-- New for H6 (shape B, helper L3); C12 (H+, task S3): a composed shape-B program (SPEC-B v1 §2 rows 1–12: `p_B`,
-- §6.1 at `levsB P17B`, the sponge body, the typed phase with the one-hot lookup, §6.5 with two slice sets (the
-- sponge's at ring map 1, the lookup's pointer slices at ring map 0), §6.6 `whirPB`) and the computable twins of
-- §6.1 and §6.5.
import QuadraticClaim
import Lvm6VTwBSp
import Lvm6VTwBTy
import Lvm6VTwBW
import Lvm6VTwF
import Lvm6FormatP17B

/-!
# The composed shape-B program and its fast decision

Spec side (namespace `Lvm6.ProgB`; plain definitions, the phases are L1b's/L2's):
* `commitB` (§6.1 on `levsB P17B`'s level 0: `CAP`, `B`, `G(20) D(22)`, `E(1)`), `claimOfBH` (claim 0, the sponge
  ring claim at index 1 (ring map 1 of the 33 draws), the rest, the pointer ring claim last (ring map 0)),
  `ringBodyB`, `ringPhaseB` (A's static check `ringOK sh [s, p]`).
* `InstB` (the typed data a header determines: `Ti`, `pwA`, `pwB`, the mini-bus tables, `acc_A`); the typed phase's
  stack claims are a parameter `tyC : Hdr → OutB → List StackClaim6` (SPEC-B §4 rows 32–39, L1b's plan item B).
* **`progB iB tyC x`**: `E(43)` (p_B) → `commitB` → `spongeBodyB` → `typedProgB` → `J₀` check (the stacked claims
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

/-- **§6.1 at shape B**: the level-0 commitment of `levsB P17B` (`2^22` rows of 64 words), `B`, `G(20) D(22)`,
`E(1)`; claim 0 is `q̃(z₀) = y₀`. -/
def commitB : VerifierProgram StackClaim6 :=
  VerifierProgram.readCommitment ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd >>=
    fun _ ↦ e2Sep >>= fun _ ↦ grp6 (P17B.lvl 0).gOod (P17B.M - 1) >>= fun z ↦
      e2Read >>= fun y ↦ pure (fun pt ↦ eqPt z pt, y)

/-- Select an outer challenge from the two eight-dimensional ring maps. -/
def outerB {α : Type} [Zero α] (ptr sponge : List α) (i : Fin 16) : α :=
  if i.val < 8 then ptr.getD i.val 0 else sponge.getD (i.val - 8) 0

/-- Combine the OOD claim, two quadratic groups of ordinary claims and the ring claims. -/
def claimOfBH (s p : SliceClaim) (st : List StackClaim6)
    (o : ((List E2 × List E2) × (List E2 × List E2)) × E2) : StackClaim6 :=
  let st := QuadraticClaim.pack st o.2
  st.headD 0 + (∑ i : Fin 16, outerB o.1.1.1 o.1.2.1 i • st.getD (i.val + 1) 0) +
    ringOf p o.1.1.1 o.1.1.2 + ringOf s o.1.2.1 o.1.2.2

/-- Pinned L+17 charge and an upper bound on the number of claims addressed by the two maps. -/
def ringOKB (sh : Shape) (sl : List SliceClaim) : Prop :=
  Params.admits (sh.L₀ + 17) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
    (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 2 ∧ sh.J₀ ≤ 17

instance (sh : Shape) (sl : List SliceClaim) : Decidable (ringOKB sh sl) := by
  unfold ringOKB
  infer_instance

/-- The draws, the proof of work and the claim. -/
def ringBodyB (g : ℕ) (s p : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 33 >>= fun cs ↦
    VerifierProgram.require (powOK g (cs.headD 0)) >>= fun _ ↦ pure (claimOfBH s p st (ringOut6 cs))

/-- **§6.5 at shape B** (P17's item list `B, G(g_batch), D(32)` verbatim), the sponge's slices `s` and the
lookup's pointer slices `p`, A's static conditions on the two. -/
def ringPhaseB (sh : Shape) (s p : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOKB sh [s, p]) >>= fun _ ↦ e2Sep >>= fun _ ↦
    VerifierProgram.readScalar >>= fun _ ↦ ringBodyB sh.gRing s p st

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

/-- After `p_B` and claim 0: the sponge body, the typed phase, the `J₀` bound (the stacked claims and the two ring
claims), §6.5 over the sponge's slices and the pointer slices, §6.6. -/
noncomputable def restB (i : InstB) (ty : PhB.OutB → List StackClaim6) (pB : List E2) (c0 : StackClaim6) :
    VerifierProgram Bool :=
  SPB.spongeBodyB >>= fun s ↦ PhB.typedProgB i.Ti i.pwA (i.pwB pB) i.tabs i.acc pB >>= fun o ↦
    VerifierProgram.require (2 + (c0 :: (s.claims ++ ty o)).length ≤ P17B.J₀) >>= fun _ ↦
      ringPhaseB P17B s.slices o.ptr (c0 :: (s.claims ++ ty o)) >>= fun cl ↦ Whir.whirPB cl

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

/-- Word-field execution of the two quadratic claim groups. -/
def packQuadF (st : List FClaim) (z : FE2) : List FClaim :=
  let zero : FClaim := ⟨fun _ => 0, 0⟩
  let t := QuadraticClaim.orbitWeightF z
  let group (n : ℕ) : FClaim :=
    let u := st.getD n zero
    let v := st.getD (n+1) zero
    let w := st.getD (n+2) zero
    ⟨fun x => u.f x + z * v.f x + t * w.f x, u.v + z * v.v + t * w.v⟩
  st.headD zero :: group 1 :: group 4 :: st.drop 7

/-- Word-field implementation with the same point and value weights. -/
def uniformClaimsF (st : List FClaim) (ptr sponge : List FE2) (rp rs : FClaim) : FClaim :=
  let zero : FClaim := ⟨fun _ => 0, 0⟩
  let head := st.headD zero
  let ordinary := fun i : Fin 16 => st.getD (i.val + 1) zero
  let w := ProgB.outerB ptr sponge
  ⟨fun x => head.f x + (∑ i, w i * (ordinary i).f x) + rp.f x + rs.f x,
    head.v + (∑ i, w i * (ordinary i).v) + rp.v + rs.v⟩

def claimOfBHF (s p : SliceF) (st : List FClaim) (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) :
    FClaim :=
  uniformClaimsF (packQuadF st o.2) o.1.1.1 o.1.2.1 (ringOfF p o.1.1.1 o.1.1.2) (ringOfF s o.1.2.1 o.1.2.2)

private theorem map_getD_B {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

private theorem map_headD_B {α β : Type} (f : α → β) (l : List α) (d : α) :
    (l.map f).headD (f d) = f (l.headD d) := by cases l <;> rfl

theorem packQuadF_dec (st : List FClaim) (seed : FE2) :
    (packQuadF st seed).map FClaim.dec = QuadraticClaim.pack (st.map FClaim.dec) seed.toE2 := by
  let z : FClaim := ⟨fun _ => 0, 0⟩
  have hz : z.dec = 0 := by rfl
  unfold packQuadF QuadraticClaim.pack QuadraticClaim.atTriple QuadraticClaim.triple
  rw [← hz, map_headD_B]
  simp_rw [map_getD_B]
  simp only [List.map_cons, List.map_drop, List.cons.injEq, eq_self, true_and, and_true]
  refine ⟨rfl, ?_, ?_⟩ <;> apply Prod.ext
  all_goals
    first | funext x | skip
    simp only [FClaim.dec, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, FE2.toE2_add, FE2.fe2_mul_eq,
      QuadraticClaim.toE2_orbitWeight] <;> rfl

private theorem outerB_dec (x y : List FE2) (i : Fin 16) :
    FE2.toE2 (ProgB.outerB x y i) = ProgB.outerB (x.map FE2.toE2) (y.map FE2.toE2) i := by
  unfold ProgB.outerB
  split <;> exact (map_getD_B FE2.toE2 _ _ 0).symm

private theorem uniformClaimsF_dec (st : List FClaim) (p s : List FE2) (rp rs : FClaim) :
    (uniformClaimsF st p s rp rs).dec =
      (st.map FClaim.dec).headD 0 +
      (∑ i : Fin 16, ProgB.outerB (p.map FE2.toE2) (s.map FE2.toE2) i • (st.map FClaim.dec).getD (i.val + 1) 0) +
        rp.dec + rs.dec := by
  let z : FClaim := ⟨fun _ => 0, 0⟩
  have hz : z.dec = 0 := by rfl
  rw [← hz, map_headD_B]
  simp_rw [map_getD_B]
  apply Prod.ext
  · funext x
    simp only [uniformClaimsF, FClaim.dec, Prod.fst_add, Pi.add_apply, Finset.sum_apply,
      Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, ← coe_tE, map_add, map_sum, map_mul]
    simp only [coe_tE, outerB_dec, z]
  · simp only [uniformClaimsF, FClaim.dec, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
      ← coe_tE, map_add, map_sum, map_mul]
    simp only [coe_tE, outerB_dec, z]

theorem claimOfBHF_dec (s p : SliceF) (st : List FClaim) (as : List Digest) :
    (claimOfBHF s p st (ringOut6F as)).dec =
      ProgB.claimOfBH s.dec p.dec (st.map FClaim.dec) (ringOut6 (as.map chalOf)) := by
  simp only [claimOfBHF, ProgB.claimOfBH, uniformClaimsF_dec, packQuadF_dec, ringOfF_dec,
    ringOut6F, ringOut6, map_fe2OfAns, List.map_take, List.map_drop]
  rw [decAns]

/-- **Fast `ProgB.ringPhaseB sh`.** -/
def fRingPhaseB (sh : Lvm6.Shape) (s p : SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Lvm6.Params.admits (sh.L₀ + 17) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
      s.pt.length = sh.M ∧ p.pt.length = sh.M ∧ sh.J₀ ≤ 17)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHead sh.gRing as) (VF.pure (claimOfBHF s p st (ringOut6F as)))

theorem tw_ringPhaseB (sh : Lvm6.Shape) (s p : SliceF) (st : List FClaim) :
    TwinF FClaim.dec (ProgB.ringPhaseB sh s.dec p.dec (st.map FClaim.dec)) (fRingPhaseB sh s p st) := by
  unfold ProgB.ringPhaseB
  refine tw_guard _ _ ?_ ?_
  · simp only [ProgB.ringOKB, decide_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, SliceF.dec, List.length_map, List.length_cons, List.length_nil, true_and, and_assoc]
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_skipRead ?_
  unfold ProgB.ringBodyB
  refine tw_bindR (twin_samples 33) fun π as cs hcs tr => ?_
  subst hcs
  exact tw_guard _ _ (powHead_iff _ as) (tw_pure (claimOfBHF_dec s p st as)) π tr

end Lvm6.V
