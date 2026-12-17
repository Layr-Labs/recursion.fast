-- Shape B, spec side of §6.1, the Frobenius switch (`rf6`) and §6.5 (`M = 22`):
-- `commitB` (two OOD points of 22 coordinates), `bundleOf`, `frobClaim`, `frobRounds`, `frobEndB` (the bus:
-- `G(1)` for `μ`, six halvings `E(1) G(1)`), `claimOfBH`, `ringOKB`, `ringPhaseB` (the batch group alone), `InstB`.
-- The computable twins are in `Lvm6VTwBProg` / `Lvm6VTwBFrob`.
import Lvm6FrobSlot
import Lvm6FSGroupT
import Lvm6AsmRing
import Lvm6PhBSpecTyF

/-!
# Shape B §6.1, the Frobenius switch and §6.5 (`M = 22`, `rf6`)

Namespace `Lvm6.ProgB`:
* `commitB` (§6.1 on `levsB P17B`'s level 0: `CAP`, `B`, `G(0) D(43)`, `E(2)`: claims 0 and 1).
* `bundleOf c`: the 64-conjugate Frobenius bundle of a bit-linear claim (`FrobK.sliceB`); `frobClaim sp w μ rl`: the
  stack claim left by merging the sponge's bundle (pushed to the committed stack) and the planes' bundle by `μ` and
  halving six times with `(R_i, λ_i)`.
* `frobRounds n`, **`frobEndB sp w`** (the schedule's `bus`): `G(1)` (`μ`), then six times `E(1)` (`R_i`), `G(1)`
  (`λ_i`). No slice value is read: the two bit-linear claims go in as they are.
* **`frobEndSpecB`** / `frobEndDoomB`: seven single-draw groups of numerator 1 (`errG 1 1`) transfer doom from
  "the sponge's bit claim holds of the logical stack and the planes' holds of the stack" to "`frobClaim` holds".
* `claimOfBH`, `ringOKB`, **`ringPhaseB`** (§6.5: the batch group `G` at threshold `batchT`; its one draw is `λ₀`).
* `InstB` (`Ti`, `pwA`, `pwB`, `acc`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.ProgB

open RecursionFast LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm
open Lvm6.Ty (TInst6 phiVarsE gOps FollowsP fp_ret fp_e2Read fp_e2Sample opsOf_noLev)
open Lvm6.Ring Lvm6.FrobK
open Lvm.ASM (εS)
open scoped ENNReal

/-- **§6.1 at shape B with two OOD points** (`M = 22`): the level-0 commitment of `levsB P17B`
(`2^24` rows of 64 words), `B`, one group `G(0) D(43)` (grind 0: `z₀` first 22 draws, `z₀'` next 22),
`E(2)`; claim 0 is `q̃(z₀) = y₀`, claim 1 is `q̃(z₀') = y₀'`. -/
def commitB : VerifierProgram (StackClaim6 × StackClaim6) :=
  VerifierProgram.readCommitment ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd >>=
    fun _ ↦ e2Sep >>= fun _ ↦ grp6 (P17B.lvl 0).gOod (2 * P17B.M - 1) >>= fun z ↦
      e2Read >>= fun y ↦ e2Read >>= fun y' ↦
        pure ((fun pt ↦ eqPt (z.take P17B.M) pt, y), (fun pt ↦ eqPt (z.drop P17B.M) pt, y'))

/-! ## The Frobenius switch (`rf6`) -/

/-- **The Frobenius bundle of a bit-linear claim**: 64 conjugate weights `C_k = υ_k·eq(φ^k(pt), ·)` with
`υ_k = Σ_z τ_z·φ^k(om_z)`, and the claim's value. It holds of a stack iff the claim does (`bundleOf_holds`). -/
noncomputable def bundleOf (c : BitClaim) : FrobB := sliceB c.pt (fun z ↦ c.om.getD z 0) c.v

theorem bundleOf_holds (M : ℕ) (c : BitClaim) (q : Stack) : (bundleOf c).Holds M q ↔ c.Holds M q :=
  sliceB_holds_iff M c.pt _ c.v q

theorem bundleOf_ma (M : ℕ) (c : BitClaim) : (bundleOf c).MA M := sliceB_ma M _ _ _

/-- **The stack claim the Frobenius switch leaves**: the sponge's bundle on the committed stack (`FrobB.push`)
merged with the planes' bundle by `μ`, halved by the six `(R_i, λ_i)` of `rl`, read as a claim (size 1). -/
noncomputable def frobClaim (sp : SlotClaim) (w : BitClaim) (μ : E2) (rl : List (E2 × E2)) : StackClaim6 :=
  ((FrobB.merge μ (slotB sp).push (bundleOf w)).halves rl).claim

/-- **The switch's claim is multiaffine** on 22 variables. -/
theorem frobClaim_ma (sp : SlotClaim) (w : BitClaim) (μ : E2) (rl : List (E2 × E2)) : (frobClaim sp w μ rl).Multiaffine 22 :=
  FrobB.MA.claim (FrobB.MA.halves rl (FrobB.MA.merge (FrobB.MA.push (slotB_ma sp)) (bundleOf_ma 22 w) μ))

/-- `n` halving rounds: `E(1)` (the prover's `R_i`), `G(1)` (`λ_i`). -/
def frobRounds : ℕ → VerifierProgram (List (E2 × E2))
  | 0 => pure []
  | n + 1 => e2Read >>= fun R ↦ e2Sample gC1 >>= fun lam ↦ frobRounds n >>= fun rl ↦ pure ((R, lam) :: rl)

/-- **The Frobenius switch of shape B** (the schedule's `bus`, `rf6`): `G(1)` (`μ`, which merges the sponge's bit
claim `sp` and the planes' bit claim `w` into one bundle of 64 conjugate stack functionals), six halvings, and the
one stack claim they leave. -/
noncomputable def frobEndB (sp : SlotClaim) (w : BitClaim) : VerifierProgram StackClaim6 :=
  e2Sample gC1 >>= fun μ ↦ frobRounds 6 >>= fun rl ↦ pure (frobClaim sp w μ rl)

section Spec

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The halving rounds**: from doom of "the bundle `b` (size `2^n`) holds" to doom of "the halved bundle holds";
each `λ_i` escapes at `errG 1 1` per candidate (`FrobB.halve_escape`). -/
noncomputable def frobRoundsSpec (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) : (n : ℕ) → (b : FrobB) → b.n = 2 ^ n →
      Spec (frobRounds n) (Doomed C (fun q ↦ b.Holds 22 (stk q) ∧ R q))
        (fun rl h ↦ rl.length = n ∧ Doomed C (fun q ↦ (b.halves rl).Holds 22 (stk q) ∧ R q) h) εS 0 0
  | 0, b, _ =>
    (Spec.ret (Post := fun (rl : List (E2 × E2)) h ↦ rl.length = 0 ∧
        Doomed C (fun q ↦ (b.halves rl).Holds 22 (stk q) ∧ R q) h) []).mono
      (fun _ h ↦ ⟨rfl, h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, b, hn =>
    (e2ReadSpec (T := 0) hst (fun q ↦ b.Holds 22 (stk q) ∧ R q) zero_le).bind' fun Rv ↦
      (doomE2SampleSpec (εmax := εS) (T := 0) hst hcard (fun q ↦ b.Holds 22 (stk q) ∧ R q)
        (fun lam q ↦ (b.halve Rv lam).Holds 22 (stk q) ∧ R q) (errG gC1 1)
        (fun q hq ↦ esc_and (g := gC1) (A := b.Holds 22 (stk q)) (R := R q)
          (A' := fun lam ↦ (b.halve Rv lam).Holds 22 (stk q)) (e := errG gC1 1)
          (fun hb ↦ FrobB.halve_escape (by norm_num) 22 b
            (by rw [hn, pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]; exact Nat.mul_comm _ _)
            (stk q) Rv hb) hq) errG_c1).bind' fun lam ↦
        (frobRoundsSpec hst hcard stk R n (b.halve Rv lam)
          (by rw [FrobB.halve_n, hn, pow_succ, Nat.mul_div_cancel _ (by norm_num)])).bind' fun rl ↦
          (Spec.ret (Post := fun (rl' : List (E2 × E2)) h ↦ rl'.length = n + 1 ∧
              Doomed C (fun q ↦ (b.halves rl').Holds 22 (stk q) ∧ R q) h) ((Rv, lam) :: rl)).mono
            (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **The Frobenius switch transfers doom** (`rf6`): from "the sponge's bit claim holds of the logical stack
`Dup.dupS q` and the planes' bit claim holds of `q`" to "the switch's stack claim holds of `q`". Seven groups of one
draw, each `errG 1 1` per candidate: the merge (`FrobB.merge_escape`) and the six halvings. -/
noncomputable def frobEndSpecB (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) (sp : SlotClaim) (w : BitClaim) :
    Spec (frobEndB sp w)
      (Doomed C (fun q ↦ (sp.Holds 22 (Dup.dupS (stk q)) ∧ w.Holds 22 (stk q)) ∧ R q))
      (fun cl h ↦ Doomed C (fun q ↦ cl.Holds 22 (stk q) ∧ R q) h) εS 0 0 :=
  (doomE2SampleSpec (εmax := εS) (T := 0) hst hcard
      (fun q ↦ (sp.Holds 22 (Dup.dupS (stk q)) ∧ w.Holds 22 (stk q)) ∧ R q)
      (fun μ q ↦ (FrobB.merge μ (slotB sp).push (bundleOf w)).Holds 22 (stk q) ∧ R q) (errG gC1 1)
      (fun q hq ↦ esc_and (g := gC1) (A := sp.Holds 22 (Dup.dupS (stk q)) ∧ w.Holds 22 (stk q)) (R := R q)
        (A' := fun μ ↦ (FrobB.merge μ (slotB sp).push (bundleOf w)).Holds 22 (stk q)) (e := errG gC1 1)
        (fun hb ↦ FrobB.merge_escape (by norm_num) 22 (slotB sp).push (bundleOf w) rfl (stk q)
          (fun h ↦ hb ⟨(slotB_holds_iff sp _).mp ((FrobB.push_holds _ _).mp h.1),
            (bundleOf_holds 22 w _).mp h.2⟩)) hq) errG_c1).bind' fun μ ↦
    (frobRoundsSpec hst hcard stk R 6 (FrobB.merge μ (slotB sp).push (bundleOf w)) rfl).bind' fun rl ↦
      if hl : rl.length = 6 then
        (Spec.ret (Post := fun (cl : StackClaim6) h ↦ Doomed C (fun q ↦ cl.Holds 22 (stk q) ∧ R q) h)
            (frobClaim sp w μ rl)).mono
          (fun _ h ↦ Doomed.mono h.2 fun q ⟨hc, hR⟩ ↦
            ⟨(FrobB.holds_one (b := (FrobB.merge μ (slotB sp).push (bundleOf w)).halves rl)
              (by rw [FrobB.halves_n, hl]; show (64 : ℕ) / 2 ^ 6 = 1; norm_num) (stk q)).mpr hc, hR⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h ↦ hl h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Spec

/-- **The Frobenius switch's doom transfer** (WP S's `DoomSpec` form, on subsingleton candidate sets). -/
theorem frobEndDoomB (sp : SlotClaim) (w : BitClaim) :
    DoomSpec (frobEndB sp w) (fun q ↦ sp.Holds 22 (Dup.dupS q) ∧ w.Holds 22 q) (fun cl q ↦ cl.Holds 22 q) :=
  Lvm6.K.doomSpec_of fun _ hst hcard stk R ↦ ⟨frobEndSpecB hst hcard stk R sp w⟩

/-! ### The schedule and no commitment -/

/-- The Frobenius switch's operations: `G(1)`, six times `E(1) G(1)`. -/
def frobOpsB : List Op := gOps ++ (List.replicate 6 (.rd :: gOps)).flatten

theorem frobOpsB_eq0 : frobOpsB = opsOf [] subTB.bus := by decide +kernel

/-- **They are `subTB.bus`'s.** -/
theorem frobOpsB_eq (levs : List Lvm6.V.Lev) : frobOpsB = opsOf levs subTB.bus :=
  frobOpsB_eq0.trans (opsOf_noLev [] levs _ fun it hit ↦ PhB.subTB_noLev it (List.mem_append_right _ hit))

theorem fp_frobRounds : ∀ n, FollowsP (fun _ : List (E2 × E2) ↦ True) (frobRounds n)
    (List.replicate n (.rd :: gOps)).flatten
  | 0 => fp_ret (P := fun _ : List (E2 × E2) ↦ True) [] trivial
  | n + 1 => by
    unfold frobRounds
    exact FollowsP.bind_eq fp_e2Read (fun Rv _ ↦ FollowsP.bind_eq (fp_e2Sample gC1) (fun lam _ ↦
      FollowsP.bind_eq (fp_frobRounds n)
        (fun rl _ ↦ fp_ret (P := fun _ : List (E2 × E2) ↦ True) ((Rv, lam) :: rl) trivial) (List.append_nil _)) rfl)
      (by simp [List.replicate_succ])

theorem fp_frobEndB (sp : SlotClaim) (w : BitClaim) : FollowsP (fun _ : StackClaim6 ↦ True) (frobEndB sp w) frobOpsB := by
  unfold frobEndB frobOpsB
  exact FollowsP.bind_eq (fp_e2Sample gC1) (fun μ _ ↦ FollowsP.bind_eq (fp_frobRounds 6)
    (fun rl _ ↦ fp_ret (P := fun _ : StackClaim6 ↦ True) _ trivial) (List.append_nil _)) rfl

/-- **The Frobenius switch follows `subTB.bus`.** -/
theorem frobEndB_follows (sp : SlotClaim) (w : BitClaim) (levs : List Lvm6.V.Lev) :
    Follows (frobEndB sp w) (opsOf levs subTB.bus) := by
  rw [← frobOpsB_eq levs]
  exact (fp_frobEndB sp w).follows

theorem nc_frobRounds : ∀ n, (frobRounds n).NoCommit
  | 0 => trivial
  | n + 1 => by
    unfold frobRounds
    exact Lvm6.Ty.nc_bind Lvm6.Ty.nc_e2Read fun _ ↦ Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦
      Lvm6.Ty.nc_bind (nc_frobRounds n) fun _ ↦ trivial

theorem nc_frobEndB (sp : SlotClaim) (w : BitClaim) : (frobEndB sp w).NoCommit := by
  unfold frobEndB
  exact Lvm6.Ty.nc_bind (Lvm6.Ty.nc_e2Sample _) fun _ ↦ Lvm6.Ty.nc_bind (nc_frobRounds 6) fun _ ↦ trivial

/-- **The Frobenius switch commits nothing.** -/
theorem frobEndB_nc (sp : SlotClaim) (w : BitClaim) : Lvm6.Stmt.noCommit (frobEndB sp w) :=
  fun _ _ hl ↦ (nc_frobEndB sp w).reach_commits hl

/-- **The switch's output is multiaffine** on every return. -/
theorem frobEndB_ma (sp : SlotClaim) (w : BitClaim) : RetAll (fun cl : StackClaim6 ↦ cl.Multiaffine 22) (frobEndB sp w) := by
  unfold frobEndB
  refine RetAll.bind (RetAll.of_forall (fun μ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun rl ↦ ?_) _)
  exact frobClaim_ma sp w μ rl

/-! ## §6.5: the batch -/

/-- **The batched claim at shape B** (`rf6`): §6.1's two OOD claims, the Frobenius switch's claim at index 2, then
the rest; batched by `λ₀`. -/
def claimOfBH (fin : StackClaim6) (st : List StackClaim6) (lam0 : E2) : StackClaim6 :=
  batch lam0 (st.take 2 ++ fin :: st.drop 2)

/-- **§6.5's static conditions at shape B** (`rf6`, no ring map): the batch row `(J₀ − 1)·L₀` (a batch of `J₀` claims
is a polynomial of degree `J₀ − 1` in `λ₀`) admitted at `batchT` (`Params17BS.admitsT`), and `batchT ≤ 2^64`. -/
def ringOKB (sh : Shape) : Prop :=
  Params17BS.admitsT ((sh.J₀ - 1) * sh.L₀) Params17BS.batchT = true ∧ Params17BS.batchT ≤ 2 ^ 64

instance (sh : Shape) : Decidable (ringOKB sh) := by
  unfold ringOKB; infer_instance

/-- Controls: `ringOKB` holds at `P17B` (`J₀ = 6`); it fails at `J₀ = 7`. -/
theorem ringOKB_ctl : ringOKB P17B ∧ ¬ ringOKB { P17B with J₀ := 7 } :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, fun h ↦ absurd h.1 (by decide +kernel)⟩

/-- **§6.5 at shape B** (item list `G(0)`: the batch group at threshold `batchT`, its one draw `λ₀`), for the
Frobenius switch's claim `fin` and the stack claims `st`. -/
def ringPhaseB (sh : Shape) (fin : StackClaim6) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (ringOKB sh) >>= fun _ ↦
    grp6T Params17BS.batchT 0 >>= fun v ↦ pure (claimOfBH fin st (v.getD 0 0))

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
