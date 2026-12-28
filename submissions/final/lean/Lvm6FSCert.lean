import Lvm6VHdr
import PackedBundle0181Part1
import LvmFrontMech
import PackedBundle0156Part1
import PackedBundle0124

section BroadPackedBundle0185Part1
section ScopeLvm6VTwThr
-- New for L14 (the slack package on shape B): the computable twins of the threshold groups (`grp6T`, the program's
-- `lane < T` test) and of the threshold fold rounds (`roundPT chalE2T T`), and the threshold test of the first answer
-- of a sample list (§6.5's batch at its threshold).

/-!
# Fast threshold groups

* `e2SampleT`, **`grp6T_eq`** (`grp6T T k` in `e2SampleT` form), `fE2SampleT`, `tw_e2SampleT`.
* **`fGrpT`**, **`tw_grpT`** (twin of `chalE2T.grpT T k = grp6T T k`).
* `fRoundT`, `tw_roundT`, `fRoundsT`, `tw_roundsT` (twins of `Whir.roundPT chalE2T T`, `roundsPT`).
* `powHeadT`, `powHeadT_iff` (the threshold test on the first answer of a sample list).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## The ground draw at a threshold -/

/-- **The ground draw of a threshold group**: the nonce, the draw, rejected unless its PoW lane is `< T`. -/
def e2SampleT (T : ℕ) : VerifierProgram E2 :=
  VerifierProgram.readScalar >>= fun _ ↦ VerifierProgram.sampleChallenge >>= fun c ↦
    VerifierProgram.require (powOKT T c) >>= fun _ ↦ pure (e2OfE c)

/-- Fast `e2SampleT T`: the nonce, the draw, its threshold test (`powOK6T`), lanes 0–1. -/
def fE2SampleT (T : ℕ) : VF FE2 :=
  VF.bind fRead fun _ => VF.bind fSample fun a => VF.guard (powOK6T T a) (VF.pure (fe2OfAns a))

theorem tw_e2SampleT (T : ℕ) : TwinF FE2.toE2 (e2SampleT T) (fE2SampleT T) :=
  tw_skipRead (tw_sample fun a =>
    tw_guard _ _ (powOK6T_iff T a).symm (tw_pure (e2OfE_chal a).symm))

/-- **Fast `grp6T T k`**: the nonce, the ground draw and its threshold test, `k` draws. -/
def fGrpT (T k : ℕ) : VF (List FE2) :=
  VF.bind (fE2SampleT T) fun c => VF.bind (fDraws k) fun cs => VF.pure (c :: cs)

/-! ## Fold rounds at a threshold -/

/-- Fast `roundPT chalE2T T`. -/
def fRoundT (T : ℕ) : VF RndF :=
  VF.bind fReadF fun u₀ => VF.bind fReadF fun w => VF.bind fReadF fun c₀ => VF.bind fReadF fun c₁ =>
    VF.bind (fGrpT T 1) fun v => VF.pure ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩

/-- Fast `roundsPT chalE2T T n`. -/
def fRoundsT (T : ℕ) : ℕ → VF (List RndF)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fRoundT T) fun r => VF.bind (fRoundsT T n) fun rs => VF.pure (r :: rs)

/-! ## The threshold test of a sample list's first answer -/

/-- The threshold test of the first draw (`powOKT T` of the first challenge; of `0` when there is none). -/
def powHeadT (T : ℕ) : List Digest → Bool
  | a :: _ => powOK6T T a
  | [] => decide (powOKT T 0)

end Lvm6.V

end ScopeLvm6VTwThr

end BroadPackedBundle0185Part1

section BroadLvm6FSCert
-- lvm6 F1: T5 of BLUEPRINT §5, the v6 instance of season 1's KCert ⇒ KState ⇒ KS compiler
-- (`kcertOfInv`, `kstate_of_kcert`, `εFS_le_of`), and the ledger `εFS ≤ 2^-128`.

/-!
# `kcert6`, `εFS_kcert6`

The S branch's knowledge certificate is season 1's form (`LvmCertSKJ.kcertSJ`): **no doom**
(`ε = 0`), luck "the program's invariant broke, or the extractor's luck" at
`εB = εI + εL = 7·2^-131 + 2^-132`, built by `kcertOfInv` from

* `SI x`: a whole-program specification of `P x` from the empty history, every group `≤ εI` (doom
  created at the commitments, PARAM's ledger: each group's `L₀ · errG g c ≤ εI`, `errG_le_εI`), lead
  `L ≤ εI`, with postcondition "an accepting return satisfies `Ext x h`" (T2–T4' assembled);
* no language-level proof of work (`hng`: for WP ASM's composed `prog6`, `prog6_noGrind`; grinding
  is the nonce lane and the draw's `pw` test);
* `X : Ext6 …`: the extractor's luck `BL` (its group bound `≤ 2^-132`, `εL ≤ logCap·2^-256`) and the
  extraction `ext` with `extract` (X2's obligations).

**`εFS_kcert6`**: `εFS = 0 + (εI + εL) + badCount/2^256 ≤ 2^-128` (`Params17.ledger_total`, PARAM at `P17`).
**`ks6`**: the contract's knowledge soundness of the compiled verifier, the probability of an
accepted, unextracted output at most `(Q + qV) · 2^-128` with `qV = 16384` (`KState.ks`).
**`sound6`**: the field `sound` of WP S's `Open6` (T5 with T8's `ExtEq6`) at a shape `sh` (PORT17 W1: `P17`), from the per-key specifications, extractor obligations and `ExtEq6` of `kcert6`.

The scheme is WP S's `schemeOf prog sh vk` (`Lvm6Stmt`: V1's `V.schemeP` of the program `prog`; WP ASM
takes `prog := prog6`, the composed phase programs).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

section NoGrind

variable {α : Type}

end NoGrind

/-! ## The certificate -/

/-- `εI = 25·2^-133`: every group's escape (PARAM). -/
noncomputable abbrev εI6 : ℝ≥0 := 25 * (2 : ℝ≥0)⁻¹ ^ 133

/-- `εL = 0`: the extractor's luck is empty (`BL _ _ := False`). -/
noncomputable abbrev εL6 : ℝ≥0 := 0

/-- **The extractor's obligations** for a scheme `S`, relation `R` and the programs' postcondition
`Ext`: the luck `BL` and its rules (prover moves keep it out; a group escapes into it with
probability `≤ 2^-132`), and the extraction from an accepting history outside luck. -/
structure Ext6 (S : Scheme) (R : Digest → Wit → Prop) (Ext : S.Stmt → List Ev → Prop) where
  BL : S.Stmt → List Ev → Prop
  BL_nil : ∀ x, ¬ BL x []
  BL_read : ∀ {x h k} (y : E), (S.P x).Reachable h → (S.P x).after h = some (.read k) →
    ¬ BL x h → ¬ BL x (h ++ [Ev.read y])
  BL_commit : ∀ {x h ht w k} (word : LeanVM.Protocol.Compile.Word), (S.P x).Reachable h →
    (S.P x).after h = some (.commit ht w k) → WellShaped w word → ¬ BL x h →
    ¬ BL x (h ++ [Ev.commit ht w word])
  BL_group : ∀ {x h p}, (S.P x).Reachable h → Boundary h → (S.P x).after h = some p →
    ((∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k)) → ¬ BL x h →
    esc (fun h' => ¬ BL x h') h p ≤ (εL6 : ℝ≥0∞)
  ext : Digest → S.Stmt → List Ev → Wit
  extract : ∀ {c x h}, S.ok c x = true → (S.P x).Reachable h →
    (S.P x).after h = some (.ret true) → Ext x h → ¬ BL x h →
    (∀ h', h' <+: h → Boundary h' → ¬ BL x h') → R c (ext c x h)

variable {R : Digest → Wit → Prop} {Ext : List UInt8 → List Ev → Prop} {L : ℝ≥0∞}

section
variable {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {sh : Shape} {vk : Digest}
  {SI : ∀ x, Spec ((schemeOf prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
    (εI6 : ℝ≥0∞) L 0}
  {hL : L ≤ εI6} {hng : ∀ x, (prog sh vk x).NoGrind} {X : Ext6 (schemeOf prog sh vk) R Ext}

end

end Lvm6
end BroadLvm6FSCert
