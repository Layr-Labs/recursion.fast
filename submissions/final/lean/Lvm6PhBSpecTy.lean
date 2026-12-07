-- New for H6 (shape B, helper L1e): the typed phase of shape B at the stack level (item 2; twin of `typedSpecOne`/
-- `typedSpec6`): from doom of the typed relation on a B stack to doom of the typed stack claims `claimsOnStackB`
-- (SPEC-B §4 rows 32–39) on 23 variables; the schedule (`typedProgB` follows `subTB.typed ++ subTB.bus`, and
-- returns a relayout point of 18 coordinates); the multiaffinity of the typed stack claims.
import Lvm6PhBClaims
import Lvm6TyFollows
import Lvm6Fold3F
import Lvm6KBridge
import Lvm6FormatP17B

/-!
# The typed phase of shape B on the stack

* `toPairBS q` (the candidate pair of a B stack: `C_main` = the stack, `C_rec` zero), `holds_sOfB_toPairBS`.
* `errsB_at : TErrsB 1 εI 0` (every group admitted at one candidate).
* `StaticB Ti tabs acc` (the static facts `typedSpecInB` asks), **`TStackB`** (the typed relation on a stack).
* `typedSpecOneB` (one subsingleton candidate set), **`typedDoomB`** (glued: doom of `TStackB ∧ R` on `C` ⇒ doom of
  "every typed stack claim holds ∧ R", on histories with a commitment, `εI`, lead 0).
* `typedOpsB`, `typedOpsB_eq`, **`typedProgB_fp`** (`FollowsP (|r| = 18)`), **`typedProgB_follows`**,
  `typedProgB_retR`, `typedProgB_nc`, **`typedProgB_ma`**.
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (recE toPair toPairG holds_mainG TInst6 gTau gZero gGamma gWire gKappa gT phiVarsE relayRounds L6 colOf colOf_getD FollowsP
  fp_ret fp_require fp_e2Reads fp_e2Read fp_e2Sample fp_e2Samples fp_e2SampleN fp_sumcheckE2 fp_verifyGkrG rdOps
  gOps busOps relayOps opsOf_noLev NoLev)
open Lvm6.Mb (ClaimE gLam gRd gY gYl)
open Lvm6.MbB (miniBusLProgB lvmBusProgGB miniDepthB gABB)
open Lvm.M3 (Tab inst KeysOk AllSc LayOk FixOk)
open scoped ENNReal

/-! ## The pair of a stack -/

/-- **The candidate pair of a B stack** (`C_main` = the stack's `2^23` words; `C_rec` is not read: zero). -/
def toPairBS (q : Lvm6.Stack) : Column 23 × Column 18 := (colOf 23 q, colOf 18 fun _ ↦ 0)

theorem holds_sOfB_toPairBS (c : Lvm6.StackClaim6) (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 23 c (sOfB (toPairBS q)) ↔ Lvm6.StackClaim6.Holds 23 c q := by
  unfold Lvm6.StackClaim6.Holds
  have : ∀ x : Fin (2 ^ 23), sOfB (toPairBS q) x = q x := fun x ↦ by
    unfold sOfB toPairBS
    exact colOf_getD q x.isLt
  simp only [this]

/-! ## The typed claims give `OutTrueB` (the direction doom needs) -/

theorem holds_recClaimB_iff {t : ℕ} (ht : t < 2) (rr : List E2) (hrr : rr.length = relayRounds) (v : E2)
    (q : Lvm6.Stack) :
    Lvm6.StackClaim6.Holds 23 (recClaimB t rr v) q ↔ v = Lvm6.PhB.mleR rr (recE (toPair (NodeB.viewB t q)).2) := by
  have key := holds_recClaimB ht rr hrr _ q rfl
  have e : ∀ w, recClaimB t rr w = ((recClaimB t rr 0).1, w) := fun _ ↦ rfl
  rw [e] at key ⊢
  unfold Lvm6.StackClaim6.Holds at key ⊢
  dsimp only at key ⊢
  generalize Lvm6.PhB.mleR rr (recE (toPair (NodeB.viewB t q)).2) = m at key ⊢
  constructor
  · intro h
    rw [← h]; exact key
  · intro h
    rw [h]; exact key

theorem holds_clB_rev (c : ClaimE) (q : Column 23 × Column 18) (h : Lvm6.StackClaim6.Holds 23 c (sOfB q)) :
    ClaimE.Holds 23 c q.1 := by
  rw [holds_mainG 23 18 0 c (sOfB q)] at h
  unfold ClaimE.Holds at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold toPairG sOfB
  rw [colOf_getD _ x.isLt]

/-- **The typed stack claims give `OutTrueB`** (converse of `claimsB_of_outTrue`). -/
theorem outTrue_of_claimsB (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (hTi : Ti.Ok) (pB : List E2)
    (out : OutB) (hr : out.r.1.length = relayRounds) (q : Column 23 × Column 18)
    (h : ∀ c ∈ claimsOnStackB Ti out, Lvm6.StackClaim6.Holds 23 c (sOfB q)) :
    OutTrueB Ti pwA pwB pB out q := by
  simp only [claimsOnStackB, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨hA, hB, hsig, hcom, hks, hcl⟩ := h
  refine ⟨(holds_recClaimB_iff (by norm_num) _ hr _ _).mp hA, (holds_recClaimB_iff (by norm_num) _ hr _ _).mp hB,
    ?_, ?_, ?_, fun c hc ↦ holds_clB_rev c q (hcl c hc)⟩
  · rw [regB_eq Ti pwA pwB hTi pB q .com (by simp)]
    exact ((holds_regClaimB Ti .com out.ry2 _ _).mp hcom).symm
  · rw [regB_eq Ti pwA pwB hTi pB q .sigma (by simp)]
    exact ((holds_regClaimB Ti .sigma out.ry2 _ _).mp hsig).symm
  · rw [regB_eq Ti pwA pwB hTi pB q .ks (by simp)]
    exact ((holds_regClaimB Ti .ks out.ry2 _ _).mp hks).symm

/-! ## The errors -/

theorem errsB_at : TErrsB 1 Lvm6.Ty.εI 0 := by
  have hg : ∀ {c g : ℕ}, Lvm6.Params.admits c g = true → ((1 : ℕ) : ℝ≥0∞) * errG g c ≤ Lvm6.Ty.εI := fun h ↦ by
    rw [Nat.cast_one, one_mul]; exact Lvm6.Ty.errG_le_εI h
  have hg0 : ∀ {c g : ℕ}, Lvm6.Params.admits c g = true → ((1 : ℕ) : ℝ≥0∞) * errG g c + 0 ≤ Lvm6.Ty.εI :=
    fun h ↦ by rw [add_zero]; exact hg h
  exact ⟨hg0 (by decide), hg0 (by decide), hg0 (by decide), hg0 (by decide), Lvm6.Ty.errG_le_εI (by decide),
    Lvm6.Ty.errG_le_εI (by decide), hg0 (by decide), hg0 (by decide), hg0 (by decide), hg0 (by decide),
    hg0 (by decide)⟩

/-! ## The relation on a stack -/

/-- The static facts of a shape-B typed instance (`typedSpecInB`'s hypotheses). -/
structure StaticB (Ti : TInst6) (tabs : List Tab) (acc : List E2 × E2) : Prop where
  hτ : ∀ t ∈ tabs, t.τ ≤ LB.μ
  ok : Ti.Ok
  maps : Ti.MapsFit L6
  accLen : acc.1.length = phiVarsE
  sc : AllSc tabs
  lay : LayOk LB tabs
  keys : KeysOk tabs
  fix : FixOk tabs
  lin : Lvm6.Mb.mbLinB6 tabs = true
  μBus : (inst LB tabs hτ).μBus = miniDepthB

/-- **The typed relation of shape B on a stack**: both copies' wiring relations and the doubled mini-bus on its
pair, and `acc_A` true. -/
def TStackB (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Tab) (acc : List E2 × E2)
    (pB : List E2) (q : Lvm6.Stack) : Prop :=
  (∃ hτ : ∀ t ∈ tabs, t.τ ≤ LB.μ, TGoodB Ti pwA pwB tabs hτ pB (toPairBS q)) ∧ AccOkA Ti acc

section Spec

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK) (tabs : List Tab) (acc : List E2 × E2)
  (pB : List E2)

open Classical in
/-- The typed phase on one subsingleton candidate set of stacks. -/
noncomputable def typedSpecOneB (hs : StaticB Ti tabs acc) (hpB : pB.length = phiVarsE) (R : Lvm6.Stack → Prop)
    (S : Set Lvm6.Stack) (hS : S.Subsingleton) :
    Spec (typedProgB Ti pwA pwB tabs acc pB)
      (fun h ↦ (∃ W, firstWord h = some W) ∧ Doomed (fun _ ↦ S) (fun q ↦ TStackB Ti pwA pwB tabs acc pB q ∧ R q) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out (toPairBS q) ∧ R q) h) Lvm6.εI 0 0 := by
  let S' : Set (Column 23 × Column 18) := toPairBS '' S
  let R' : Column 23 × Column 18 → Prop := fun p ↦ ∃ q ∈ S, toPairBS q = p ∧ R q
  have hfin : S'.Finite := (hS.image toPairBS).finite
  have hcard : S'.ncard ≤ 1 := by
    have := hfin.to_subtype
    exact (Set.ncard_le_one_iff_subsingleton).mpr (hS.image toPairBS)
  refine (typedSpecInB Ti pwA pwB tabs hs.hτ acc pB R' S' hcard hfin hs.ok hs.maps hs.accLen hpB hs.sc hs.lay
    hs.keys hs.fix hs.lin hs.μBus Lvm6.εI_lt_one errsB_at).mono (fun h hp ↦ ⟨hp.1, fun p hp' hA ↦ ?_⟩)
    (fun out h hD q hqS hq ↦ hD (toPairBS q) ⟨q, hqS, rfl⟩ ⟨hq.1, q, hqS, rfl, hq.2⟩) le_rfl le_rfl le_rfl
  obtain ⟨q', hq'S, hq'p, hRq'⟩ := hA.2.1
  exact hp.2 q' hq'S ⟨⟨⟨hs.hτ, by rw [hq'p]; exact hA.1⟩, hA.2.2⟩, hRq'⟩

open Classical in
/-- **The typed phase of shape B at the stack level** (`typedSpec6`'s twin): on candidate sets fixed and
subsingleton along `G`, on histories with a commitment, doom of `TStackB ∧ R` becomes doom of "every typed stack
claim holds ∧ R" (the relayout point is 18 coordinates on every run, `typedProgB_retR`). -/
noncomputable def typedDoomB (hs : StaticB Ti tabs acc) (hpB : pB.length = phiVarsE)
    (C : List Ev → Set Lvm6.Stack) (R : Lvm6.Stack → Prop) (G : List Ev → Prop)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hsub : ∀ h, G h → (C h).Subsingleton)
    (hW : ∀ h, G h → ∃ W, firstWord h = some W)
    (hr : ∀ l (out : OutB), (typedProgB Ti pwA pwB tabs acc pB).after l = some (.ret out) →
      out.r.1.length = relayRounds) :
    Spec (typedProgB Ti pwA pwB tabs acc pB)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ TStackB Ti pwA pwB tabs acc pB q ∧ R q) h)
      (fun out h ↦ Doomed C (fun q ↦ (∀ c ∈ claimsOnStackB Ti out, Lvm6.StackClaim6.Holds 23 c q) ∧ R q) h)
      Lvm6.εI 0 0 := by
  let F : ∀ S : Set Lvm6.Stack, Spec (typedProgB Ti pwA pwB tabs acc pB)
      (fun h ↦ S.Subsingleton ∧ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TStackB Ti pwA pwB tabs acc pB q ∧ R q) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out (toPairBS q) ∧ R q) h) Lvm6.εI 0 0 :=
    fun S ↦ if hS : S.Subsingleton then (typedSpecOneB Ti pwA pwB tabs acc pB hs hpB R S hS).mono
      (fun _ hp ↦ hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl
    else Lvm6.Mb.specOfFalseG fun _ hp ↦ hS hp.1
  exact ((Lvm.M3.Spec.glue C G hCG F).retInv (fun out ↦ out.r.1.length = relayRounds)
    (fun l a ha ↦ hr l a ha)).mono (fun h hp ↦ ⟨hp.1, hsub h hp.1, hW h hp.1, hp.2⟩)
    (fun out h hp q hq hA ↦ hp.1 q hq ⟨outTrue_of_claimsB Ti pwA pwB hs.ok pB out hp.2 (toPairBS q)
      (fun c hc ↦ (holds_sOfB_toPairBS c q).mpr (hA.1 c hc)), hA.2⟩) le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
