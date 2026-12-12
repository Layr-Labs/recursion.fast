-- New for H6 (shape B), reworked for C12 H+: the typed phase of shape B composed (SPEC-B v1 §3.3–3.4 with the
-- Hotwire lookup): the zerocheck over Q2 = Q ⊕ Q, the lookup's link group and `S_com`, the wiring sumcheck with the
-- lookup's hot term, the three-claim fold (`accProgB`, y_B = h₁(1)), the derived access and the lookup's row side
-- (refv `verify_typed_b` then `hot::verify_rows`); no `S_flat` relayout (Idea 024: `S_flat` is a direct region
-- claim). Each copy's typed words are read through the P17 view of the B stack (`viewB t`), so the conclusions are
-- P17's objects per copy.
import Lvm6PhBTyCheck
import Lvm6Fold3
import Lvm6NodeBView

/-!
# The typed phase of shape B: `typedSpecInB`

Candidates are pairs `q : Column 23 × Column 18` at `LB = ⟨23, 18⟩` (the B stack is `q.1`). Copy `t`'s P17 pair is
`pOfB t q = toPair (viewB t (sOfB q))`; its typed words `zzB t q` are `Ti.zOf L6 (pw t) (pOfB t q)` with copy A's
public words `pwA` and copy B's `pwB (Φ_Q(p_B))` (the honest `y_B`).

* `typedProgB`: zero → `hotLinkB` (`τ, γ_h, γ₂`, `S_com`) → `wireSumQ2H` (start `wBatch_γ(v) + ρ·(S_com +
  γ₂·readPub τ)`) → `accProgB` (returns `y_B`) → `hotAccessB` (the access
  `(fin + wGE γ vs·(Σ rv + virt(y_B)))·den⁻¹`, `den ≠ 0` required) → `hotRowsB` (the pointer slice claim).
* **`TGoodB`**: both copies' wiring relations and `PtrB` (copy `t`'s read rows read copy `t`'s seeded cells).
* **`typedSpecInB`**: on a fixed candidate set, from doom of "`TGoodB`, `R`, and `acc_A` true" to doom of "the
  four region values (`S_flat`, `com`, `σ′`, `KS`, split by `t_y`), the read-sum and seed claims, the pointer slice
  claim hold, and `R`".

The doom chain runs on the strong relation `LookupRelB (sOfB q)` (`LookupRelB ⇒ PtrB`, `ptrB_of_lookupB`). The link
group turns it into the frame `RmB` at `[]` and a zero read-sum deficit; the wiring carries the frame to `r_y` and
ends at `wireGES + hotTerm`. The deferred step: with the matrix values true (the fold's `GoodB`), `den ≠ 0`, and the
four regions and the seed value true, the wiring's end claim holds when the access at `Φ_Q(p_B)` is the candidate's
(`wireEnd_of_access`); so the fold carries `M y h := den ≠ 0 → Doomed …` (`accSpecB`'s carried family) straight from
the wiring's doom, and off `GoodB` the fold's `¬GoodB` holds. The row side turns "access true and the mirror
deficits `0`" into the pointer slice claim.
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire gKappa gT wGE virtE regSumT zwE mleYE PhiQE phiVarsE matMleE
  mleZ_zOfE L6 toPair WiringRelE)
open Lvm6.Q2 (entsQ2 facQ2)
open Lvm6.PhBTab (PtrB LookupRelB RmB hotAcc mirrorDef rChunk selHi mGamma hotM hotW hotD hotChunk gHotL gHotA gHotR
  hotLinkB hotDen hotAccessB hotRowsB readPub readClaimB seedClaimB seedVal ptrB_of_cells hotLinkSpecB
  hotAccessSpecB hotRowsSpecB readClaim_rowSum holds_seedClaimB mGamma_eq)
open Lvm.M3 (Tab)
open Finset
open scoped ENNReal

/-- Shape B's layout `⟨23, 18⟩`: `C_main` = the B stack (`2^23` words), `C_rec` 18 variables. -/
abbrev LB : Lvm.M3.Lay := ⟨23, 18⟩

/-- The B stack of a candidate. -/
def sOfB (q : Column 23 × Column 18) : Lvm6.Stack := fun n ↦ q.1.values.getD n 0

/-- Copy `t`'s P17 pair (through `viewB t`). -/
def pOfB (t : ℕ) (q : Column 23 × Column 18) : Column 24 × Column 18 := toPair (NodeB.viewB t (sOfB q))

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)

/-- Copy `t`'s public words (copy B's at the honest `y_B = Φ_Q(p_B)`). -/
def pwOfB (pB : List E2) (t : ℕ) : ℕ → FK := if t = 0 then pwA else pwB (PhiQE Ti.Q Ti.lay pB)

/-- **Copy `t`'s typed words** on a candidate. -/
def zzB (pB : List E2) (q : Column 23 × Column 18) (t : ℕ) : ℕ → FK :=
  Ti.zOf L6 (pwOfB Ti pwA pwB pB t) (pOfB t q).1 (pOfB t q).2

/-- The copy weight `eq([t_y], t)`. -/
def cB (ty : E2) (t : ℕ) : E2 := eqAtF [ty] t

/-- The executable part of `z̃₂` with copy B's PUB at `y`. -/
def virtB (ry : List E2) (ty y : E2) : E2 := cB ty 0 * virtE Ti pwA ry + cB ty 1 * virtE Ti (pwB y) ry

/-- What the typed phase of shape B hands on: `r_y ‖ t_y` (22), the four region values, the lookup's stack claims,
the pointer slice claim. -/
structure OutB where
  /-- The wiring point `r_y ‖ t_y` (22 coordinates). -/
  ry2 : List E2
  /-- The four region values (`com`, `σ` flat, `σ′`, `KS`). -/
  rv : List E2
  /-- The lookup's stack claims `[read sum at (τ, γ_h) with value S_com, seed value at r_j with value m]`. -/
  cl : List Lvm6.StackClaim6
  /-- The pointer slice claim at `r_u ‖ bits(ptrBlk)` (12 + 11 coordinates). -/
  ptr : Lvm6.SliceClaim

/-- **The typed phase of shape B with the Hotwire lookup** (SPEC-B §3.3–3.4; byte order = refv `verify_typed_b` then
`hot::verify_rows`). `tabs` is not read. -/
noncomputable def typedProgB (_tabs : List Tab) (acc : List E2 × E2) (pB : List E2) : VerifierProgram OutB :=
  zeroProgQ2 >>= fun z ↦ hotLinkB >>= fun lk ↦
    wireSumQ2H z.2 (lk.2 + lk.1.getD (hotM + 1) 0 * readPub (lk.1.take hotM)) >>= fun w ↦
      Fold3.accProgB Ti.Q Ti.lay (facQ2 (z.1.getD xVars 0) (w.2.1.1.getD yVars 0)) acc.2 acc.1 pB
          (z.1.take xVars ++ w.2.1.1.take yVars) w.2.2.1 >>= fun yB ↦
        hotAccessB lk.1 w.1.2 w.2.1.2 (wGE w.1.1 w.2.2.1 * (sumF w.2.2.2.1 +
            virtB Ti pwA pwB (w.2.1.1.take yVars) (w.2.1.1.getD yVars 0) yB)) w.2.2.2.2 w.2.1.1 >>= fun access ↦
          hotRowsB (lk.1.take hotM) (w.2.1.1.take hotW) access >>= fun ptr ↦
            pure ⟨w.2.1.1, w.2.2.2.1, [readClaimB (lk.1.take hotM) (lk.1.getD hotM 0) lk.2,
              seedClaimB (w.2.1.1.take hotW) w.2.2.2.2], ptr⟩

/-! ## The relation and the conclusion -/

/-- **Shape B's typed relation** on a candidate: both copies' wiring relations and the pointer relation `PtrB`
(copy `t`'s read rows read copy `t`'s seeded cells). `tabs` and `hτL` are kept as parameters and not read. -/
def TGoodB (_tabs : List Tab) (_hτL : ∀ t ∈ _tabs, t.τ ≤ LB.μ) (pB : List E2) (q : Column 23 × Column 18) : Prop :=
  (∀ t < 2, WiringRelE Ti.Q Ti.lay (zzB Ti pwA pwB pB q t)) ∧ PtrB q

variable (tabs : List Tab) (hτL : ∀ t ∈ tabs, t.τ ≤ LB.μ) (acc : List E2 × E2) (pB : List E2)

/-- `acc_A` holds at `Φ_Q`. -/
def AccOkA : Prop := PhiQE Ti.Q Ti.lay acc.1 = acc.2

/-- The region sum of source `s`, split by the copy bit. -/
def regB (s : YSrc) (ry : List E2) (ty : E2) (q : Column 23 × Column 18) : E2 :=
  cB ty 0 * regSumT Ti (· == s) (zwE (zzB Ti pwA pwB pB q 0)) ry +
    cB ty 1 * regSumT Ti (· == s) (zwE (zzB Ti pwA pwB pB q 1)) ry

/-- The four region values are true (split by `t_y`). -/
def RegsB (ry : List E2) (ty : E2) (rv : List E2) (q : Column 23 × Column 18) : Prop :=
  rv.getD 0 0 = regB Ti pwA pwB pB .com ry ty q ∧ rv.getD 1 0 = regB Ti pwA pwB pB .sflat ry ty q ∧
    rv.getD 2 0 = regB Ti pwA pwB pB .sigma ry ty q ∧ rv.getD 3 0 = regB Ti pwA pwB pB .ks ry ty q

/-- **What the typed phase's output means** on a candidate: all four region values (`S_flat`, `com`, `σ′`, `KS`)
are true (split by `t_y`), the lookup's stack claims and the pointer slice claim hold on the B stack. -/
def OutTrueB (out : OutB) (q : Column 23 × Column 18) : Prop :=
  out.rv.getD 1 0 = regB Ti pwA pwB pB .sflat (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    out.rv.getD 0 0 = regB Ti pwA pwB pB .com (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    out.rv.getD 2 0 = regB Ti pwA pwB pB .sigma (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    out.rv.getD 3 0 = regB Ti pwA pwB pB .ks (out.ry2.take yVars) (out.ry2.getD yVars 0) q ∧
    (∀ c ∈ out.cl, Lvm6.StackClaim6.Holds 23 c (sOfB q)) ∧ out.ptr.Holds 23 (sOfB q)

/-- **The typed errors of shape B with the lookup** (P17's, then as (degree, grinding) pairs of `errG`: the link
group at `(13, 4)`, the row side's `α` at `(1, 1)` and its rounds at `(4, 3)`). -/
structure TErrsBH (L₀ : ℕ) (εmax T : ℝ≥0∞) : Prop where
  tau : (L₀ : ℝ≥0∞) * errG gTau 1 + 0 ≤ εmax
  zero : (L₀ : ℝ≥0∞) * errG gZero 2 + 0 ≤ εmax
  link : (L₀ : ℝ≥0∞) * errG gHotL (hotM + 1) + 0 ≤ εmax
  gamma : (L₀ : ℝ≥0∞) * errG gGamma 2 + 0 ≤ εmax
  wire : (L₀ : ℝ≥0∞) * errG gWire 2 + 0 ≤ εmax
  kappa : errG gKappa 1 ≤ εmax
  t : errG gT phiVarsE ≤ εmax
  alpha : (L₀ : ℝ≥0∞) * errG gHotA 1 + T ≤ εmax
  row : (L₀ : ℝ≥0∞) * errG gHotR 4 + T ≤ εmax

/-! ## The lookup on a candidate pair -/

/-- `C_main` of a candidate pair is its B stack (both read `0` past `2^23`). -/
theorem comCellG_sOfB (q : Column 23 × Column 18) (w : ℕ) :
    Lvm6.Mb.comCellG ⟨23, 18⟩ q.1 q.2 false w = sOfB q w := by
  simp [Lvm6.Mb.comCellG, sOfB, Vector.getD, Array.getD]

/-- **`LookupRelB ⇒ PtrB`** on a candidate pair. -/
theorem ptrB_of_lookupB (q : Column 23 × Column 18) (h : LookupRelB (sOfB q)) : PtrB q :=
  ptrB_of_cells (sOfB q) q (fun w _ ↦ comCellG_sOfB q w) h

/-- The first `12` coordinates of a wiring point hold its four chunks. -/
theorem rChunk_take (ry : List E2) {i : ℕ} (hi : i < hotD) : rChunk (ry.take hotW) i = rChunk ry i := by
  unfold rChunk
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by simp only [hotChunk, hotW, hotD] at hi ⊢; omega)]

/-- **The frame at a full wiring point** from its four mirror deficits. -/
theorem rmB_of_mirror {q : Lvm6.Stack} {τ ry : List E2} (hl : ry.length = yVars + 1)
    (h : ∀ i < hotD, mirrorDef q τ (rChunk ry i) i = 0) : RmB q τ ry := by
  intro rest hr i hi
  have : rest = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append, hl] at hr; omega)
  subst this
  simpa using h i hi

/-! ## Algebra -/

theorem sumF_four (rv : List E2) (h : rv.length = 4) :
    sumF rv = rv.getD 0 0 + rv.getD 1 0 + rv.getD 2 0 + rv.getD 3 0 := by
  match rv, h with
  | [a, b, c, d], _ => simp [sumF]

theorem split_take_getD (l : List E2) (n : ℕ) (h : l.length = n + 1) : l = l.take n ++ [l.getD n 0] := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  conv_lhs => rw [← List.take_append_drop n l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-- **The deferred check's value is the end claim's** when the matrix values and the region values are true. -/
theorem endValue_B (hTi : Ti.Ok) (γ : E2) (rx ry : List E2) (tx ty y : E2) (vs rv : List E2)
    (hry : ry.length = yVars) (hrv : rv.length = 4)
    (hV : ∀ o < 4, vs.getD o 0 = matMleES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])))
    (q : Column 23 × Column 18) (hR : RegsB Ti pwA pwB pB ry ty rv q) (hy : y = PhiQE Ti.Q Ti.lay pB) :
    wireGES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 (zwE (z2 (zzB Ti pwA pwB pB q))) γ (rx ++ [tx]) (ry ++ [ty]) =
      wGE γ vs * (sumF rv + virtB Ti pwA pwB ry ty y) := by
  rw [wireCheckQ2 Ti.Q Ti.lay hTi.1 _ γ rx ry vs tx ty hry hV]
  congr 1
  have e0 := mleZ_zOfE Ti L6 (pwOfB Ti pwA pwB pB 0) hTi (pOfB 0 q).1 (pOfB 0 q).2 hry
  have e1 := mleZ_zOfE Ti L6 (pwOfB Ti pwA pwB pB 1) hTi (pOfB 1 q).1 (pOfB 1 q).2 hry
  have p0 : pwOfB Ti pwA pwB pB 0 = pwA := if_pos rfl
  have p1 : pwOfB Ti pwA pwB pB 1 = pwB (PhiQE Ti.Q Ti.lay pB) := if_neg one_ne_zero
  obtain ⟨h0, h1, h2, h3⟩ := hR
  simp only [zzB] at e0 e1 h0 h1 h2 h3 ⊢
  rw [e0, e1, sumF_four rv hrv, h0, h1, h2, h3]
  unfold regB virtB cB
  simp only [zzB]
  rw [hy]
  conv_lhs => rw [p0, p1]
  conv_rhs => rw [p0, p1]
  ring

/-- **The derived access gives the wiring's end claim**: with the matrix values, the region values and the seed
value true and `den ≠ 0`, if the access `(fin + wGE γ vs·(Σ rv + virt(Φ_Q p_B)))·den⁻¹` is the candidate's
`acc_q(τ, r_j)`, the end value is `wireGES + hotTerm` at `(r_x, r_y)` (characteristic two). -/
theorem wireEnd_of_access (hTi : Ti.Ok) (z1 l ry2 vs rv : List E2) (γ ρ fin m : E2)
    (hz : z1.length = xVars2) (hry : ry2.length = yVars + 1) (hrv : rv.length = 4)
    (hV : ∀ o < 4, vs.getD o 0 = matMleES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 o
      (z1.take xVars ++ [z1.getD xVars 0] ++ (ry2.take yVars ++ [ry2.getD yVars 0])))
    (q : Column 23 × Column 18) (hR : RegsB Ti pwA pwB pB (ry2.take yVars) (ry2.getD yVars 0) rv q)
    (hseed : seedVal (sOfB q) (ry2.take hotW) = m) (hden : hotDen l ρ m ry2 ≠ 0)
    (ha : (fin + wGE γ vs * (sumF rv + virtB Ti pwA pwB (ry2.take yVars) (ry2.getD yVars 0)
      (PhiQE Ti.Q Ti.lay pB))) * (hotDen l ρ m ry2)⁻¹ = hotAcc (sOfB q) (l.take hotM) (ry2.take hotW)) :
    WireEndQ2H Ti.Q Ti.lay (zzB Ti pwA pwB pB) sOfB (l.take hotM) (l.getD hotM 0) (l.getD (hotM + 1) 0) γ ρ z1 ry2
      fin q := by
  have hryl : (ry2.take yVars).length = yVars := by rw [List.length_take, hry]; omega
  have hE := endValue_B Ti pwA pwB pB hTi γ (z1.take xVars) (ry2.take yVars) (z1.getD xVars 0)
    (ry2.getD yVars 0) _ vs rv hryl hrv hV q hR rfl
  rw [← split_take_getD z1 xVars hz, ← split_take_getD ry2 yVars hry] at hE
  have hd : hotDen l ρ m ry2 = ρ * selHi ry2 * mGamma (sOfB q) (l.getD hotM 0) (l.getD (hotM + 1) 0)
      (ry2.take hotW) := by
    rw [mGamma_eq, hseed, hotDen]
  have e := (eq_mul_inv_iff_mul_eq₀ hden).mp ha.symm
  rw [hd] at e
  unfold WireEndQ2H wireGH
  rw [hE, Lvm6.PhBTab.hotTerm]
  have h2 : (2 : E2) = 0 := CharTwo.two_eq_zero
  linear_combination -e - wGE γ vs * (sumF rv + virtB Ti pwA pwB (ry2.take yVars) (ry2.getD yVars 0)
    (PhiQE Ti.Q Ti.lay pB)) * h2

/-! ## The composed spec -/

section Spec

variable {L₀ : ℕ} {εmax T : ℝ≥0∞} (R : Column 23 × Column 18 → Prop)

theorem matMleES_of_goodB (hTi : Ti.Ok) (rx ry vs : List E2) (tx ty yA : E2) (a : List E2)
    (hrx : rx.length = xVars) (hry : ry.length = yVars)
    (hg : Fold3.GoodB Ti.Q Ti.lay (facQ2 tx ty) yA a (rx ++ ry) vs) :
    ∀ o < 4, vs.getD o 0 = matMleES (entsQ2 (Ty.entsE Ti.Q Ti.lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])) := by
  intro o ho
  have h0 := hg.2 o (by simp only [Ty.selBitsE]; omega)
  rw [Fold3.deltaB, sub_eq_zero] at h0
  rw [h0, matMleES_Q2 Ti.Q Ti.lay hTi.1 o rx ry tx ty hrx hry]

open Classical in
/-- **The typed phase of shape B on a fixed candidate set.** -/
noncomputable def typedSpecInB (S : Set (Column 23 × Column 18)) (hS : S.ncard ≤ L₀) (hfin : S.Finite)
    (hTi : Ti.Ok) (_hmaps : Ti.MapsFit L6) (hacc : acc.1.length = phiVarsE) (hpB : pB.length = phiVarsE)
    (hε : εmax < 1) (herr : TErrsBH L₀ εmax T) :
    Spec (typedProgB Ti pwA pwB tabs acc pB)
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        Doomed (fun _ ↦ S) (fun q ↦ TGoodB Ti pwA pwB tabs hτL pB q ∧ R q ∧ AccOkA Ti acc) h)
      (fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h) εmax 0 T := by
  have hst : Stable (fun _ : List Ev ↦ S) := fun _ _ _ ↦ rfl
  have hfin' : ∀ h : List Ev, ((fun _ : List Ev ↦ S) h).Finite := fun _ ↦ hfin
  have hcard : ∀ h : List Ev, ((fun _ : List Ev ↦ S) h).ncard ≤ L₀ := fun _ ↦ hS
  have hT : T ≤ εmax := le_add_self.trans herr.alpha
  unfold typedProgB
  -- the zerocheck, on the strong relation `LookupRelB`
  refine ((zeroSpecQ2 (C := fun _ ↦ S) (T := 0) Ti.Q Ti.lay (zzB Ti pwA pwB pB)
      (fun q ↦ LookupRelB (sOfB q) ∧ R q ∧ AccOkA Ti acc) hst hcard herr.tau herr.zero zero_le).mono
    (fun _ hp ↦ Doomed.mono hp.2 fun q hq ↦ ⟨⟨fun t ht ↦ wiringRel_of_zeroOnQ2 Ti.Q Ti.lay hTi.1 _ hq.1 t ht,
      ptrB_of_lookupB q hq.2.1⟩, hq.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun z ↦ ?_
  by_cases hz' : z.1.length = xVars2 ∧ z.2.length = 3
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hz' ⟨hp.1, hp.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  -- the link group
  refine ((hotLinkSpecB (C := fun _ ↦ S) (T := 0) hst hfin' hcard sOfB
      (fun q ↦ z.2 = vals3Q2 Ti.Q Ti.lay (zzB Ti pwA pwB pB q) z.1 ∧ R q ∧ AccOkA Ti acc) herr.link hε
      zero_le).mono (fun _ hp ↦ Doomed.mono hp.2.2 fun q hq ↦ ⟨hq.2.1, hq.1, hq.2.2⟩) (fun _ _ hp ↦ hp) le_rfl
    le_rfl le_rfl).bind' fun lk ↦ ?_
  by_cases hl' : lk.1.length = hotM + 2
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hl' hp.1) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  have hτl : (lk.1.take hotM).length = hotM := by rw [List.length_take, hl']; omega
  -- the wiring with the hot term; the read claim joins the carried predicate
  refine ((wireSumSpecQ2H (C := fun _ ↦ S) (T := 0) Ti.Q Ti.lay (zzB Ti pwA pwB pB) sOfB
      (fun q ↦ Lvm6.StackClaim6.Holds 23 (readClaimB (lk.1.take hotM) (lk.1.getD hotM 0) lk.2) (sOfB q) ∧ R q ∧
        AccOkA Ti acc) hst hfin' hcard hTi.1 (lk.1.take hotM) (lk.1.getD hotM 0) (lk.1.getD (hotM + 1) 0)
      (lk.2 + lk.1.getD (hotM + 1) 0 * readPub (lk.1.take hotM))
      (fun q hq ↦ readClaim_rowSum (sOfB q) hτl _ _ _ hq.1) herr.gamma herr.wire hε zero_le z.1 z.2).mono
    (fun _ hp ↦ ⟨hz'.1, hz'.2, Doomed.mono hp.2 fun q hq ↦ ⟨⟨hq.2.1, hq.2.2.1⟩, hq.1, hq.2.2.2.2⟩⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun w ↦ ?_
  by_cases hw' : w.2.1.1.length = yVars + 1 ∧ w.2.2.1.length = 4 ∧ w.2.2.2.1.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hw' ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun _ _ hp ↦ hp) le_rfl zero_le le_rfl
  -- the names of the deferred step
  set ry := w.2.1.1.take yVars with hry_def
  set ty := w.2.1.1.getD yVars 0 with hty_def
  set rx := z.1.take xVars with hrx_def
  set tx := z.1.getD xVars 0 with htx_def
  have hryl : ry.length = yVars := by rw [hry_def, List.length_take, hw'.1]; omega
  have hrxl : rx.length = xVars := by rw [hrx_def, List.length_take, hz'.1]; exact Nat.min_eq_left (Nat.le_succ _)
  let wireV : E2 → E2 := fun y ↦ wGE w.1.1 w.2.2.1 * (sumF w.2.2.2.1 + virtB Ti pwA pwB ry ty y)
  let den : E2 := hotDen lk.1 w.1.2 w.2.2.2.2 w.2.1.1
  let accV : E2 → E2 := fun y ↦ (w.2.1.2 + wireV y) * den⁻¹
  let Seed : Column 23 × Column 18 → Prop := fun q ↦
    Lvm6.StackClaim6.Holds 23 (seedClaimB (w.2.1.1.take hotW) w.2.2.2.2) (sOfB q)
  let Read : Column 23 × Column 18 → Prop := fun q ↦
    Lvm6.StackClaim6.Holds 23 (readClaimB (lk.1.take hotM) (lk.1.getD hotM 0) lk.2) (sOfB q)
  -- the fold, carrying `M y h := den ≠ 0 → doom of "the access at `y` is true"` from the wiring's doom
  let Rest : Column 23 × Column 18 → Prop := fun q ↦
    RegsB Ti pwA pwB pB ry ty w.2.2.2.1 q ∧ Seed q ∧ RmB (sOfB q) (lk.1.take hotM) w.2.1.1 ∧ Read q ∧ R q
  let P : E2 → List Ev → Prop := fun a h ↦
    Doomed (fun _ ↦ S) (fun q ↦ a = hotAcc (sOfB q) (lk.1.take hotM) (w.2.1.1.take hotW) ∧ Rest q) h
  let M : E2 → List Ev → Prop := fun y h ↦ den ≠ 0 → P (accV y) h
  have hM : ∀ y h₀ l, M y h₀ → M y (h₀ ++ l) := fun _ _ _ hm hc ↦ hm hc
  refine ((Fold3.accSpecB (Q := Ti.Q) (lay := Ti.lay) (F := facQ2 tx ty) (yA := acc.2) (a := acc.1) (pB := pB)
      (rxy := rx ++ ry) (vs := w.2.2.1) hacc hpB
      (by rw [List.length_append, hrxl, hryl]) hw'.2.1 M hM herr.kappa herr.t).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun yB ↦ ?_
  · by_cases hg : Fold3.GoodB Ti.Q Ti.lay (facQ2 tx ty) acc.2 acc.1 (rx ++ ry) w.2.2.1
    · exact .inr fun hden ↦ Doomed.mono hp.2.2.2 fun q hq ↦
        ⟨wireEnd_of_access Ti pwA pwB pB hTi z.1 lk.1 w.2.1.1 w.2.2.1 w.2.2.2.1 w.1.1 w.1.2 w.2.1.2 w.2.2.2.2
          hz'.1 hw'.1 hw'.2.2 (matMleES_of_goodB Ti hTi rx ry w.2.2.1 tx ty acc.2 acc.1 hrxl hryl hg) q hq.2.1
          ((holds_seedClaimB _ _ _).mp hq.2.2.1) hden hq.1,
        hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2, hg.1⟩
    · exact .inl hg
  -- the access
  refine ((hotAccessSpecB (T := 0) lk.1 w.1.2 w.2.1.2 (wireV yB) w.2.2.2.2 w.2.1.1 P).mono
    (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun a ↦ ?_
  -- the row side
  let R4 : Column 23 × Column 18 → Prop := fun q ↦ RegsB Ti pwA pwB pB ry ty w.2.2.2.1 q ∧ Seed q ∧ Read q ∧ R q
  refine ((hotRowsSpecB (C := fun _ ↦ S) (T := T) hst hfin' hcard sOfB R4 hτl (w.2.1.1.take hotW) a herr.alpha
      herr.row hε hT).mono (fun _ hp ↦ Doomed.mono hp.2.2 fun q hq ↦ ⟨hq.1.1, hq.2.1, hq.2.2.1,
        rmB_of_mirror hw'.1 (fun i hi ↦ by rw [← rChunk_take _ hi]; exact hq.1.2 i hi), hq.2.2.2.1, hq.2.2.2.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun ptr ↦ ?_
  exact (Spec.ret (Post := fun out h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h)
      (⟨w.2.1.1, w.2.2.2.1, [readClaimB (lk.1.take hotM) (lk.1.getD hotM 0) lk.2,
        seedClaimB (w.2.1.1.take hotW) w.2.2.2.2], ptr⟩ : OutB)).mono
    (fun _ hp ↦ Doomed.mono hp fun q hq ↦ ⟨hq.1.2.2.2.2.2,
      ⟨hq.1.2.1, hq.1.1, hq.1.2.2.1, hq.1.2.2.2.1⟩,
      hq.1.2.2.2.2.1 _ (by simp), hq.1.2.2.2.2.1 _ (by simp), hq.2⟩)
    (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

/-- **The typed phase of shape B, generic in the candidate sets** (glued, as `typedSpecGE`). -/
noncomputable def typedSpecGB (C : List Ev → Set (Column 23 × Column 18)) (G : List Ev → Prop)
    (hTi : Ti.Ok) (hmaps : Ti.MapsFit L6) (hacc : acc.1.length = phiVarsE) (hpB : pB.length = phiVarsE)
    (hCG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hf : ∀ h, (C h).Finite) (hc : ∀ h, (C h).ncard ≤ L₀)
    (hε : εmax < 1) (herr : TErrsBH L₀ εmax T) :
    Spec (typedProgB Ti pwA pwB tabs acc pB)
      (fun h ↦ G h ∧ (∃ W, firstWord h = some W) ∧
        Doomed C (fun q ↦ TGoodB Ti pwA pwB tabs hτL pB q ∧ R q ∧ AccOkA Ti acc) h)
      (fun out h ↦ Doomed C (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h) εmax 0 T :=
  (Lvm.M3.Spec.glue (ι := {S : Set (Column 23 × Column 18) // S.Finite ∧ S.ncard ≤ L₀})
      (fun h ↦ ⟨C h, hf h, hc h⟩) G (fun h₀ l hG ↦ Subtype.ext (hCG h₀ l hG))
      fun S ↦ typedSpecInB Ti pwA pwB tabs hτL acc pB R S.1 S.2.2 S.2.1 hTi hmaps hacc hpB hε herr).mono
    (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
