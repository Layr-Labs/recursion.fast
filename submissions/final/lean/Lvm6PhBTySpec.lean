-- Shape B typed end (`M = 22`, zero Hotwire, zero mini-bus, zero relayout, direct `S_flat` region total):
-- the zerocheck and the wiring over Q2 ride the sponge's rounds (`rideQ2`); what is left is `v_W`, the 3-claim check
-- `accProgB`, the deferred wiring check and the single region total.
import Lvm6PhBTyCheck
import Lvm6Fold3
import Lvm6NodeBView

/-!
# The typed end of shape B (`typedEndSpecInB`, `M = 22`, zero Hotwire)

Candidates are pairs `q : Column 22 × Column 16` at `LB = ⟨22, 16⟩` (the B stack is `q.1`). Copy `t`'s P17 pair is
`pOfB t q = toPair (viewB t (sOfB q))`.

* `rideQ2`: the zerocheck and the wiring over `Q2` as riders of the sponge layers (`KBB.TyRide`).
* `typedEndB`: `v_W` → `accProgB` (returns `y_B`) → `require (fin = d · (rv0 + v_W + virt(y_B)))`.
* **`TGoodB`**: both copies' wiring relations (`∀ t < 2, WiringRelE …`).
* **`typedEndSpecInB`**: from doom of "the wiring's end claim, `R`, and `acc_A` true" to doom of "the region total
  holds and `R`".
-/

set_option autoImplicit false

namespace Lvm6.PhB

open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire gKappa wGE virtE regSumT zwE mleYE PhiQE phiVarsE matMleE
  mleZ_zOfE L6 toPair WiringRelE)
open Lvm6.Q2 (entsQ2 facQ2)
open Finset
open scoped ENNReal

/-- Shape B's layout `⟨22, 16⟩`: `C_main` = the B stack (`2^22` words), `C_rec` 16 variables. -/
abbrev LB : Lvm.M3.Lay := ⟨22, 16⟩

/-- The B stack of a candidate. -/
def sOfB (q : Column 22 × Column 16) : Lvm6.Stack := fun n ↦ q.1.values.getD n 0

/-- Copy `t`'s P17 pair (through `viewB t`). -/
def pOfB (t : ℕ) (q : Column 22 × Column 16) : Column 22 × Column 16 := toPair (NodeB.viewB t (sOfB q))

variable (Ti : TInst6) (pwA : ℕ → FK) (pwB : E2 → ℕ → FK)

/-- Copy `t`'s public words (copy B's at the honest `y_B = Φ_Q(p_B)`). -/
def pwOfB (pB : List E2) (t : ℕ) : ℕ → FK := if t = 0 then pwA else pwB (PhiQE Ti.Q Ti.lay pB)

/-- **Copy `t`'s typed words** on a candidate. -/
def zzB (pB : List E2) (q : Column 22 × Column 16) (t : ℕ) : ℕ → FK :=
  Ti.zOf L6 (pwOfB Ti pwA pwB pB t) (pOfB t q).1 (pOfB t q).2

/-- The copy weight `eq([t_y], t)`. -/
def cB (ty : E2) (t : ℕ) : E2 := eqAtF [ty] t

/-- The executable part of `z̃₂` with copy B's PUB at `y`. -/
def virtB (ry : List E2) (ty y : E2) : E2 := cB ty 0 * virtE Ti pwA ry + cB ty 1 * virtE Ti (pwB y) ry

/-- The additive `W = h42` bit-plane contribution to the wiring equation at `(r_y, t_y)`, from the 16 plane values
`ws j` at `r_y[0..16]` (plane `8·t + idx` is copy `t`'s half-slot `wHalfs[idx]`). -/
def wBitEval (ry : List E2) (ty : E2) (ws : ℕ → E2) : E2 :=
  ∑ t ∈ range 2, cB ty t * ∑ idx ∈ range 8, eqAtF (ry.drop 16) (NodeB.wHalfs.getD idx 0) * ws (8 * t + idx)

/-- What the typed phase of shape B hands on: `r_y ‖ t_y` (22), the algebraically recovered region total (`[rv0]`),
and the claimed `W = h42` plane contribution `v_W` (`E(1)`; `rf6`: a bit-linear claim of the Frobenius switch,
`PhB.wBitOf`). -/
structure OutB where
  /-- The wiring point `r_y ‖ t_y` (22 coordinates). -/
  ry2 : List E2
  /-- The algebraically recovered sum of the four non-`W` regions (`com`, `S_flat`, `σ′`, `KS`). -/
  rv : List E2
  /-- The claimed `W = h42` plane contribution to the wiring equation at `(r_y, t_y)`. -/
  vW : E2

theorem split_take_getD (l : List E2) (n : ℕ) (h : l.length = n + 1) : l = l.take n ++ [l.getD n 0] := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  conv_lhs => rw [← List.take_append_drop n l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-- **The typed riders of shape B** on candidates with word functions `zq`: the doubled relation table `deltaQ2`, the
doubled columns `vals3Q2`, and the wiring summand at the copy coordinate `t_x = r_x[20]` (`zComb`), on the first 20
coordinates of the zerocheck's point. -/
noncomputable def rideQ2 {β : Type} (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (zq : β → ℕ → ℕ → FK) :
    KBB.TyRide β xVars2 where
  δ q := deltaQ2 Q lay (zq q)
  G q := zeroGQ2 Q lay (zq q)
  V3 q := vals3Q2 Q lay (zq q)
  W q γ rx pt := wireGES (Ty.entsE Q lay) xVars (zComb (zq q) (rx.getD xVars 0)) γ (rx.take xVars) pt
  lenV _ _ := rfl
  polyG q pre post := polyLEF_zeroGQ2 Q lay (zq q) pre post
  cubeG q _ hu := zeroGQ2_bits Q lay (zq q) hu
  finG _ _ := rfl
  polyW q γ rx pre post := polyLEF_wireGES _ _ _ γ _ pre post
  cubeW q γ rx hrx := by
    have hl : (rx.take xVars).length = xVars := by
      rw [List.length_take, hrx]; exact Nat.min_eq_left (Nat.le_succ _)
    rw [wire_nil_ES _ _ _ _ _ (Ty.entsE_fit Q lay hlay) hl, vals3ES_Q2_comb Q lay hlay _ _ _ hl,
      ← split_take_getD rx xVars hrx]
    rfl

/-- The riders' zerocheck check is the typed phase's (`zfinE`). -/
theorem rideFin_eq_zfinE : KBB.rideFin = Ty.zfinE := rfl

/-- The riders' wiring batch is the typed phase's (`wBatchE`). -/
theorem rideBatch_eq_wBatchE : KBB.rideBatch = Ty.wBatchE := rfl

/-- **The typed end of shape B** (`E(1)`: `v_W`): what is left of the typed phase once the zerocheck and the wiring
ride the sponge's rounds. From the riders' output `o` (the zerocheck's point `r_x ‖ t_x`, `γ`, the wiring's point and
its claimed end value): the claimed `W = h42` plane contribution `v_W`, the accumulator check `accProgB`, the
algebraic recovery of the region total, and the retained guard `fin = d · (rv0 + v_W + virt)`. -/
noncomputable def typedEndB (acc : List E2 × E2) (pB : List E2) (o : KBB.RideOut) : VerifierProgram OutB :=
  e2Read >>= fun vW ↦
    Fold3.accProgB Ti.Q Ti.lay acc.2 acc.1 pB >>= fun yB ↦
      let rx := o.rx.take xVars
      let tx := o.rx.getD xVars 0
      let d := phiG4E Ti.Q Ti.lay o.γ (rx ++ o.ry)
      let virt := virtB Ti pwA pwB o.ry tx yB
      let rv0 := o.fin * d⁻¹ + virt + vW
      VerifierProgram.require (o.fin = d * (rv0 + vW + virt)) >>= fun _ ↦
        pure ⟨o.ry ++ [tx], [rv0], vW⟩

/-! ## The relation and the conclusion -/

/-- **Shape B's typed relation** on a candidate: both copies' wiring relations, each the inlined relation
`WiringRelE` (the list `entsE`, `lay.inl`'s defined words substituted out; the un-inlined one when `lay.inl = []`). -/
def TGoodB (pB : List E2) (q : Column 22 × Column 16) : Prop :=
  ∀ t < 2, WiringRelE Ti.Q Ti.lay (zzB Ti pwA pwB pB q t)

variable (acc : List E2 × E2) (pB : List E2)

/-- `acc_A` holds at `Φ_Q`. -/
def AccOkA : Prop := PhiQE Ti.Q Ti.lay acc.1 = acc.2

/-- The region sum of source `s`, split by the copy bit. -/
def regB (s : YSrc) (ry : List E2) (ty : E2) (q : Column 22 × Column 16) : E2 :=
  cB ty 0 * regSumT Ti (· == s) (zwE (zzB Ti pwA pwB pB q 0)) ry +
    cB ty 1 * regSumT Ti (· == s) (zwE (zzB Ti pwA pwB pB q 1)) ry

/-- The wiring equation uses this exact sum of committed sources (non-`W` region sum + the `W = h42` planes'
contribution `vW`). -/
def RegsB (ry : List E2) (ty : E2) (rv : List E2) (vW : E2) (q : Column 22 × Column 16) : Prop :=
  sumF rv + vW = regB Ti pwA pwB pB .com ry ty q + regB Ti pwA pwB pB .sflat ry ty q +
    regB Ti pwA pwB pB .sigma ry ty q + regB Ti pwA pwB pB .ks ry ty q

/-- The committed region total + `W = h42` bit-plane contribution holds. -/
def OutTrueB (out : OutB) (q : Column 22 × Column 16) : Prop :=
  RegsB Ti pwA pwB pB (out.ry2.take yVars) (out.ry2.getD yVars 0) out.rv out.vW q

/-! ## Algebra -/

/-- **The deferred check's value is the end claim's** when the region total + `W` planes are true (`t_y := t_x`). -/
theorem endValue_B (hTi : Ti.Ok) (γ : E2) (rx ry : List E2) (tx y : E2) (rv : List E2) (vW : E2)
    (hry : ry.length = yVars)
    (q : Column 22 × Column 16) (hR : RegsB Ti pwA pwB pB ry tx rv vW q) (hy : y = PhiQE Ti.Q Ti.lay pB) :
    wireGES (Ty.entsE Ti.Q Ti.lay) xVars (zComb (zzB Ti pwA pwB pB q) tx) γ rx ry =
      phiG4E Ti.Q Ti.lay γ (rx ++ ry) * (sumF rv + vW + virtB Ti pwA pwB ry tx y) := by
  rw [wireCheckQ21 Ti.Q Ti.lay _ γ rx ry tx]
  congr 1
  have e0 := mleZ_zOfE Ti L6 (pwOfB Ti pwA pwB pB 0) hTi (pOfB 0 q).1 (pOfB 0 q).2 hry
  have e1 := mleZ_zOfE Ti L6 (pwOfB Ti pwA pwB pB 1) hTi (pOfB 1 q).1 (pOfB 1 q).2 hry
  have p0 : pwOfB Ti pwA pwB pB 0 = pwA := if_pos rfl
  have p1 : pwOfB Ti pwA pwB pB 1 = pwB (PhiQE Ti.Q Ti.lay pB) := if_neg one_ne_zero
  unfold RegsB at hR
  unfold zzB
  rw [e0, e1, hR]
  unfold regB virtB cB
  simp only [zzB]
  rw [hy]
  conv_lhs => rw [p0, p1]
  conv_rhs => rw [p0, p1]
  ring

/-! ## The composed spec -/

section Spec

variable {εmax : ℝ≥0∞} (R : Column 22 × Column 16 → Prop)

open Classical in
/-- **The typed end on a fixed candidate set**: from doom of "the wiring's end claim, `R`, `acc_A`" to doom of "the
region total holds and `R`". No challenge is drawn, so nothing is charged. -/
noncomputable def typedEndSpecInB (S : Set (Column 22 × Column 16)) (hTi : Ti.Ok) (o : KBB.RideOut)
    (hry : o.ry.length = yVars) :
    Spec (typedEndB Ti pwA pwB acc pB o)
      (Doomed (fun _ ↦ S) (fun q ↦ (rideQ2 Ti.Q Ti.lay hTi.1 (zzB Ti pwA pwB pB)).EndTrue q o ∧ R q ∧
        AccOkA Ti acc))
      (fun out h ↦ out.ry2.length = yVars + 1 ∧
        Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h) εmax 0 0 := by
  have hst : Stable (fun _ : List Ev ↦ S) := fun _ _ _ ↦ rfl
  unfold typedEndB
  refine (e2ReadSpec hst _ zero_le).bind' fun vW ↦ ?_
  set rx := o.rx.take xVars with hrx_def
  set tx := o.rx.getD xVars 0 with htx_def
  set ry := o.ry with hry_def
  have hry2_len : (ry ++ [tx]).length = yVars + 1 := by simp [hry]
  have hry2_take : (ry ++ [tx]).take yVars = ry := by rw [List.take_left' hry]
  have hry2_getD : (ry ++ [tx]).getD yVars 0 = tx := by
    rw [List.getD_eq_getElem _ _ (by simp [hry]), List.getElem_append_right (by omega)]
    simp [hry]
  let d := phiG4E Ti.Q Ti.lay o.γ (rx ++ ry)
  let rvOf : E2 → E2 := fun y ↦ o.fin * d⁻¹ + virtB Ti pwA pwB ry tx y + vW
  let wireV : E2 → E2 := fun y ↦ d * (rvOf y + vW + virtB Ti pwA pwB ry tx y)
  let M : E2 → List Ev → Prop := fun y h ↦
    o.fin = wireV y → Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB ⟨ry ++ [tx], [rvOf y], vW⟩ q ∧ R q) h
  refine ((Fold3.accSpecB (Q := Ti.Q) (lay := Ti.lay) (yA := acc.2) (a := acc.1) (pB := pB) M).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun yB ↦ ?_
  · by_cases hg : Fold3.GoodB Ti.Q Ti.lay acc.2 acc.1
    · refine .inr fun hreq ↦ Doomed.mono hp fun q ⟨hR, hRq⟩ ↦ ⟨?_, hRq, hg⟩
      change o.fin = wireGES (Ty.entsE Ti.Q Ti.lay) xVars (zComb (zzB Ti pwA pwB pB q) tx) o.γ rx ry
      rw [hreq]
      have hR' : RegsB Ti pwA pwB pB ry tx [rvOf (PhiQE Ti.Q Ti.lay pB)] vW q := by
        simpa only [OutTrueB, hry2_take, hry2_getD] using hR
      have hrv : rvOf (PhiQE Ti.Q Ti.lay pB) = sumF [rvOf (PhiQE Ti.Q Ti.lay pB)] := by simp [sumF]
      change wireV (PhiQE Ti.Q Ti.lay pB) = _
      dsimp only [wireV, d]
      rw [hrv]
      exact (endValue_B Ti pwA pwB pB hTi o.γ rx ry tx _ [rvOf (PhiQE Ti.Q Ti.lay pB)] vW hry q hR' rfl).symm
    · exact .inl hg
  refine (Spec.require (Pre := M yB)
    (Post := fun _ h ↦ Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB ⟨ry ++ [tx], [rvOf yB], vW⟩ q ∧ R q) h)
    fun _ hm hc ↦ hm hc).bind' fun _ ↦
    (Spec.ret (Post := fun out h ↦ out.ry2.length = yVars + 1 ∧
        Doomed (fun _ ↦ S) (fun q ↦ OutTrueB Ti pwA pwB pB out q ∧ R q) h)
      (⟨ry ++ [tx], [rvOf yB], vW⟩ : OutB)).mono
      (fun _ hp ↦ ⟨hry2_len, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Spec

end Lvm6.PhB
