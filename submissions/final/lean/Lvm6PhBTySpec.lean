-- Shape B typed side (`M = 22`, zero Hotwire, zero mini-bus, zero relayout, direct `S_flat` region total). `rf7`: the
-- zerocheck and the wiring over `Q2` ride the sponge core's rounds (the rider `riderQ2`); the typed end reads `v_W`,
-- runs the 3-claim check `accProgB` and the deferred wiring check, and hands on the single region total.
import Lvm6PhBTyCheck
import Lvm6Fold3
import Lvm6NodeBView
import Lvm6Ride

/-!
# The typed side of shape B (`M = 22`, zero Hotwire, `rf7`)

Candidates are pairs `q : Column 22 × Column 16` at `LB = ⟨22, 16⟩` (the B stack is `q.1`). Copy `t`'s P17 pair is
`pOfB t q = toPair (viewB t (sOfB q))`.

* **`TGoodB`**: both copies' wiring relations (`∀ t < 2, WiringRelE …`); `OutB`, `RegsB`, `OutTrueB`, `endValue_B`.
* **`riderQ2`**: the zero test and the wiring over `Q2` as a `Lvm6.Ride.Rider` (what the sponge specs carry).
* **`typedEndB`**: `E(1)` (`v_W`) → `accProgB` (returns `y_B`) → `require (w_fin = d · (rv0 + v_W + virt(y_B)))`.
* **`typedEndSpecB`**: from doom of "the wiring's end claim (`WireEndB`), `R`, and `acc_A` true" to doom of "the region
  total holds and `R`".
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

/-! ## The relation and the conclusion -/

/-- **Shape B's typed relation** on a candidate: both copies' wiring relations. -/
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

theorem split_take_getD (l : List E2) (n : ℕ) (h : l.length = n + 1) : l = l.take n ++ [l.getD n 0] := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  conv_lhs => rw [← List.take_append_drop n l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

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

/-! ## `rf7`: the typed end (the zerocheck and the wiring ride the sponge core's rounds) -/

/-- **The typed side over `Q2` as a rider** (`rf7`): the doubled zero-test table, its summand and three column
values, and the wiring summand over the copies' words combined at `t_x = x*[20]` with `r_x = x*[0..20]`. -/
def riderQ2 {β : Type} (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (zq : β → ℕ → ℕ → FK) : Lvm6.Ride.Rider β where
  δ q := deltaQ2 Q lay (zq q)
  G q := zeroGQ2 Q lay (zq q)
  vals q := vals3Q2 Q lay (zq q)
  W q γ xs pt := wireGES (Ty.entsE Q lay) xVars (zComb (zq q) (xs.getD xVars 0)) γ (xs.take xVars) pt
  hG q pre post := polyLEF_zeroGQ2 Q lay (zq q) pre post
  cube q τ hτ := zeroGQ2_cube Q lay (zq q) hτ
  fin _ _ _ := rfl
  vlen _ _ := rfl
  hW q γ xs pre post := polyLEF_wireGES _ _ _ γ _ pre post
  wnil q γ xs hxs := by
    have hrx : (xs.take xVars).length = xVars := by
      rw [List.length_take, hxs]; rfl
    rw [wire_nil_ES _ _ _ _ _ (Ty.entsE_fit Q lay hlay) hrx, vals3ES_Q2_comb Q lay hlay _ _ _ hrx,
      ← split_take_getD xs xVars hxs]

/-- **The typed end of shape B** (`rf7`): the zerocheck's point `x* = r_x ‖ t_x`, `γ`, the wiring's point `r_y` and
its end value `w_fin` come from the riders (`ro`); reads `v_W` (`E(1)`), checks `Φ_Q(a) = y_A` and computes
`y_B = Φ_Q(p_B)` (`accProgB`), recovers the region total algebraically and keeps the wiring guard
`w_fin = d · (rv0 + v_W + virt)`. -/
noncomputable def typedEndB (acc : List E2 × E2) (pB : List E2) (ro : Lvm6.Ride.RideOut) : VerifierProgram OutB :=
  e2Read >>= fun vW ↦
    Fold3.accProgB Ti.Q Ti.lay acc.2 acc.1 pB >>= fun yB ↦
      let rx := ro.xpt.take xVars
      let tx := ro.xpt.getD xVars 0
      let ry := ro.ry
      let d := phiG4E Ti.Q Ti.lay ro.γ (rx ++ ry)
      let virt := virtB Ti pwA pwB ry tx yB
      let rv0 := ro.wfin * d⁻¹ + virt + vW
      VerifierProgram.require (ro.wfin = d * (rv0 + vW + virt)) >>= fun _ ↦
        pure ⟨ry ++ [tx], [rv0], vW⟩

/-- **The wiring's end claim** of a candidate pair: the riders' end value is the wiring summand at
`(r_x, t_x, r_y)` (the rider `riderQ2`'s `W`). -/
def WireEndB (pB : List E2) (ro : Lvm6.Ride.RideOut) (p : Column 22 × Column 16) : Prop :=
  ro.wfin = wireGES (Ty.entsE Ti.Q Ti.lay) xVars (zComb (zzB Ti pwA pwB pB p) (ro.xpt.getD xVars 0)) ro.γ
    (ro.xpt.take xVars) ro.ry

section End

variable {β : Type} {C : List Ev → Set β} {εmax : ℝ≥0∞}

open Classical in
/-- **The typed end**: from doom of "the wiring's end claim holds, `R`, and `acc_A` true" to doom of "the region total
holds and `R`"; no challenge (lead `0`, no escape). `pr` reads a candidate's pair. -/
noncomputable def typedEndSpecB (hst : Stable C) (pr : β → Column 22 × Column 16) (R : β → Prop)
    (hTi : Ti.Ok) (acc : List E2 × E2) (pB : List E2) (ro : Lvm6.Ride.RideOut) (hry : ro.ry.length = yVars) :
    Spec (typedEndB Ti pwA pwB acc pB ro)
      (Doomed C (fun q ↦ WireEndB Ti pwA pwB pB ro (pr q) ∧ R q ∧ AccOkA Ti acc))
      (fun out h ↦ out.ry2.length = yVars + 1 ∧ Doomed C (fun q ↦ OutTrueB Ti pwA pwB pB out (pr q) ∧ R q) h)
      εmax 0 0 := by
  unfold typedEndB
  refine (e2ReadSpec (T := 0) hst (fun q ↦ WireEndB Ti pwA pwB pB ro (pr q) ∧ R q ∧ AccOkA Ti acc)
    zero_le).bind' fun vW ↦ ?_
  set rx := ro.xpt.take xVars with hrx_def
  set tx := ro.xpt.getD xVars 0 with htx_def
  set ry := ro.ry with hry_def
  have hry2_len : (ry ++ [tx]).length = yVars + 1 := by simp [hry]
  have hry2_take : (ry ++ [tx]).take yVars = ry := by rw [List.take_left' hry]
  have hry2_getD : (ry ++ [tx]).getD yVars 0 = tx := by
    rw [List.getD_eq_getElem _ _ (by simp [hry]), List.getElem_append_right (by omega)]
    simp [hry]
  let d := phiG4E Ti.Q Ti.lay ro.γ (rx ++ ry)
  let rvOf : E2 → E2 := fun y ↦ ro.wfin * d⁻¹ + virtB Ti pwA pwB ry tx y + vW
  let wireV : E2 → E2 := fun y ↦ d * (rvOf y + vW + virtB Ti pwA pwB ry tx y)
  let M : E2 → List Ev → Prop := fun y h ↦
    ro.wfin = wireV y → Doomed C (fun q ↦ OutTrueB Ti pwA pwB pB ⟨ry ++ [tx], [rvOf y], vW⟩ (pr q) ∧ R q) h
  refine ((Fold3.accSpecB (Q := Ti.Q) (lay := Ti.lay) (yA := acc.2) (a := acc.1) (pB := pB) M).mono
    (fun _ hp ↦ ?_) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun yB ↦ ?_
  · by_cases hg : Fold3.GoodB Ti.Q Ti.lay acc.2 acc.1
    · refine .inr fun hreq ↦ Doomed.mono hp fun q ⟨hR, hRq⟩ ↦ ⟨?_, hRq, hg⟩
      unfold WireEndB
      rw [hreq]
      have hR' : RegsB Ti pwA pwB pB ry tx [rvOf (PhiQE Ti.Q Ti.lay pB)] vW (pr q) := by
        simpa only [OutTrueB, hry2_take, hry2_getD] using hR
      have hrv : rvOf (PhiQE Ti.Q Ti.lay pB) = sumF [rvOf (PhiQE Ti.Q Ti.lay pB)] := by simp [sumF]
      change wireV (PhiQE Ti.Q Ti.lay pB) = _
      dsimp only [wireV, d]
      rw [hrv]
      exact (endValue_B Ti pwA pwB pB hTi ro.γ rx ry tx _ [rvOf (PhiQE Ti.Q Ti.lay pB)] vW hry (pr q) hR' rfl).symm
    · exact .inl hg
  refine (Spec.require (Pre := M yB)
    (Post := fun _ h ↦ Doomed C (fun q ↦ OutTrueB Ti pwA pwB pB ⟨ry ++ [tx], [rvOf yB], vW⟩ (pr q) ∧ R q) h)
    fun _ hm hc ↦ hm hc).bind' fun _ ↦
    (Spec.ret (Post := fun out h ↦ out.ry2.length = yVars + 1 ∧
        Doomed C (fun q ↦ OutTrueB Ti pwA pwB pB out (pr q) ∧ R q) h)
      (⟨ry ++ [tx], [rvOf yB], vW⟩ : OutB)).mono
      (fun _ hp ↦ ⟨hry2_len, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end End

end Lvm6.PhB
