-- Computable twin of shape B's typed phase (`A3b`: `Phi_two` Copy 0 `Ti0` + Copy 1 `Ti1`, zero `p_B`, zero `y_B`,
-- `W = h31` `E(13)` bit planes, algebraic `rv0` recovery).
import Lvm6VTwBFold
import Lvm6PhBTySpec

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 wGE virtE gTau gZero gGamma gWire)
open Lvm6.QD (TyLayOk StreamRegs6)
open Lvm6.Q2 (fac0 fac1)

/-! ## Zerocheck over Q_two -/

/-- **Fast `PhB.zeroProgQ2`.** -/
def fZeroQ2 : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau PhB.xVars2) fun τ => VF.bind (fSumcheck gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 2) fun v2 =>
  let v : List FE2 := [v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0]
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

theorem tw_zeroQ2 : TwinF l2D PhB.zeroProgQ2 fZeroQ2 := by
  unfold PhB.zeroProgQ2 fZeroQ2
  refine tw_bind (tw_e2Samples _ _) fun τ => ?_
  have h := tw_sumcheck gZero 3 (τ.map some) 0
  rw [toE2_zero', List.map_map, show (Option.map FE2.toE2 ∘ some) = (some ∘ FE2.toE2) from rfl,
    ← List.map_map] at h
  refine tw_bind h fun rf => tw_bind (tw_e2Reads 2) fun v2 => ?_
  have hv : PhB.abc3 (scD rf).2 (v2.map FE2.toE2) =
      ([v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0] : List FE2).map FE2.toE2 := by
    simp only [scD, PhB.abc3, List.map_cons, List.map_nil, toE2_getD, toE2_mul', toE2_add', toE2_zero']
  rw [hv]
  generalize ([v2.getD 0 0, v2.getD 1 0, rf.2 + v2.getD 0 0 * v2.getD 1 0] : List FE2) = v
  refine tw_guard _ _ ?_ (tw_pure rfl)
  simp only [scD, ← toE2_getD, ← toE2_mul', ← toE2_add']
  exact toE2_eq_iff _ _

/-! ## Copy factors, executable part (`Ti0`/`Ti1`), and `W = h31` `13`-plane contribution -/

theorem fac0_toE2 (a b : FE2) : fac0 (FE2.toE2 a) (FE2.toE2 b) = FE2.toE2 (fac0 a b) := by
  simp only [fac0, ← coe_tE, map_add, map_mul, map_one]

theorem fac1_toE2 (a b : FE2) : fac1 (FE2.toE2 a) (FE2.toE2 b) = FE2.toE2 (fac1 a b) := by
  simp only [fac1, ← coe_tE, map_mul]

/-- `PUB` + `noQlt` layout facts needed by `virtF` (independent of `sigmaW` offset). -/
structure PubLayOk (Ti : TInst6) : Prop where
  sflat : ∃ bs, Ti.lay.yregs.filter (fun r ↦ r.src == .sflat) = [⟨bs, Lvm6.Ty.relayRounds, .sflat⟩]
  sigma : ∃ bg, Ti.lay.yregs.filter (fun r ↦ r.src == .sigma) = [⟨bg, Lvm6.QD.sigLog, .sigma⟩]
  pub : Ti.lay.yregs.filter (fun r ↦ r.src == .pub) = [⟨Lvm6.QD.pubBase Ti, 10, .pub⟩]
  noQlt : ∀ r ∈ Ti.lay.yregs, r.src ≠ .qlt

theorem pubLayOk_of_tyLayOk {Ti : TInst6} (h : TyLayOk Ti) : PubLayOk Ti :=
  ⟨⟨h.1.choose, h.1.choose_spec.choose_spec.1⟩,
   ⟨h.1.choose_spec.choose, h.1.choose_spec.choose_spec.2.1⟩, h.2.1, h.2.2⟩

theorem toE2_virtF_pub {Ti : TInst6} (hok : Ti.Ok) (hp : PubLayOk Ti) (pw : ℕ → FK) (ry : List FE2)
    (hry : ry.length = yVars) : FE2.toE2 (virtF Ti pw ry) = virtE Ti pw (ry.map FE2.toE2) := by
  obtain ⟨⟨bs, hsf⟩, ⟨bg, hsg⟩, hpub, hnq⟩ := hp
  let Ti' : TInst6 := { Ti with sflatW := fun y => y - bs, sigmaW := fun y => Lvm6.QD.sB + (y - bg) }
  have hlay' : TyLayOk Ti' := ⟨⟨bs, bg, hsf, hsg, fun p _ => Nat.add_sub_cancel_left bs p,
    fun j _ => by simp only [Ti', Nat.add_sub_cancel_left]⟩, hpub, hnq⟩
  exact toE2_virtF (Ti := Ti') hok hlay' pw ry hry

/-- `PhB.virtB` in the word field: `c0·virt(Ti0, pwA) + c1·virt(Ti1, pwB)`. -/
def virtBF (Ti0 Ti1 : TInst6) (pwA pwB : ℕ → FK) (ry : List FE2) (c0 c1 : FE2) : FE2 :=
  c0 * virtF Ti0 pwA ry + c1 * virtF Ti1 pwB ry

theorem toE2_virtBF {Ti0 Ti1 : TInst6} (hok0 : Ti0.Ok) (hlay0 : PubLayOk Ti0)
    (hok1 : Ti1.Ok) (hlay1 : PubLayOk Ti1) (pwA pwB : ℕ → FK) (ry : List FE2) (hry : ry.length = yVars)
    (c0 c1 : FE2) :
    FE2.toE2 (virtBF Ti0 Ti1 pwA pwB ry c0 c1) =
      PhB.virtB Ti0 Ti1 pwA pwB (ry.map FE2.toE2) (FE2.toE2 c0) (FE2.toE2 c1) := by
  simp only [virtBF, PhB.virtB, toE2_add', toE2_mul',
    toE2_virtF_pub hok0 hlay0 _ _ hry, toE2_virtF_pub hok1 hlay1 _ _ hry]

/-! ## Direct `γ`-batched four-matrix evaluation (`phiG4F`) -/

/-- `PhB.phiG4E` in the word field: `ev([0,0]++rxy) + γ·ev([1,0]++rxy) + γ²·(ev([0,1]++rxy) + ev([1,1]++rxy))`. -/
def phiG4F (ev : List FE2 → FE2) (γ : FE2) (rxy : List FE2) : FE2 :=
  ev ([0, 0] ++ rxy) + γ * ev ([1, 0] ++ rxy) +
    (γ * γ) * (ev ([0, 1] ++ rxy) + ev ([1, 1] ++ rxy))

theorem toE2_phiG4F {Q : Program} {lay : Lvm.Typed.Lay} {ev : List FE2 → FE2} (htab : PhiOk ev Q lay)
    (γ : FE2) (rxy : List FE2) :
    FE2.toE2 (phiG4F ev γ rxy) = PhB.phiG4E Q lay (FE2.toE2 γ) (rxy.map FE2.toE2) := by
  have hphi : ∀ a0 a1 : FE2, FE2.toE2 (ev ([a0, a1] ++ rxy)) =
      Lvm6.Ty.PhiQE Q lay ([FE2.toE2 a0, FE2.toE2 a1] ++ rxy.map FE2.toE2) := fun a0 a1 => by
    rw [htab, Lvm6.Ty.PhiQE, show ([FE2.toE2 a0, FE2.toE2 a1] ++ rxy.map FE2.toE2) =
      ([a0, a1] ++ rxy).map FE2.toE2 from by simp, map_tofE2_toE2]
  unfold phiG4F PhB.phiG4E
  rw [toE2_add', toE2_add', toE2_mul', toE2_mul', toE2_mul', toE2_add',
    hphi 0 0, hphi 1 0, hphi 0 1, hphi 1 1, toE2_zero', toE2_one']

/-! ## Wiring sumcheck over Q_two (`W = h31` `E(1)` merged, no `vs`) -/

abbrev WireOutF : Type := FE2 × (List FE2 × FE2) × FE2

def woD (r : WireOutF) : E2 × (List E2 × E2) × E2 :=
  (FE2.toE2 r.1, scD r.2.1, FE2.toE2 r.2.2)

/-- **Fast `PhB.wireSumQ2 v`** (folded 21 rounds, no `vs`): `γ`, 21 plain rounds from `wBatch_γ(v)`, `E(1)` `wEval`. -/
def fWireSumQ2 (v : List FE2) : VF WireOutF :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheck gWire (wBatchF γ v) 3 (List.replicate yVars none)) fun rf =>
  VF.bind fReadF fun wEval =>
  VF.pure (γ, rf, wEval)

theorem tw_wireSumQ2 (v : List FE2) (v' : List E2) (hv : v' = v.map FE2.toE2) :
    TwinP (fun r => r.2.1.1.length = yVars) woD (PhB.wireSumQ2 v') (fWireSumQ2 v) := by
  subst hv
  unfold PhB.wireSumQ2 fWireSumQ2
  refine tw_bindG (tw_e2Sample gGamma) fun γ => ?_
  beta_reduce
  rw [← toE2_wBatchF]
  exact twP_bind (tw_sumcheckPlainL _ _ _ _) fun rf hrf =>
    tw_bindG tw_e2Read fun wEval => twP_pure (by simp only [woD, scD]) hrf

/-! ## The typed phase -/

structure OutBF where
  ry : List FE2
  c0 : FE2
  c1 : FE2
  rv : List FE2
  wEval : FE2

def outBD (o : OutBF) : PhB.OutB :=
  ⟨o.ry.map FE2.toE2, FE2.toE2 o.c0, FE2.toE2 o.c1, o.rv.map FE2.toE2, FE2.toE2 o.wEval⟩

/-- **Fast `PhB.typedProgB`** (`ev0` evaluates `Φ_{Q0}`, `ev1` evaluates `Φ_{Q1}`, 21-rd wiring, `E(1)` merged `wEval`). -/
def fTypedProgB (Ti0 Ti1 : TInst6) (ev0 ev1 : List FE2 → FE2) (pwA pwB : ℕ → FK)
    (acc : List FE2 × FE2) : VF OutBF :=
  VF.bind fZeroQ2 fun z =>
  VF.bind (fWireSumQ2 z.2) fun w =>
  VF.bind (fAccProgB ev0 acc.2 acc.1) fun _ =>
  let rx := z.1.take xVars
  let tx := z.1.getD xVars 0
  let ry := w.2.1.1
  let c0 := eqAtF [tx] 0 * phiG4F ev0 w.1 (rx ++ ry)
  let c1 := eqAtF [tx] 1 * phiG4F ev1 w.1 (rx ++ ry)
  let virt := virtBF Ti0 Ti1 pwA pwB ry c0 c1
  let wEval := w.2.2
  let rv0 := w.2.1.2 + virt + wEval
  VF.pure ⟨ry, c0, c1, [rv0], wEval⟩

theorem tw_typedProgB {Ti0 Ti1 : TInst6} (hok0 : Ti0.Ok) (hlay0 : PubLayOk Ti0)
    (hok1 : Ti1.Ok) (hlay1 : PubLayOk Ti1)
    {ev0 ev1 : List FE2 → FE2} (htab0 : PhiOk ev0 Ti0.Q Ti0.lay) (htab1 : PhiOk ev1 Ti1.Q Ti1.lay)
    (pwA pwB : ℕ → FK) (acc : List FE2 × FE2) (acc' : List E2 × E2)
    (hacc : acc' = (acc.1.map FE2.toE2, FE2.toE2 acc.2)) :
    TwinF outBD (PhB.typedProgB Ti0 Ti1 pwA pwB acc') (fTypedProgB Ti0 Ti1 ev0 ev1 pwA pwB acc) := by
  subst hacc
  unfold PhB.typedProgB fTypedProgB
  refine tw_bind tw_zeroQ2 fun z => ?_
  refine twP_bind (tw_wireSumQ2 z.2 _ rfl) fun w hw => ?_
  refine tw_bind (tw_accProgB htab0 acc.2 acc.1) fun _ => ?_
  simp only [l2D, woD, scD]
  have hc0 : FE2.toE2 (eqAtF [z.1.getD xVars 0] 0 * phiG4F ev0 w.1 (z.1.take xVars ++ w.2.1.1)) =
      eqAtF [(z.1.map FE2.toE2).getD xVars 0] 0 *
        PhB.phiG4E Ti0.Q Ti0.lay (FE2.toE2 w.1) ((z.1.map FE2.toE2).take xVars ++ w.2.1.1.map FE2.toE2) := by
    rw [toE2_mul', toE2_eqAtF, toE2_phiG4F htab0, ← toE2_getD, List.map_append, List.map_take]
    simp only [List.map_cons, List.map_nil]
  have hc1 : FE2.toE2 (eqAtF [z.1.getD xVars 0] 1 * phiG4F ev1 w.1 (z.1.take xVars ++ w.2.1.1)) =
      eqAtF [(z.1.map FE2.toE2).getD xVars 0] 1 *
        PhB.phiG4E Ti1.Q Ti1.lay (FE2.toE2 w.1) ((z.1.map FE2.toE2).take xVars ++ w.2.1.1.map FE2.toE2) := by
    rw [toE2_mul', toE2_eqAtF, toE2_phiG4F htab1, ← toE2_getD, List.map_append, List.map_take]
    simp only [List.map_cons, List.map_nil]
  set c0F := eqAtF [z.1.getD xVars 0] 0 * phiG4F ev0 w.1 (z.1.take xVars ++ w.2.1.1)
  set c1F := eqAtF [z.1.getD xVars 0] 1 * phiG4F ev1 w.1 (z.1.take xVars ++ w.2.1.1)
  have hvirt : FE2.toE2 (virtBF Ti0 Ti1 pwA pwB w.2.1.1 c0F c1F) =
      PhB.virtB Ti0 Ti1 pwA pwB (w.2.1.1.map FE2.toE2) (FE2.toE2 c0F) (FE2.toE2 c1F) :=
    toE2_virtBF hok0 hlay0 hok1 hlay1 pwA pwB _ hw _ _
  refine tw_pure ?_
  simp only [outBD, List.map_cons, List.map_nil, toE2_add', hvirt, hc0, hc1]

end Lvm6.V
