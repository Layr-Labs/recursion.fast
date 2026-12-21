-- New for M-c3u (C7 stage 2, package 3, item C, third part): the fast driver of stage 2's riders (`drvF`, split out
-- of today's typed and sponge twins), the proof that it meets `DriverTwin` against `Lvm6RideDrv.drv`, and the fast
-- twin of the joint program `rideProg` (tree hosting riders, the sponge batch's `TreeOut`, the typed claims).
import Lvm6RideTwinL
import Lvm6RideDrv
import Lvm6RideTwinK
import Lvm6RideDrvK
import Lvm6VTwC
import Lvm6VTwT

/-!
# The fast driver and the fast joint program

* `RStF` (the riders' state in the word field), `rstD` (its value in `E2`), `eD`.
* `drvPreF`/`tw_drvPre`; `drvStartF`/`drvF_start`; `drvEndF` with, per rider, the end in plain form:
  `zc` (`eqPreF`, `toE2_eqPreF`), `wire` (A23 `fAcc`, `virtW`), `spL0..5` (`spLayerEndF`: the weights materialized,
  so the twin holds for every point length), `spEnd` (`spSumMultiF`), `spOut` (`midWtMultiF`), `link` (`linkV`).
* **`drvF_twin`**: `DriverTwin (drv Ti pw acc) (drvF Ti pw ev acc) rstD` under CD's layout and any `Φ_Q` evaluator
  `ev` with `PhiOk ev Ti.Q Ti.lay`.
* **`fRideProg`**, **`tw_rideProg`**: the fast joint program is a twin of `rideProg Ti pw acc κ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RecursionFast Lvm Lvm.E2V Lvm6.KPack Lvm6.V
open Finset

/-! ## The state -/

/-- The riders' state in the word field (`RSt`). -/
structure RStF where
  τ : List FE2 := []
  rx : List FE2 := []
  abc : List FE2 := []
  γ : FE2 := 0
  ry : List FE2 := []
  vs : List FE2 := []
  rv : List FE2 := []
  r : List FE2 := []
  v : List FE2 := []
  sl : List FE2 := []
  cst : FE2 := 0
  kchal : List FE2 := []
  cl : LClaim := ⟨0, [], [], .mat #[]⟩
  ϱm : List FE2 := []
  cout : FE2 := 0
  en : EndOutF := ⟨[], [], []⟩
  lpt : List FE2 := []
  lfin : FE2 := 0
  vals : List FE2 := []

/-- Its value in `E2`. -/
def rstD (d : RStF) : RSt :=
  { τ := d.τ.map FE2.toE2, rx := d.rx.map FE2.toE2, abc := d.abc.map FE2.toE2, γ := FE2.toE2 d.γ,
    ry := d.ry.map FE2.toE2, vs := d.vs.map FE2.toE2, rv := d.rv.map FE2.toE2, r := d.r.map FE2.toE2,
    v := d.v.map FE2.toE2, sl := d.sl.map FE2.toE2, cst := FE2.toE2 d.cst, kchal := d.kchal.map FE2.toE2,
    cl := d.cl.dec, ϱm := d.ϱm.map FE2.toE2, cout := FE2.toE2 d.cout, en := d.en.dec,
    lpt := d.lpt.map FE2.toE2, lfin := FE2.toE2 d.lfin, vals := d.vals.map FE2.toE2 }

/-- The decoding of an end program's result. -/
def eD (p : FE2 × RStF) : E2 × RSt := (FE2.toE2 p.1, rstD p.2)

/-! ## Word-field forms -/

/-- `RideS.eqPre` in the word field: `Π_{i < |acc|} (1 + r_i + acc_i)`, one product per coordinate. -/
def eqPreF : List FE2 → List FE2 → FE2
  | r :: rs, a :: as => (1 + r + a) * eqPreF rs as
  | _, _ => 1

theorem toE2_eqPreF : ∀ a b : List FE2,
    FE2.toE2 (eqPreF a b) = RideS.eqPre (a.map FE2.toE2) (b.map FE2.toE2)
  | [], b => by cases b <;> exact toE2_one'
  | _ :: _, [] => toE2_one'
  | r :: rs, x :: xs => by
    rw [List.map_cons, List.map_cons, RideS.eqPre, eqPreF, toE2_mul', toE2_add', toE2_add', toE2_one',
      toE2_eqPreF rs xs]

theorem WRep_dec_mat (w : Array FE2) : (WRep.mat w).dec = w.toList.map FE2.toE2 := rfl

theorem arr_dec (W : WRep) : W.arr.toList.map FE2.toE2 = W.dec := by
  cases W with
  | mat w => rfl
  | tro pA A ℓ hp hA =>
    simp only [WRep.arr, WRep.dec, List.toList_toArray]
    rw [← coe_tE, map_linearTransposeF, map_outerUGF]

theorem map_batchWF_tE (p : List FE2) (beta : FE2) :
    (batchWF p beta).map tE = batchWF (p.map tE) (tE beta) := by
  simp only [batchWF, List.map_map, Function.comp_def, map_add, map_mul, map_getD tE, map_eqKernelF tE]

theorem toE2_ltBatch (x : List FE2) (beta : FE2) :
    (linearTransposeF (batchWF x beta)).map FE2.toE2 =
      linearTransposeF (batchWF (x.map FE2.toE2) (FE2.toE2 beta)) := by
  rw [← coe_tE, map_linearTransposeF, map_batchWF_tE]

/-- `virt(r_y)` in the word field; off the typed layout's length it falls back to the specification's value. -/
def virtW (Ti : Ty.TInst6) (pw : ℕ → FK) (ry : List FE2) : FE2 :=
  if ry.length = Lvm.Typed.yVars then virtF Ti pw ry else FE2.ofE2 (Ty.virtE Ti pw (ry.map FE2.toE2))

theorem toE2_virtW {Ti : Ty.TInst6} (hok : Ti.Ok) (hlay : Lvm6.QD.TyLayOk Ti) (pw : ℕ → FK) (ry : List FE2) :
    FE2.toE2 (virtW Ti pw ry) = Ty.virtE Ti pw (ry.map FE2.toE2) := by
  unfold virtW
  split
  · exact toE2_virtF hok hlay pw ry ‹_›
  · exact FE2.toE2_ofE2 _

/-- The link's closing value (`ksLinkProgE2`'s, with the shift sum by `contShiftFast`). -/
def linkV (kchal pt vals : List FE2) : FE2 :=
  contShiftFast SP.contRows6 (kchal.take hS) pt * vals.getD 0 0 +
    eqEvalF (kchal.take hS) pt * (vals.getD 1 0 + vals.getD 2 0 + selXF 10 pt * vals.getD 3 0)

theorem toE2_linkV (kchal pt vals : List FE2) : FE2.toE2 (linkV kchal pt vals) =
    contShiftF SP.contRows6 ((kchal.map FE2.toE2).take hS) (pt.map FE2.toE2) * (vals.map FE2.toE2).getD 0 0 +
      eqEvalF ((kchal.map FE2.toE2).take hS) (pt.map FE2.toE2) * ((vals.map FE2.toE2).getD 1 0 +
        (vals.map FE2.toE2).getD 2 0 + selXF 10 (pt.map FE2.toE2) * (vals.map FE2.toE2).getD 3 0) := by
  unfold linkV
  rw [contShiftFast_eq]
  simp only [← coe_tE, map_add, map_mul, map_contShiftF, map_eqEvalF, map_getD, selXF, map_prodF,
    List.map_take, List.map_drop]

/-! ## The driver -/

/-- Fast `drvPre`. -/
def drvPreF : VF RStF :=
  VF.bind (fE2Samples Ty.gTau Lvm.Typed.xVars) fun τ => VF.bind (fE2Samples gC1 hS) fun r =>
  VF.bind (fE2Reads 25) fun v => VF.bind (fGPoint KB.gSegB 6) fun sl => VF.bind fReadF fun cst =>
  VF.bind (fE2Samples gC1 (hS + 5)) fun kchal =>
  VF.pure
    { τ := τ, r := r, v := v, sl := sl, cst := cst, kchal := kchal,
      cl := fFirstMulti r (sl.take 2) (sl.drop 2) v cst }

theorem tw_drvPre : TwinF rstD drvPre drvPreF := by
  unfold drvPre drvPreF
  refine tw_bind (tw_e2Samples _ _) fun τ => tw_bind (tw_e2Samples _ _) fun r => tw_bind (tw_e2Reads 25) fun v =>
    tw_bind (tw_gPoint _ _) fun sl => tw_bind tw_e2Read fun cst => tw_bind (tw_e2Samples _ _) fun kchal =>
    tw_pure ?_
  simp only [rstD, fFirstMulti_dec, List.map_take, List.map_drop, List.map_nil, toE2_zero', EndOutF.dec]

/-- Fast `drvStart`. -/
def drvStartF : Ride.Rider → RStF → FE2
  | .zc, _ => 0
  | .wire, d => wBatchF d.γ d.abc
  | .spL0, d => d.cl.value + KB.iotaGB hS (spStep .spL0) d.cl.point d.cl.W.rc
  | .spL1, d => d.cl.value + KB.iotaGB hS (spStep .spL1) d.cl.point d.cl.W.rc
  | .spL2, d => d.cl.value + KB.iotaGB hS (spStep .spL2) d.cl.point d.cl.W.rc
  | .spL3, d => d.cl.value + KB.iotaGB hS (spStep .spL3) d.cl.point d.cl.W.rc
  | .spL4, d => d.cl.value + KB.iotaGB hS (spStep .spL4) d.cl.point d.cl.W.rc
  | .spL5, d => d.cl.value + KB.iotaGB hS (spStep .spL5) d.cl.point d.cl.W.rc
  | .spEnd, d => d.cl.value
  | .spOut, d => d.cst
  | .link, _ => 0

theorem startSp (c : LClaim) (step : ℕ) :
    c.dec.value + KB.iotaSB hS step c.dec = FE2.toE2 (c.value + KB.iotaGB hS step c.point c.W.rc) := by
  have hiota : KB.iotaSB hS step c.dec = KB.iotaGB hS step c.dec.point (rcRefF c.dec.weights) := rfl
  rw [hiota, toE2_add', LClaim.dec]
  congr 1
  rw [← coe_tE, map_iotaGB]
  congr 1
  funext x
  exact (toE2_rc c.W x).symm

theorem drvF_start : ∀ (r : Ride.Rider) (s : RStF), drvStart r (rstD s) = FE2.toE2 (drvStartF r s)
  | .zc, _ => toE2_zero'.symm
  | .wire, s => (toE2_wBatchF s.γ s.abc).symm
  | .spL0, s => startSp s.cl _
  | .spL1, s => startSp s.cl _
  | .spL2, s => startSp s.cl _
  | .spL3, s => startSp s.cl _
  | .spL4, s => startSp s.cl _
  | .spL5, s => startSp s.cl _
  | .spEnd, _ => rfl
  | .spOut, _ => rfl
  | .link, _ => toE2_zero'.symm

/-- M-c9: `batchWF` as an outer product of two array kernels when the point has 11 entries (`batchWF_outer`);
`batchWF` itself evaluates the 2,048-entry kernel list once per weight (about 0.6 s per sponge layer end). -/
def batchWFast (p : List FE2) (beta : FE2) : List FE2 :=
  if p.length = 11 then outerUGF (eqKernelAF (p.take 6)) (laneWA (eqKernelAF (p.drop 6)) beta) else batchWF p beta

theorem batchWFast_eq (p : List FE2) (beta : FE2) : batchWFast p beta = batchWF p beta := by
  unfold batchWFast
  split
  · rename_i h
    exact (batchWF_outer p h beta).symm
  · rfl

/-- M-c9: the sponge layer end's dot product through two array kernels when the point has 11 entries
(`dot_weightedRef`), not through the 2,048-entry kernel list. -/
def dotKFast (lv w : List FE2) : FE2 :=
  if lv.length = 11 then weightedRefF (eqKernelAF (lv.take 6)) (eqKernelAF (lv.drop 6)) w
  else dotF ((eqKernelF lv).take LeanVM.Protocol.Verifier.keccakBits) w

theorem dotKFast_eq (lv w : List FE2) :
    dotKFast lv w = dotF ((eqKernelF lv).take LeanVM.Protocol.Verifier.keccakBits) w := by
  unfold dotKFast
  split
  · rename_i h
    exact (dot_weightedRef lv w h).symm
  · rfl

/-- Fast `spLayerEnd`: the end of a sponge layer's sub-chain (weights materialized). -/
def spLayerEndF (pt : List FE2) (d : RStF) : VF (FE2 × RStF) :=
  VF.bind (fE2Reads 3) fun t => VF.bind (fE2Sample gC2) fun beta =>
  VF.pure (eqPreF d.cl.point (pt.take d.cl.point.length) *
      (dotKFast (pt.drop d.cl.point.length) d.cl.W.arr.toList *
        (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0)),
    { d with cl := ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], pt.take d.cl.point.length,
      .mat (linearTransposeF (batchWFast (pt.drop d.cl.point.length) beta)).toArray⟩ })

theorem tw_spLayerEnd (pt : List FE2) (d : RStF) :
    TwinF eD (spLayerEnd (pt.map FE2.toE2) (rstD d)) (spLayerEndF pt d) := by
  unfold spLayerEnd spLayerEndF
  simp only [batchWFast_eq, dotKFast_eq]
  refine tw_bind (tw_e2Reads 3) fun t => tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_
  have hdot : ∀ a b : List FE2, FE2.toE2 (dotF a b) = dotF (a.map FE2.toE2) (b.map FE2.toE2) :=
    fun a b => map_dotF tE a b
  have hker : ∀ p : List FE2, (eqKernelF p).map FE2.toE2 = eqKernelF (p.map FE2.toE2) :=
    fun p => map_eqKernelF tE p
  simp only [eD, rstD, LClaim.dec, WRep_dec_mat, List.length_map, toE2_mul', toE2_add', toE2_one', toE2_getD,
    toE2_eqPreF, hdot, List.map_take, List.map_drop, hker, arr_dec, toE2_ltBatch, List.map_nil]

/-- Fast `drvEnd`. -/
def drvEndF (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) :
    Ride.Rider → List FE2 → RStF → VF (FE2 × RStF)
  | .zc, pt, d => VF.bind (fE2Reads 3) fun v => VF.bind (fE2Sample Ty.gGamma) fun γ =>
      VF.pure (eqPreF d.τ pt * (v.getD 0 0 * v.getD 1 0 + v.getD 2 0), { d with rx := pt, abc := v, γ := γ })
  | .wire, pt, d => VF.bind (fE2Reads 4) fun vs => VF.bind (fE2Reads 4) fun rv =>
      VF.bind (fAcc ev (FE2.ofE2 acc.2) (acc.1.map FE2.ofE2) (d.rx ++ pt) vs) fun _ =>
      VF.pure (wGF d.γ vs * (sumF rv + virtW Ti pw pt), { d with ry := pt, vs := vs, rv := rv })
  | .spL0, pt, d => spLayerEndF pt d
  | .spL1, pt, d => spLayerEndF pt d
  | .spL2, pt, d => spLayerEndF pt d
  | .spL3, pt, d => spLayerEndF pt d
  | .spL4, pt, d => spLayerEndF pt d
  | .spL5, pt, d => spLayerEndF pt d
  | .spEnd, pt, d => VF.bind (fE2Reads 64) fun s =>
      VF.pure (spSumMultiF hS (toKF d.cl) pt s, { d with en := ⟨pt, d.cl.point.take hS ++ pt, s⟩ })
  | .spOut, pt, d => VF.bind fReadF fun cout =>
      VF.pure (midWtMultiF (d.sl.take 2) (d.sl.drop 2) pt * cout, { d with ϱm := pt, cout := cout })
  | .link, pt, d => VF.bind (fE2Reads 4) fun vals =>
      VF.pure (linkV d.kchal pt vals, { d with lpt := pt, lfin := linkV d.kchal pt vals, vals := vals })

/-- **The fast driver** of stage 2's riders (`drv`), `Φ_Q` off `ev`. -/
def drvF (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) : DriverF RStF :=
  ⟨drvPreF, drvStartF, drvEndF Ti pw ev acc⟩

section Twin

variable {Ti : Ty.TInst6} (hok : Ti.Ok) (hlay : Lvm6.QD.TyLayOk Ti) (pw : ℕ → FK) {ev : List FE2 → FE2}
  (htab : PhiOk ev Ti.Q Ti.lay) (acc : List E2 × E2)

include hok hlay htab in
theorem drvF_endP : ∀ (r : Ride.Rider) (xs : List FE2) (s : RStF),
    TwinF eD (drvEnd Ti pw acc r (xs.map FE2.toE2) (rstD s)) (drvEndF Ti pw ev acc r xs s)
  | .zc, xs, s => by
    dsimp only [drvEnd, drvEndF]
    refine tw_bind (tw_e2Reads 3) fun v => tw_bind (tw_e2Sample _) fun γ => tw_pure ?_
    refine Prod.ext ?_ rfl
    show FE2.toE2 (eqPreF s.τ xs * (v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) = _
    simp only [toE2_mul', toE2_eqPreF, toE2_add', toE2_getD]
    try rfl
  | .wire, xs, s => by
    dsimp only [drvEnd, drvEndF]
    refine tw_bind (tw_e2Reads 4) fun vs => tw_bind (tw_e2Reads 4) fun rv => ?_
    have ha := tw_acc htab (FE2.ofE2 acc.2) (acc.1.map FE2.ofE2) (s.rx ++ xs) vs
    rw [map_toE2_ofE2, FE2.toE2_ofE2, List.map_append] at ha
    refine tw_bind ha fun _ => tw_pure ?_
    refine Prod.ext ?_ rfl
    show FE2.toE2 (wGF s.γ vs * (sumF rv + virtW Ti pw xs)) = _
    rw [toE2_mul', toE2_wGF, toE2_add', toE2_sumF, toE2_virtW hok hlay]
    try rfl
  | .spL0, xs, s => tw_spLayerEnd xs s
  | .spL1, xs, s => tw_spLayerEnd xs s
  | .spL2, xs, s => tw_spLayerEnd xs s
  | .spL3, xs, s => tw_spLayerEnd xs s
  | .spL4, xs, s => tw_spLayerEnd xs s
  | .spL5, xs, s => tw_spLayerEnd xs s
  | .spEnd, xs, s => by
    dsimp only [drvEnd, drvEndF]
    refine tw_bind (tw_e2Reads 64) fun sv => tw_pure ?_
    refine Prod.ext ?_ ?_
    · show FE2.toE2 (spSumMultiF hS (toKF s.cl) xs sv) = _
      rw [toE2_spSumMultiF, toKF_dec]
      try rfl
    · simp only [eD, rstD, EndOutF.dec, LClaim.dec, List.map_append, List.map_take]
  | .spOut, xs, s => by
    dsimp only [drvEnd, drvEndF]
    refine tw_bind tw_e2Read fun cout => tw_pure ?_
    refine Prod.ext ?_ rfl
    show FE2.toE2 (midWtMultiF (s.sl.take 2) (s.sl.drop 2) xs * cout) = _
    rw [toE2_mul', toE2_midWtMultiF, List.map_take, List.map_drop]
    try rfl
  | .link, xs, s => by
    dsimp only [drvEnd, drvEndF]
    refine tw_bind (tw_e2Reads 4) fun vals => tw_pure ?_
    show (FE2.toE2 (linkV s.kchal xs vals), rstD _) = _
    simp only [rstD, toE2_linkV]
    try rfl

include hok hlay htab in
/-- **The fast driver meets the three twin conditions.** -/
theorem drvF_twin : DriverTwin (drv Ti pw acc) (drvF Ti pw ev acc) rstD :=
  ⟨tw_drvPre, drvF_start, drvF_endP hok hlay pw htab acc⟩

/-! ## The joint program -/

/-- The typed claims on the stack in the word field (`claimsOnStack (typedClaimsE …)`). -/
def tyStackF (Ti : Ty.TInst6) (ry rv : List FE2) : List FClaim :=
  (typedClaimsF Ti ry rv).1.map recClaimF ++ (typedClaimsF Ti ry rv).2

/-- **The fast joint program** (`rideProg`). -/
def fRideProg (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) (κ : ℕ) :
    VF (TreeOutF × PhF × List FClaim) :=
  VF.bind (fTreeProgRK Ride.kdH (drvF Ti pw ev acc) Ride.PH κ) fun r =>
  VF.pure (r.1, spSF (r.2.r, r.2.v, (⟨r.2.sl, r.2.cst, r.2.cl, r.2.ϱm, r.2.cout⟩, r.2.en))
    (r.2.kchal, (r.2.lpt, r.2.lfin), r.2.vals), tyStackF Ti r.2.ry r.2.rv)

/-- The decoding of the joint program's result. -/
def rpD (r : TreeOutF × PhF × List FClaim) : TreeOut × Lvm6.TreeOut × List Lvm6.StackClaim6 :=
  (r.1.dec, r.2.1.dec, r.2.2.map FClaim.dec)

include hok hlay htab in
/-- **The fast joint program is a twin of `rideProg`.** -/
theorem tw_rideProg (κ : ℕ) : TwinF rpD (rideProg Ti pw acc κ) (fRideProg Ti pw ev acc κ) := by
  unfold rideProg fRideProg
  refine tw_bind (tw_treeProgRK (drvF_twin hok hlay pw htab acc) Ride.kdH Ride.PH κ) fun r => tw_pure ?_
  refine Prod.ext rfl (Prod.ext (spSF_dec _ _) ?_)
  show (tyStackF Ti r.2.ry r.2.rv).map FClaim.dec =
    Ty.claimsOnStack (Ty.typedClaimsE Ti (r.2.ry.map FE2.toE2) (r.2.rv.map FE2.toE2))
  rw [← typedClaimsF_dec]
  simp only [tyStackF, List.map_append, List.map_map, Function.comp_def, recClaimF_dec, Ty.claimsOnStack, tcD]

/-- **The fast joint program at kinds `kd`, placement `P`** (`rideProgK`). -/
def fRideProgK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (Ti : Ty.TInst6) (pw : ℕ → FK)
    (ev : List FE2 → FE2) (acc : List E2 × E2) (κ : ℕ) : VF (TreeOutF × PhF × List FClaim) :=
  VF.bind (fTreeProgRK kd (drvF Ti pw ev acc) P κ) fun r =>
  VF.pure (r.1, spSF (r.2.r, r.2.v, (⟨r.2.sl, r.2.cst, r.2.cl, r.2.ϱm, r.2.cout⟩, r.2.en))
    (r.2.kchal, (r.2.lpt, r.2.lfin), r.2.vals), tyStackF Ti r.2.ry r.2.rv)

theorem fRideProgK_inst (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2) (acc : List E2 × E2) (κ : ℕ) :
    fRideProgK Ride.kdH Ride.PH Ti pw ev acc κ = fRideProg Ti pw ev acc κ := rfl

include hok hlay htab in
/-- **The fast joint program at kinds `kd`, placement `P` is a twin of `rideProgK kd P`.** -/
theorem tw_rideProgK (kd : ℕ → Ride.LKind) (P : List Ride.Stretch) (κ : ℕ) :
    TwinF rpD (rideProgK kd P Ti pw acc κ) (fRideProgK kd P Ti pw ev acc κ) := by
  unfold rideProgK fRideProgK
  refine tw_bind (tw_treeProgRK (drvF_twin hok hlay pw htab acc) kd P κ) fun r => tw_pure ?_
  refine Prod.ext rfl (Prod.ext (spSF_dec _ _) ?_)
  show (tyStackF Ti r.2.ry r.2.rv).map FClaim.dec =
    Ty.claimsOnStack (Ty.typedClaimsE Ti (r.2.ry.map FE2.toE2) (r.2.rv.map FE2.toE2))
  rw [← typedClaimsF_dec]
  simp only [tyStackF, List.map_append, List.map_map, Function.comp_def, recClaimF_dec, Ty.claimsOnStack, tcD]

end Twin

end Lvm6.K.RideP
