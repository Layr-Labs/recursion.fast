import PackedBundle0208
import PackedBundle0204
import PackedBundle0197
import PackedBundle0137Part1
import PackedBundle0171
import PackedBundle0131Part1
import Lvm6P17Memo
import PackedBundle0146
import PackedBundle0209
import PackedBundle0205
import PackedBundle0202
import PackedBundle0152
import PackedBundle0078Part1
import PackedBundle0183Part1
import PackedBundle0200
import PackedBundle0154
import PackedBundle0154Part3

section ScopeLvm6QDCompose
-- New for lvm6 (WP CD). The typed family composed: the node circuit's re-execution of the child's
-- whole `typedProgE` (zerocheck, wiring, A23 with the tie) from the three HARs, with the returned
-- claims in terms of the gadgets' cells.


/-!
# The typed phases composed (`ty6`, `ty6_har`)

`ty6 Ti pubC ain yIn own ownY a gate` runs `zero6`, `wire6`, `qacc6` on the lanes
`layItems tyItems a` (each phase from the previous one's `layEnd`). **`ty6_har`**:
with the gate on, where the rows and gated assertions hold, (i) the child's `accOut` is the
node's `accIn` cells (the tie), and (ii) under the promise `Φ_Q(own) = ownY`, Y1's `typedProgE Ti L
pw (ain, yIn)` returns on every matching event list with grinds passing, and its claims are
`typedClaimsE` of the gadgets' cells.
-/

set_option autoImplicit false

namespace Lvm6.QD

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed
open Lvm6 (Item rep rnd)
open Lvm6.QK
open Lvm6.Ty (TInst6 typedProgE typedClaimsE zeroProgE wireProgE accProgE phiVarsE PhiQE)

variable {c : Ctx} {M : Mem}

/-! ## Shapes of the gadgets' outputs -/

theorem hs_bind_t {α β : Type} {m : BM α} {f : α → BM β} {P : β → Prop} (hf : ∀ a, Hs c M (f a) P) :
    Hs c M (m >>= f) P := hs_bind (P := fun _ ↦ True) (fun _ _ ↦ trivial) fun a _ ↦ hf a

theorem hs_eqRounds6_len : ∀ (q : ℕ) (value : C2) (rs : List C2),
    Hs c M (eqRounds6 q value rs) (fun o ↦ o.2.length = rs.length)
  | _, _, [] => hs_pure rfl
  | q, value, r :: rs => hs_bind_t fun rc ↦ hs_bind (hs_eqRounds6_len (q + 14) rc.2 rs) fun res hres ↦
      hs_pure (by simp [hres])

/-- The zerocheck's `A, B, C` cells. -/
def abcC (a : ℕ) : List C2 := [ld2 (zAbc a), ld2 (zAbc a + 2), ld2 (zAbc a + 4)]

theorem hs_zero6_shape (a : ℕ) (gate : Cell) :
    Hs c M (zero6 a gate) (fun o ↦ o.abc = abcC a ∧ o.rx.length = xVars) := by
  unfold zero6
  refine hs_bind_t fun z ↦ hs_bind (hs_eqRounds6_len _ z (tauC a)) fun rf hrf ↦ ?_
  refine hs_bind_t fun _ ↦ hs_bind_t fun _ ↦ hs_bind_t fun _ ↦ hs_pure ⟨rfl, ?_⟩
  simpa [tauC] using hrf

/-- The wiring's matrix-value and region-value cells. -/
def vsC (a : ℕ) : List C2 := (List.range 4).map fun i ↦ ld2 (a + 304 + 2 * i)

def rvC (a : ℕ) : List C2 := (List.range 4).map fun i ↦ ld2 (a + 312 + 2 * i)

theorem hs_wire6_shape (Ti : TInst6) (pubC : ℕ → Cell) (v : List C2) (a : ℕ) (gate : Cell) :
    Hs c M (wire6 Ti pubC v a gate) (fun o ↦ o.vs = vsC a ∧ o.rv = rvC a ∧ o.ry.length = yVars) := by
  unfold wire6
  refine hs_bind_t fun _ ↦ hs_bind_t fun _ ↦ hs_bind_t fun _ ↦ hs_bind_t fun _ ↦ hs_bind_t fun _ ↦ ?_
  refine hs_bind (hs_sc2 yVars (a + 10) _) fun rf hrf ↦ ?_
  have hl : rf.1.length = yVars := by rw [hrf.1]; simp [sc2Ans]
  repeat refine hs_bind_t fun _ ↦ ?_
  exact hs_pure ⟨rfl, rfl, hl⟩

theorem hsA_and {α : Type} {m : BM α} {P Q : α → Prop} (h1 : HsA c M m P) (h2 : HsA c M m Q) :
    HsA c M m fun o ↦ P o ∧ Q o := fun p hh ha ↦ ⟨h1 p hh ha, h2 p hh ha⟩

/-! ## The composed gadget -/

/-- The phases' first lanes. -/
def aW (a : ℕ) : ℕ := layEnd zeroItems a
def aA (a : ℕ) : ℕ := layEnd wireItems (aW a)

/-- What the composed gadget hands on. -/
structure TyOutC where
  zero : ZeroOutC
  wire : WireOutC

/-- **The typed phases in the node circuit.** -/
def ty6 (Ti : TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (a : ℕ)
    (gate : Cell) : BM TyOutC :=
  zero6 a gate >>= fun zo ↦ wire6 Ti pubC zo.abc (aW a) gate >>= fun wo ↦
    qacc6 Ti.Q Ti.lay ain yIn (zo.rx ++ wo.ry) wo.vs own ownY (aA a) gate >>= fun _ ↦
      pure ⟨zo, wo⟩

/-- **The typed phases composed** (CD-1, CD-2, CD-4 along `typedProgE`). -/
theorem ty6_har (Ti : TInst6) (hok : Ti.Ok) (hlay : TyLayOk Ti) (L : Lvm.M3.Lay) (pubC : ℕ → Cell)
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (hain : ain.length = phiVarsE)
    (hown : own.length = phiVarsE) (a : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (ty6 Ti pubC ain yIn own ownY a gate) fun o ↦
      accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M (aA a) 2) ((o.zero.rx ++ o.wire.ry).map (ev2 M))
          (scal M (aA a + 20) (phiVarsE + 1)) (ev2 M (ld2 (aA a + 20 + 2 * (phiVarsE + 1) + 1))) =
        (own.map (ev2 M), ev2 M ownY) ∧
      (PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY →
        Runs M (layItems tyItems a)
          (typedProgE Ti L (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn))
          (fun out ↦ out = typedClaimsE Ti (o.wire.ry.map (ev2 M)) (o.wire.rv.map (ev2 M)))) := by
  unfold ty6
  refine hsA_bind (hsA_and (zero6_har a gate c M hg) (hsA_of_hs (hs_zero6_shape a gate))) fun zo hzo ↦ ?_
  obtain ⟨hZ, habc, hrx⟩ := hzo
  refine hsA_bind (hsA_and (wire6_har Ti hok hlay pubC zo.abc (by rw [habc]; rfl) (aW a) gate c M hg)
    (hsA_of_hs (hs_wire6_shape Ti pubC zo.abc (aW a) gate))) fun wo hwo ↦ ?_
  obtain ⟨hW, hvs, hrv, hry⟩ := hwo
  refine hsA_bind (qacc6_har Ti.Q Ti.lay ain yIn (zo.rx ++ wo.ry) wo.vs own ownY hain
    (by simp [hrx, hry]) (by rw [hvs]; rfl) hown (aA a) gate c M hg) fun _ hA ↦ hsA_pure ⟨hA.1, fun hP ↦ ?_⟩
  have hl : layItems tyItems a = layItems zeroItems a ++ (layItems wireItems (aW a) ++
      (layItems accItems (aA a) ++ [])) := by
    simp only [tyItems, layItems_append, layEnd_append, List.append_assoc, List.append_nil, aW, aA]
  rw [hl]
  unfold typedProgE
  refine runs_bind' rfl hZ fun z hz ↦ ?_
  rw [hz.2]
  refine runs_bind' rfl hW fun w hw ↦ ?_
  have hA' : Runs M (layItems accItems (aA a)) (accProgE Ti.Q Ti.lay (ev2 M yIn) (ain.map (ev2 M))
      ((zo.rx ++ wo.ry).map (ev2 M)) (wo.vs.map (ev2 M))) (fun _ ↦ True) := fun hpw evs he ↦
    ⟨(), hA.2 hP hpw evs he, trivial⟩
  rw [hz.1, hw.1, hw.2.1, ← List.map_append]
  refine runs_bind' (l₂ := []) rfl hA' fun _ _ ↦ runs_pure ?_
  rw [hw.2.2]

end Lvm6.QD

end ScopeLvm6QDCompose

section ScopeLvm6VTwTTy
-- New for lvm6 (WP-TWT): fast twins of Y1's typed parts at `E2` (`zeroProgE`, `wireProgE`, `relayProgE`,
-- `accProgE`), under CD's layout (`TyLayOk`: `virt` and the relayout kernel as products of `eq`s, `virt_eq` and
-- `relayKern_eq`) and with `Φ_Q` off its table (`Lvm6VTwTPhi`).




/-!
# Fast twins: zerocheck, wiring, relayout, A23

* `tw_require` (a final `require`).
* **`tw_zero`**: `zeroProgE` (20 ground coordinates, 20 equality-mode rounds, `A, B, C`, the check).
* `virtF`, `toE2_virtF` (`virt_eq` in the word field: one `eq` table over 10 coordinates, the `PUB` words by `mulK`);
  **`tw_wire`** (with `|r_y| = 21` on the fast value).
* `kernF`, **`tw_relay`** (`relayKern_eq`: `eq(r_y^{≥R}, bs/2^R)·eqEval(r_y^{<R}, r)`, with `|r| = R = relayRounds`,
  18 at `P17`).
* `lineF`, `hEvalF`, `yOwnF` and their maps; **`tw_acc`**: A23 with `Φ_Q` from any evaluator `ev` with
  `PhiOk ev Q lay` (`phiFast (mkPhiTab (entsE Q lay))` is one, `phiOk_mk`; `phiCov` with its check another).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 zeroProgE wireProgE accProgE virtE wBatchE wGE lineE hEvalE yOwnE
  PhiQE PhiQFE entsE gTau gZero gGamma gWire gKappa gT selBitsE phiVarsE)
open Lvm6.QD (TyLayOk pubBase onesOf)
open Finset

/-! ## A final check -/

theorem tw_require (c : Prop) [Decidable c] (fc : Bool) (hc : c ↔ fc = true) :
    TwinF (fun _ : Unit => ()) (VerifierProgram.require c) (VF.guard fc (VF.pure ())) := by
  intro π tr
  by_cases h : fc = true
  · have e : VerifierProgram.require c = pure () := by
      rw [VerifierProgram.require, if_pos (hc.mpr h)]; rfl
    rw [e]
    show Option.Rel _ (if fc then VF.pure () π tr else none) _
    rw [if_pos h]
    exact tw_pure (d := fun _ : Unit => ()) rfl π tr
  · have e : VerifierProgram.require c = VerifierProgram.fail := by
      rw [VerifierProgram.require, if_neg (fun h' => h (hc.mp h'))]
    rw [e, replayP_fail]
    show Option.Rel _ (if fc then VF.pure () π tr else none) none
    rw [if_neg h]
    exact Option.Rel.none

/-- `tw_guard` for any relation. -/
theorem tw_guardG {α β : Type} {R : ByteArray → β → α → Prop} (c : Prop) [Decidable c] (fc : Bool)
    (hc : c ↔ fc = true) {k : VerifierProgram α} {fk : VF β} (hk : Twin R k fk) :
    Twin R (VerifierProgram.require c >>= fun _ => k) (VF.guard fc fk) := by
  intro π tr
  by_cases h : fc = true
  · have e : (VerifierProgram.require c >>= fun _ => k) = k := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_pos (hc.mpr h)]
      rfl
    rw [e]
    show Option.Rel _ (if fc then fk π tr else none) _
    rw [if_pos h]
    exact hk π tr
  · have e : (VerifierProgram.require c >>= fun _ => k) = VerifierProgram.fail := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_neg (fun h' => h (hc.mp h'))]
      rfl
    rw [e, replayP_fail]
    show Option.Rel _ (if fc then fk π tr else none) none
    rw [if_neg h]
    exact Option.Rel.none

theorem lsumR {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsumR f n, sum_range_succ]; simp

theorem map_ofE2_toE2 (x : List FE2) : (x.map FE2.toE2).map FE2.ofE2 = x := by
  rw [List.map_map]; exact List.map_id'' (fun y => FE2.ofE2_toE2 y) x

theorem map_tofE2_toE2 (x : List FE2) : (x.map FE2.toE2).map Lvm.Typed.ofE2 = x := by
  rw [List.map_map]; exact List.map_id'' (fun _ => rfl) x

/-! ## Zerocheck -/

/-- **Fast `zeroProgE`.** -/
def fZero : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau xVars) fun τ => VF.bind (fSumcheck gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 3) fun v =>
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))

/-- The decoding of a pair of lists. -/
def l2D (r : List FE2 × List FE2) : List E2 × List E2 := (r.1.map FE2.toE2, r.2.map FE2.toE2)

theorem tw_zero : TwinF l2D zeroProgE fZero := by
  unfold zeroProgE fZero
  refine tw_bind (tw_e2Samples _ _) fun τ => ?_
  have h := tw_sumcheck gZero 3 (τ.map some) 0
  rw [toE2_zero', List.map_map, show (Option.map FE2.toE2 ∘ some) = (some ∘ FE2.toE2) from rfl,
    ← List.map_map] at h
  refine tw_bind h fun rf => tw_bind (tw_e2Reads 3) fun v => tw_guard _ _ ?_ (tw_pure rfl)
  simp only [scD, ← toE2_getD, ← toE2_mul', ← toE2_add']
  exact toE2_eq_iff _ _

/-! ## Wiring -/

/-- `wBatchE` in the word field. -/
def wBatchF (γ : FE2) (v : List FE2) : FE2 := v.getD 0 0 + γ * v.getD 1 0 + γ ^ 2 * v.getD 2 0

/-- `wGE` in the word field. -/
def wGF (γ : FE2) (vs : List FE2) : FE2 := vs.getD 0 0 + γ * vs.getD 1 0 + γ ^ 2 * (vs.getD 2 0 + vs.getD 3 0)

theorem toE2_wBatchF (γ : FE2) (v : List FE2) : FE2.toE2 (wBatchF γ v) = wBatchE (FE2.toE2 γ) (v.map FE2.toE2) := by
  simp only [wBatchF, wBatchE, ← coe_tE, map_add, map_mul, map_pow, map_getD]

theorem toE2_wGF (γ : FE2) (v : List FE2) : FE2.toE2 (wGF γ v) = wGE (FE2.toE2 γ) (v.map FE2.toE2) := by
  simp only [wGF, wGE, ← coe_tE, map_add, map_mul, map_pow, map_getD]

/-- **`virt(r_y)` in the word field** (CD's layout): `eq(r_y^{≥10}, pb/2^10)·Σ_j eq(r_y^{<10}, j)·pw(pb + j)` plus
the `1` regions' selectors. -/
def virtF (Ti : TInst6) (pw : ℕ → FK) (ry : List FE2) : FE2 :=
  let pb := pubBase Ti
  let t := eqKernelAF (ry.take 10)
  eqAtF (ry.drop 10) (pb / 2 ^ 10) * sumF ((List.range (2 ^ 10)).map fun j => FE2.mulK (t.getD j 0) (pw (pb + j))) +
    sumF ((onesOf Ti).map fun R => eqAtF (ry.drop R.log) (R.base / 2 ^ R.log))

theorem toE2_virtF {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (pw : ℕ → FK) (ry : List FE2)
    (hry : ry.length = yVars) : FE2.toE2 (virtF Ti pw ry) = virtE Ti pw (ry.map FE2.toE2) := by
  rw [Lvm6.QD.virt_eq hok hlay pw _ (by simp [hry])]
  have ht : (ry.take 10).length = 10 := by simp [hry, yVars]
  have key : ∀ j < 2 ^ 10, FE2.toE2 (FE2.mulK ((eqKernelAF (ry.take 10)).getD j 0) (pw (pubBase Ti + j))) =
      eqAtF ((ry.map FE2.toE2).take 10) j * Lvm6.Mb.kG (pw (pubBase Ti + j)) := by
    intro j hj
    rw [FE2.toE2_mulK, ← FE2.toE2_ofK, eqKernelAF_getD, if_pos (by rw [ht]; exact hj), toE2_eqAtF, List.map_take]
    rfl
  simp only [virtF]
  rw [toE2_add', toE2_mul', toE2_eqAtF, toE2_sumF, toE2_sumF, sumF_eq_sum, sumF_eq_sum, List.map_map, List.map_map,
    lsumR, List.map_drop]
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun j hj => ?_)) ?_
  · exact key j (Finset.mem_range.mp hj)
  · refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
    simp only [Function.comp_apply, toE2_eqAtF, List.map_drop]

/-- **Fast `wireProgE`.** -/
def fWire (Ti : TInst6) (pw : ℕ → FK) (v : List FE2) : VF (List FE2 × List FE2 × List FE2) :=
  VF.bind (fE2Sample gGamma) fun γ =>
  VF.bind (fSumcheck gWire (wBatchF γ v) 3 (List.replicate yVars none)) fun rf =>
  VF.bind (fE2Reads 4) fun vs => VF.bind (fE2Reads 4) fun rv =>
  VF.guard (decide (rf.2 = wGF γ vs * (sumF rv + virtF Ti pw rf.1))) (VF.pure (rf.1, vs, rv))

/-- The decoding of three lists. -/
def l3D (r : List FE2 × List FE2 × List FE2) : List E2 × List E2 × List E2 :=
  (r.1.map FE2.toE2, r.2.1.map FE2.toE2, r.2.2.map FE2.toE2)

theorem tw_wire {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (pw : ℕ → FK) (v : List FE2) :
    TwinP (fun r => r.1.length = yVars) l3D (wireProgE Ti pw (v.map FE2.toE2)) (fWire Ti pw v) := by
  unfold wireProgE fWire
  refine tw_bindG (tw_e2Sample _) fun γ => ?_
  beta_reduce
  rw [← toE2_wBatchF]
  refine twP_bind (tw_sumcheckPlainL _ _ _ _) fun rf hrf => tw_bindG (tw_e2Reads 4) fun vs =>
    tw_bindG (tw_e2Reads 4) fun rv => ?_
  refine tw_guardG _ _ ?_ (twP_pure (P := fun r : List FE2 × List FE2 × List FE2 => r.1.length = yVars) rfl hrf)
  simp only [scD]
  rw [← toE2_virtF hok hlay pw _ hrf, ← toE2_wGF, ← toE2_sumF, ← toE2_add', ← toE2_mul']
  exact toE2_eq_iff _ _

/-! ## A23 -/

/-- `lineE` in the word field. -/
def lineF (a b : List FE2) (t : FE2) : List FE2 := List.zipWith (fun x y => x + t * (x + y)) a b

/-- `hEvalE` in the word field. -/
def hEvalF (hs : List FE2) (t : FE2) : FE2 := hs.foldr (fun c acc => c + t * acc) 0

/-- `yOwnE` in the word field. -/
def yOwnF (vs κ : List FE2) : FE2 := dotF (eqKernelF κ) vs

theorem map_lineF (a b : List FE2) (t : FE2) :
    (lineF a b t).map FE2.toE2 = lineE (a.map FE2.toE2) (b.map FE2.toE2) (FE2.toE2 t) := by
  simp only [lineF, lineE, List.map_zipWith, List.zipWith_map, ← coe_tE, map_add, map_mul]

theorem toE2_hEvalF (hs : List FE2) (t : FE2) : FE2.toE2 (hEvalF hs t) = hEvalE (hs.map FE2.toE2) (FE2.toE2 t) := by
  unfold hEvalF hEvalE
  induction hs with
  | nil => rfl
  | cons c hs ih => simp only [List.foldr_cons, List.map_cons, toE2_add', toE2_mul', ih]

theorem toE2_yOwnF (vs κ : List FE2) : FE2.toE2 (yOwnF vs κ) = yOwnE (vs.map FE2.toE2) (κ.map FE2.toE2) := by
  simp only [yOwnF, yOwnE, ← coe_tE, map_dotF, map_eqKernelF]

/-- **`ev` computes `Φ_Q`** (an evaluator: `phiFast tab`, `phiCov tab`). -/
def PhiOk (ev : List FE2 → FE2) (Q : Program) (lay : Lay) : Prop := ∀ pt, ev pt = PhiQFE Q lay pt

theorem phiOk_mk (Q : Program) (lay : Lay) : PhiOk (phiFast (mkPhiTab (entsE Q lay))) Q lay := phiFast_eq Q lay

/-- The flag of A23's three checks. -/
def accFlag (ev : List FE2 → FE2) (yIn : FE2) (a rxy vs κ hs : List FE2) (t : FE2) : Bool :=
  decide (hEvalF hs 0 = yIn) && decide (hEvalF hs 1 = yOwnF vs κ) &&
    decide (ev (lineF a (κ ++ rxy) t) = hEvalF hs t)

/-- **Fast `accProgE`.** -/
def fAcc (ev : List FE2 → FE2) (yIn : FE2) (a rxy vs : List FE2) : VF Unit :=
  VF.bind (fE2Samples gKappa selBitsE) fun κ => VF.bind (fE2Reads (phiVarsE + 1)) fun hs =>
  VF.bind (fE2Sample gT) fun t => VF.guard (accFlag ev yIn a rxy vs κ hs t) (VF.pure ())

theorem tw_acc {Q : Program} {lay : Lay} {ev : List FE2 → FE2} (htab : PhiOk ev Q lay) (yIn : FE2) (a rxy vs : List FE2) :
    TwinF (fun _ : Unit => ()) (accProgE Q lay (FE2.toE2 yIn) (a.map FE2.toE2) (rxy.map FE2.toE2) (vs.map FE2.toE2))
      (fAcc ev yIn a rxy vs) := by
  unfold accProgE fAcc
  refine tw_bind (tw_e2Samples _ _) fun κ => tw_bind (tw_e2Reads _) fun hs => tw_bind (tw_e2Sample _) fun t => ?_
  refine tw_require _ _ ?_
  rw [← List.map_append, ← map_lineF, Lvm6.Ty.PhiQE, map_tofE2_toE2, ← htab, ← toE2_zero', ← toE2_one',
    ← toE2_hEvalF, ← toE2_hEvalF, ← toE2_hEvalF, ← toE2_yOwnF]
  simp only [accFlag, Bool.and_eq_true, decide_eq_true_eq, FE2.toE2_injective.eq_iff, and_assoc]

end Lvm6.V

end ScopeLvm6VTwTTy

section ScopeLvm6QKSpHead
-- New for lvm6 (WP CB). CB-2's front: the sponge caller's reads before the layers (§T caller,
-- §6.3 rows 6–7) and leanVM's first claim at the sponge's instance point, with the HAR.


/-!
# The sponge caller's head (generator and HAR)

* **`spHeadProg h`**: `spCaller6 h`'s reads up to the layers: `r` (`h` ground draws `G(1)`), the
  25 output scalars `v`, `r_seg :: r_lane` (`G(3) D(5)`), `c_st`; `spCaller6_head`: `spCaller6 h`
  is `spHeadProg h` followed by `spRest h`.
* **`spHeadG h a`**: the gadget (lanes from `a`): the `eq` table of `r_lane` (62 products), the first
  claim's value `c_st + r_seg·Σ_{ℓ<25} eq(r_lane, ℓ)·v_ℓ` (26) and `μ = eq(r₀ … r₃, ·)` (30).
* **`spHead_runs`**: the cells represent the reads and `firstClaimSF Shape.v1 r [r_seg] r_lane v c_st`.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

variable {c : Ctx} {M : Mem}

/-- The sponge head's raw values: `r`, `v`, `r_seg ++ r_lane`, `c_st`. -/
abbrev SpHeadV : Type := List E2 × List E2 × List E2 × E2

/-- The lane after `r`. -/
def sA1 (h a : ℕ) : ℕ := a + 10 * h
/-- The lane after `v`. -/
def sA2 (h a : ℕ) : ℕ := sA1 h a + 50

/-- **What the sponge head gadget hands on.** -/
structure SpHeadC where
  r : List C2
  v : List C2
  sl : List C2
  cst : C2
  lanes : List C2
  mu : List C2
  value : C2

/-! ## Multi-segment (`D = 3, S = 8`, `G(4) D(7)`) sponge head -/

/-- **`KB.spCaller6Multi`'s reads up to the 3 layers.** -/
def spHeadProgMulti (h : ℕ) : VerifierProgram SpHeadV :=
  e2Samples gC1 h >>= fun r ↦ e2Reads 25 >>= fun v ↦ gPoint Lvm6.KB.gSegB 7 >>= fun sl ↦ e2Read >>= fun cst ↦
  pure (r, v, sl, cst)

/-- The rest of `KB.spCaller6Multi` after its head. -/
def spRestMulti (h : ℕ) (x : SpHeadV) : VerifierProgram SpOut :=
  Lvm6.KB.layers6Multi h (List.range 3)
    (Lvm6.KB.firstClaimB x.1 (x.2.2.1.take 3) (x.2.2.1.drop 3) x.2.1 x.2.2.2) >>= fun claim ↦
  sumcheckE2 gC2 x.2.2.2 3 (List.replicate 8 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (Lvm6.KB.midWtB (x.2.2.1.take 3) (x.2.2.1.drop 3) om.1 * cout = om.2) >>= fun _ ↦
  Lvm6.KB.spongeEnd6Multi h claim >>= fun en ↦
  pure (x.1, x.2.1, (⟨x.2.2.1, x.2.2.2, claim, om.1, cout⟩, en))

/-- **`KB.spCaller6Multi h` is its head followed by the rest.** -/
theorem spCaller6Multi_head (h : ℕ) : Lvm6.KB.spCaller6Multi h = spHeadProgMulti h >>= spRestMulti h := by
  simp only [Lvm6.KB.spCaller6Multi, Lvm6.KB.spongeCore6Multi, Lvm6.KB.kHead6Multi, spHeadProgMulti,
    spRestMulti, bind_assoc, pure_bind]

/-- The items of the multi-segment sponge head. -/
def spHeadItemsMulti (h : ℕ) : List Item := rep h [.G 1] ++ ([.E 25] ++ ([.G 4, .D 7] ++ [.E 1]))

/-- The lane of `c_st` after `G(4) D(7)` (`10 + 9 * 7 = 73` lanes after `sA2`). -/
def sA3Multi (h a : ℕ) : ℕ := sA2 h a + 73

/-- The values the multi-segment sponge head reads, from the stream. -/
def spHeadValsMulti (M : Mem) (h a : ℕ) : SpHeadV :=
  (gdraws M a h, scal M (sA1 h a) 25, ev2 M (ld2 (sA2 h a + 1)) :: draws M (sA2 h a + 10) 7,
    ev2 M (ld2 (sA3Multi h a)))

theorem runs_spHeadMulti (M : Mem) (h a : ℕ) :
    Runs M (layItems (spHeadItemsMulti h) a) (spHeadProgMulti h) (· = spHeadValsMulti M h a) := by
  unfold spHeadItemsMulti spHeadProgMulti
  simp only [layItems_append, layEnd_repG]
  refine runs_bind (runs_e2Samples M (by norm_num) h a) fun r hr ↦ runs_bind (runs_e2Reads' M 25 _)
    fun v hv ↦ runs_bind (runs_gPoint M (by norm_num) _ _) fun sl hsl ↦ ?_
  rw [show ∀ x, layItems [V.Item.E 1] x = layItems [V.Item.E 1] x ++ [] from fun _ ↦ (List.append_nil _).symm]
  refine runs_bind (runs_e2Read' M _) fun cst hcst ↦ runs_pure ?_
  rw [hr, hv, hsl, hcst]
  rfl

/-- **The multi-segment sponge head gadget** for `2^h` rows, lanes from `a`. -/
def spHeadGMulti (h a : ℕ) : BM SpHeadC :=
  let r := (List.range h).map fun i ↦ ld2 (a + 1 + 10 * i)
  let v := (List.range 25).map fun i ↦ ld2 (sA1 h a + 2 * i)
  let sl := ld2 (sA2 h a + 1) :: (List.range 7).map fun i ↦ ld2 (sA2 h a + 10 + 9 * i)
  let cst := ld2 (sA3Multi h a)
  g2Zero cst >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] (sl.drop 3) >>= fun lanes ↦
  g2EqTab z [one] (sl.take 3) >>= fun segs ↦
  g2Dot z ((lanes.take 25).zip v) >>= fun dot ↦
  g2Mul (segs.getD 7 z) dot cst >>= fun value ↦
  pure ⟨r, v, sl, cst, lanes, [], value⟩

/-- **The multi-segment sponge head gadget's cells represent the head's values and `KB.firstClaimB`.** -/
def SpHeadRepMulti (M : Mem) (o : SpHeadC) (x : SpHeadV) : Prop :=
  o.r.map (ev2 M) = x.1 ∧ o.v.map (ev2 M) = x.2.1 ∧ o.sl.map (ev2 M) = x.2.2.1 ∧ ev2 M o.cst = x.2.2.2 ∧
    o.lanes.map (ev2 M) = eqKernelF (x.2.2.1.drop 3) ∧
    o.mu.map (ev2 M) = (Lvm6.KB.firstClaimB x.1 (x.2.2.1.take 3) (x.2.2.1.drop 3) x.2.1 x.2.2.2).mu ∧
    ev2 M o.value = (Lvm6.KB.firstClaimB x.1 (x.2.2.1.take 3) (x.2.2.1.drop 3) x.2.1 x.2.2.2).value

/-- **The multi-segment sponge head gadget re-executes the head of `KB.spCaller6Multi`.** -/
theorem spHeadMulti_runs (h a : ℕ) :
    Hs c M (spHeadGMulti h a) fun o ↦
      Runs M (layItems (spHeadItemsMulti h) a) (spHeadProgMulti h) (SpHeadRepMulti M o) := by
  unfold spHeadGMulti
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2One z) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  refine hs_bind (hs_g2EqTab hz [one] _) fun lanes hlanes ↦
    hs_bind (hs_g2EqTab hz [one] _) fun segs hsegs ↦
    hs_bind (hs_g2Dot _ _) fun dot hdot ↦
    hs_bind (hs_g2Mul _ _ _) fun value hvalue ↦
      hs_pure (runs_mono (runs_spHeadMulti M h a) fun x hx ↦ ?_)
  subst hx
  have hlan := eqTab_ev2 hone _ hlanes
  have hseg := eqTab_ev2 hone _ hsegs
  have hsl : (ld2 (sA2 h a + 1) :: List.map (fun i ↦ ld2 (sA2 h a + 10 + 9 * i))
      (List.range 7)).map (ev2 M) = (spHeadValsMulti M h a).2.2.1 := by
    simp [spHeadValsMulti, draws, List.map_map]
  have hv : (List.map (fun i ↦ ld2 (sA1 h a + 2 * i)) (List.range 25)).map (ev2 M) =
      scal M (sA1 h a) 25 := by simp [scal, List.map_map]
  have hr : (List.map (fun i ↦ ld2 (a + 1 + 10 * i)) (List.range h)).map (ev2 M) = gdraws M a h := by
    simp [gdraws, List.map_map]
  refine ⟨hr, hv, hsl, rfl, ?_, rfl, ?_⟩
  · rw [hlan, List.map_drop, hsl]
  · have hseg7 : ev2 M (segs.getD 7 z) = (eqKernelF ((spHeadValsMulti M h a).2.2.1.take 3)).getD 7 0 := by
      rw [← hsl, ← List.map_take, ← hseg, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map]
      cases segs[7]? <;> simp [ev2, hz]
    rw [ev2, hvalue, FE2.toE2_add, FE2.fe2_mul_eq, hdot, hz, zero_add, ev2_sum, List.map_map]
    simp only [Lvm6.KB.firstClaimB, dotF]
    rw [foldl_add_eq_sum, zero_add]
    have hm : (FE2.toE2 ∘ fun e : C2 × C2 ↦ C2.val M e.1 * C2.val M e.2) =
        fun e ↦ ev2 M e.1 * ev2 M e.2 := by
      funext e; simp [ev2, FE2.fe2_mul_eq]
    rw [hm, zip_map_mul, List.map_take, hlan, List.map_drop, hsl, hv,
      show FE2.toE2 ((segs.getD 7 z).val M) = ev2 M (segs.getD 7 z) from rfl, hseg7]
    rw [add_comm]
    rfl

end Lvm6.QK

end ScopeLvm6QKSpHead

section ScopeLvm6QKWire
-- New for lvm6 (WP CB, CB-4). The node's sponge block as a sponge table: from K1's `OutRel 13 25`
-- and the sponge link over CB-3's rows (`rowsBK2 B 7567 8032`), the trace digest of the child's
-- stream (with CA's `LaneLink6` and padding) and `Q_sig`'s two `KS` hypotheses (`SigKSin` for `σ'`,
-- `SigKSinC` for `σ_leaf`). Season 1's parked `traceDigest_of_goodKP`/`sigKSin_of_goodKP`, re-instantiated.







/-!
# CB-4: the sponge row map and what it proves

The node's sponge block has `2^13` rows (FORMAT6 v2.5.1 §T): the split is `7,168 = 2^13 − 2^10`
(`xl = 10`); rows `i < 7,168` absorb stream words `17 i … 17 i + 16` (`M`), rows from it absorb
`X` (`σ'`'s walk at `X` rows `0 … 448`, `σ_leaf`'s at `512 … 911`). The continuation rows are
`rowsBK2 B K₁ K₂` with `K₁ = 7,567` (`σ'`'s key leaf, `X` rows `399 … 430`) and `K₂ = 8,032`
(`σ_leaf`'s, `X` rows `864 … 895`, `nStepRowsC = 352`).

* **`spongeRel6`**: `OutRel` and `SpongeLink` give season 1's `SpongeRel` (`cont i = [i ∈ rows]`).
* **`blocks_P18`** (in `Lvm6P18Park` since INT11): at `P18` (FORMAT6 v2.5.2, `qS = 4,349`) the stream hashes `L = 544,152`
  bytes in `B = 4,002` blocks (kernel `decide` over CA's plan of WP-S's `sched6`); **`blocks_P17`**: at the
  node's shape `P17` (FORMAT6 v2.6, `qS = 4,106`), `L = 518,928` bytes in `B = 3,217` blocks.
* **`traceDigest6`**: rows `0 … B − 1`, `B = nBlk (hashedLen6 P) ≤ 7,168`, output the child's
  trace digest `traceDigest (decode6 P ws)` at row `B − 1`.
* **`sigKSin6`**, **`sigKSinC6`**: with `Q_sig`'s input arrays holding `X`'s rows and its digest
  cells holding the output lanes of the matching rows, `SigKSin I v` and `SigKSinC Il v` hold.
-/

set_option autoImplicit false

namespace Lvm6.QK.W

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.QSig Lvm.KG Lvm6.Q
open LeanVM.Parameters LeanVM.Protocol

/-! ## The rows -/

theorem split6 : ksSplitN 12 10 = 3072 := by decide

theorem nStepRowsC_eq : nStepRowsC = 352 := by decide

/-- **The node's continuation rows**: the trace `[1, B)`, `σ'`'s key leaf, `σ_leaf`'s key leaf. -/
theorem mem_rows6 {B i : ℕ} :
    i ∈ rowsBK2 B 3471 3936 ↔ (1 ≤ i ∧ i < B) ∨ (3472 ≤ i ∧ i < 3503) ∨ (3937 ≤ i ∧ i < 3968) := by
  simp only [rowsBK2, Lvm.Q2.rowsBK, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) <;> omega
  · rintro (h | h | h)
    · exact Or.inl (Or.inl ⟨i - 1, by omega, by omega⟩)
    · exact Or.inl (Or.inr ⟨i - 3472, by omega, by omega⟩)
    · exact Or.inr ⟨i - 3937, by omega, by omega⟩

/-- **`B` at `P17`** (Strike 2B: `M = 22` zero-midstate tree + zero-RMFE multi-segment sponge, `lv = [2, 2, 2]`). -/
theorem blocks_P17 : hashedLen6 (planOf Lvm6.P17) = 401688 ∧
    Lvm.KSponge.nBlk (hashedLen6 (planOf Lvm6.P17)) = 2954 := by
  rw [Lvm6.planOf_P17_eq]
  decide +kernel

/-- **K1's sponge relations are a sponge table.** -/
theorem spongeRel6 {ks : ℕ → K} {Yl msg : ℕ → ℕ → K} {rows : List ℕ} (hout : OutRel 12 25 ks Yl)
    (hlink : SpongeLink 12 rows ks (fun i l ↦ Yl l i) msg) (h0 : 0 ∉ rows) :
    SpongeRel 12 ks (fun i l ↦ Yl l i) msg (fun i ↦ decide (i ∈ rows)) where
  out i hi l hl := hout l hl i hi
  link i hi l hl := by simpa using hlink i hi l hl
  cont0 := by simpa using h0

/-! ## The trace digest -/

theorem byteW_lane6 (x : K) {k : ℕ} (hk : k < 8) :
    (x.lane >>> (8 * k).toUInt64).toUInt8 = (x.toBitVec.toNat / 256 ^ k).toUInt8 :=
  Lvm.Wots.byteW_toNat _ hk

/-- **Byte `p` of the stream is byte `p mod 136` of row `p / 136`** (below the split). -/
theorem msgBytes_stream6 {M X : ℕ → ℕ → K} {ws : List Word}
    (hM : ∀ i < 3072, ∀ l < 17, (M i l).toBitVec.toNat = lw ws (17 * i + l)) {p : ℕ} (hp : p / 136 < 3072) :
    msgBytes (ksMsg 3072 M X) (p / 136) (p % 136) = (wordsBytes ws).getD p 0 := by
  have hl : p % 136 / 8 < 17 := by omega
  have hb : p % 136 % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have e1 : p = 8 * (17 * (p / 136) + p % 136 / 8) + p % 136 % 8 := by omega
  conv_rhs => rw [e1]
  rw [byte_of_lane _ _ _ hb, toUInt8_mod, ← hM _ hp _ hl]
  simp only [msgBytes, ksMsg, if_pos hp]
  exact byteW_lane6 _ hb

theorem padAt_eq6 (L p : ℕ) : Lvm.QLink.padAt L p = Lvm.KSponge.padAt L p := rfl

theorem nBlk_eq6 (L : ℕ) : Lvm.QLink.nBlk L = Lvm.KSponge.nBlk L := rfl

/-- **CB-4, the trace digest**: row `B − 1` of the node's sponge block outputs the child's trace
digest. -/
theorem traceDigest_of_stream6 {B : ℕ} (hB : B ≤ 3072) {ks : ℕ → K} {Yl M X : ℕ → ℕ → K}
    (hout : OutRel 12 25 ks Yl)
    (hlink : SpongeLink 12 (rowsBK2 B 3471 3936) ks (fun i l ↦ Yl l i) (ksMsg 3072 M X))
    {len : ℕ} {ws : List Word} {tr : Trace}
    (hS' : (wordsBytes ws).take len = tagTrace :: traceBytes tr)
    (hsz : len ≤ (wordsBytes ws).length) (hpad : PadOkB (wordsBytes ws) len)
    (hBL : B = Lvm.KSponge.nBlk (len))
    (hM : ∀ i < 3072, ∀ l < 17, (M i l).toBitVec.toNat = lw ws (17 * i + l)) :
    Lvm.KSponge.stDigest (yState (fun i l ↦ Yl l i) (B - 1)) = traceDigest (tr) := by
  have hnb : Lvm.KSponge.nBlk (len) = len / 136 + 1 := rfl
  have H := spongeRel6 hout hlink (by rw [mem_rows6]; omega)
  have hin : ∀ i, 0 < i → i < Lvm.KSponge.nBlk (len) →
      decide (i ∈ rowsBK2 B 3471 3936) = true :=
    fun i h1 h2 ↦ by simp only [decide_eq_true_eq, mem_rows6]; omega
  rw [hBL]
  refine traceDigest_of_KS 12 ks _ _ _ H (len) (by norm_num; omega) hin ?_ _ ?_
  · intro p h1 h2
    have h2' : p < 136 * Lvm.KSponge.nBlk (len) := h2
    rw [show p / RecursionFast.Keccak.rate = p / 136 from rfl,
      show p % RecursionFast.Keccak.rate = p % 136 from rfl, msgBytes_stream6 hM (by omega), ← padAt_eq6]
    exact hpad p h1 (by rw [nBlk_eq6]; omega)
  · rw [← hS']
    refine List.ext_getElem (by rw [Lvm.KSponge.streamOf_length, List.length_take]; omega) fun p h1 h2 ↦ ?_
    have hp : p < len := by rw [Lvm.KSponge.streamOf_length] at h1; exact h1
    simp only [Lvm.KSponge.streamOf, List.getElem_ofFn, List.getElem_take]
    rw [show p / RecursionFast.Keccak.rate = p / 136 from rfl,
      show p % RecursionFast.Keccak.rate = p % 136 from rfl, msgBytes_stream6 hM (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem traceDigest6 {B : ℕ} (hB : B ≤ 3072) {ks : ℕ → K} {Yl M X : ℕ → ℕ → K}
    (hout : OutRel 12 25 ks Yl)
    (hlink : SpongeLink 12 (rowsBK2 B 3471 3936) ks (fun i l ↦ Yl l i) (ksMsg 3072 M X))
    {P : List PE6} {c : RecursionFast.Digest} {ws : List Word} (hS : streamOkL6 P = true) (hP : 0 < P.length)
    (hL : LaneLink6 P c ws) (hpad : PadOkB (wordsBytes ws) (hashedLen6 P))
    (hBL : B = Lvm.KSponge.nBlk (hashedLen6 P))
    (hM : ∀ i < 3072, ∀ l < 17, (M i l).toBitVec.toNat = lw ws (17 * i + l)) :
    Lvm.KSponge.stDigest (yState (fun i l ↦ Yl l i) (B - 1)) = traceDigest (decode6 P ws) := by
  apply traceDigest_of_stream6 hB hout hlink (stream_of_laneLink6 hS hP hL) _ hpad hBL hM
  rw [wordsBytes_length]
  exact hL.size

/-! ## `Q_sig`'s `KS` hypotheses -/

/-- **Four cells holding a row's output lanes 0–3 are its digest.** -/
theorem digAt_of_cells6 {v : ℕ → FK} {a : ℕ} {Yt : ℕ → ℕ → K} {i : ℕ}
    (h : ∀ l < 4, v (a + l) = FK.ofBF64 (Yt i l)) : digAt v a = Lvm.KSponge.stDigest (yState Yt i) := by
  apply Vector.ext
  intro e he
  rw [digAt, Lvm.Wots.digOfW_get _ he, Lvm.KSponge.stDigest_getElem _ he]
  simp only [yState, Vector.getElem_ofFn]
  rw [h _ (by omega)]
  rfl

/-- A row from the split absorbs the `X` cells. -/
theorem xorMsg_cells6 {M X : ℕ → ℕ → K} {v : ℕ → FK} {f : ℕ → ℕ} {i : ℕ} (hi : 3072 ≤ i)
    (h : ∀ l < 17, v (f l) = FK.ofBF64 (X (i - 3072) l)) (a : RecursionFast.Keccak.State) :
    Lvm.KSponge.xorMsg a (Lvm.Wots.laneByte (lanesW v f)) = Lvm.KSponge.xorMsg a (msgBytes (ksMsg 3072 M X) i) := by
  have e : Lvm.KSponge.rateArr (Lvm.Wots.laneByte (lanesW v f)) =
      Lvm.KSponge.rateArr (msgBytes (ksMsg 3072 M X) i) := by
    unfold Lvm.KSponge.rateArr
    congr 1
    funext j
    have hj : j.val < 136 := j.2
    simp only [Lvm.Wots.laneByte, lanesW, msgBytes, ksMsg, if_neg (show ¬ i < 3072 by omega)]
    rw [h _ (by omega)]
    rfl
  simp only [Lvm.KSponge.xorMsg, e]

variable {B : ℕ} {ks : ℕ → K} {Yl M X : ℕ → ℕ → K} {v : ℕ → FK}

/-- **CB-4, `σ'`'s `KS` rows** (`X` rows `0 … 448` at sponge rows `3,072 + r`). -/
theorem sigKSin6 (hB : B ≤ 3072) (hout : OutRel 12 25 ks Yl)
    (hlink : SpongeLink 12 (rowsBK2 B 3471 3936) ks (fun i l ↦ Yl l i) (ksMsg 3072 M X)) {I : SigIn}
    (hx : ∀ r < 449, ∀ l < 17, v (I.xs + 17 * r + l) = FK.ofBF64 (X r l))
    (hys : ∀ r < 399, ∀ l < 4, v (I.ys + 4 * r + l) = FK.ofBF64 (Yl l (3072 + r)))
    (hyc : ∀ t ≤ 16, ∀ l < 4, v (I.yc + 4 * t + l) = FK.ofBF64 (Yl l (3072 + 430 + t)))
    (hyls : ∀ l < 4, v (I.yls + l) = FK.ofBF64 (Yl l (3072 + 447)))
    (hyns : ∀ l < 4, v (I.yns + l) = FK.ofBF64 (Yl l (3072 + 448))) :
    SigKSin I v := by
  have H := spongeRel6 hout hlink (by rw [mem_rows6]; omega)
  have hrow : ∀ r < 449, 3072 + r < 2 ^ 12 := fun r hr ↦ by norm_num; omega
  have hcF : ∀ r, r < 449 → ¬ (400 ≤ r ∧ r ≤ 430) → decide (3072 + r ∈ rowsBK2 B 3471 3936) = false :=
    fun r h1 h2 ↦ by simp only [decide_eq_false_iff_not, mem_rows6]; omega
  have hcT : ∀ r, 400 ≤ r → r ≤ 430 → decide (3072 + r ∈ rowsBK2 B 3471 3936) = true :=
    fun r h1 h2 ↦ by simp only [decide_eq_true_eq, mem_rows6]; omega
  have hxr : ∀ r < 449, ∀ l < 17, v (I.xs + 17 * r + l) = FK.ofBF64 (X (3072 + r - 3072) l) :=
    fun r hr l hl ↦ by rw [Nat.add_sub_cancel_left]; exact hx r hr l hl
  have one : ∀ r < 449, ¬ (400 ≤ r ∧ r ≤ 430) → ∀ y, (∀ l < 4, v (y + l) = FK.ofBF64 (Yl l (3072 + r))) →
      OneHash v (fun l ↦ I.xs + 17 * r + l) y := fun r hr hn y hy ↦
    ⟨yState (fun i l ↦ Yl l i) (3072 + r), by
      rw [xorMsg_cells6 (M := M) (by omega) (hxr r hr)]
      exact oneRow_perm 12 ks _ _ _ H (hrow r hr) (hcF r hr hn), digAt_of_cells6 hy⟩
  refine ⟨fun r hr ↦ one r (by omega) (by omega) _ (hys r hr), ?_, fun t ht ↦ ?_,
    one 447 (by norm_num) (by norm_num) _ hyls, one 448 (by norm_num) (by norm_num) _ hyns⟩
  · refine ⟨fun u ↦ prevState (fun i l ↦ Yl l i) (fun i ↦ decide (i ∈ rowsBK2 B 3471 3936)) (3072 + (399 + u)),
      fun u ↦ yState (fun i l ↦ Yl l i) (3072 + (399 + u)), ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
    · simp only [prevState, Nat.add_zero, hcF 399 (by norm_num) (by norm_num)]
      rfl
    · rw [xorMsg_cells6 (M := M) (by omega) (hxr (399 + u) (by omega))]
      exact row_perm 12 ks _ _ _ H (hrow _ (by omega))
    · simp only [prevState, hcT (399 + (u + 1)) (by omega) (by omega), if_true]
      congr 1
    · refine digAt_of_cells6 fun l hl ↦ ?_
      have := hyc 0 (by norm_num) l hl
      simpa using this
  · refine one (431 + t) (by omega) (by omega) _ fun l hl ↦ ?_
    have := hyc (t + 1) (by omega) l hl
    rw [show 3072 + 430 + (t + 1) = 3072 + (431 + t) by omega] at this
    exact this

/-- **CB-4, `σ_leaf`'s `KS` rows** (`X` rows `512 … 911` at sponge rows `3,584 + r`). -/
theorem sigKSinC6 (hB : B ≤ 3072) (hout : OutRel 12 25 ks Yl)
    (hlink : SpongeLink 12 (rowsBK2 B 3471 3936) ks (fun i l ↦ Yl l i) (ksMsg 3072 M X)) {Il : SigIn}
    (hx : ∀ r < 400, ∀ l < 17, v (Il.xs + 17 * r + l) = FK.ofBF64 (X (512 + r) l))
    (hys : ∀ r < 352, ∀ l < 4, v (Il.ys + 4 * r + l) = FK.ofBF64 (Yl l (3584 + r)))
    (hyc : ∀ t ≤ 16, ∀ l < 4, v (Il.yc + 4 * t + l) = FK.ofBF64 (Yl l (3584 + 383 + t))) :
    SigKSinC Il v := by
  have H := spongeRel6 hout hlink (by rw [mem_rows6]; omega)
  have hrow : ∀ r < 400, 3584 + r < 2 ^ 12 := fun r hr ↦ by norm_num; omega
  have hcF : ∀ r, r < 400 → ¬ (353 ≤ r ∧ r ≤ 383) → decide (3584 + r ∈ rowsBK2 B 3471 3936) = false :=
    fun r h1 h2 ↦ by simp only [decide_eq_false_iff_not, mem_rows6]; omega
  have hcT : ∀ r, 353 ≤ r → r ≤ 383 → decide (3584 + r ∈ rowsBK2 B 3471 3936) = true :=
    fun r h1 h2 ↦ by simp only [decide_eq_true_eq, mem_rows6]; omega
  have hxr : ∀ r < 400, ∀ l < 17, v (Il.xs + 17 * r + l) = FK.ofBF64 (X (3584 + r - 3072) l) :=
    fun r hr l hl ↦ by rw [show 3584 + r - 3072 = 512 + r by omega]; exact hx r hr l hl
  have one : ∀ r < 400, ¬ (353 ≤ r ∧ r ≤ 383) → ∀ y, (∀ l < 4, v (y + l) = FK.ofBF64 (Yl l (3584 + r))) →
      OneHash v (fun l ↦ Il.xs + 17 * r + l) y := fun r hr hn y hy ↦
    ⟨yState (fun i l ↦ Yl l i) (3584 + r), by
      rw [xorMsg_cells6 (M := M) (by omega) (hxr r hr)]
      exact oneRow_perm 12 ks _ _ _ H (hrow r hr) (hcF r hr hn), digAt_of_cells6 hy⟩
  have e := nStepRowsC_eq
  refine ⟨fun r hr ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [e] at hr
    exact one r (by omega) (by omega) _ (hys r hr)
  · refine ⟨fun u ↦ prevState (fun i l ↦ Yl l i) (fun i ↦ decide (i ∈ rowsBK2 B 3471 3936)) (3584 + (352 + u)),
      fun u ↦ yState (fun i l ↦ Yl l i) (3584 + (352 + u)), ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
    · simp only [prevState, Nat.add_zero, hcF 352 (by norm_num) (by norm_num)]
      rfl
    · rw [e, xorMsg_cells6 (M := M) (by omega) (hxr (352 + u) (by omega))]
      exact row_perm 12 ks _ _ _ H (hrow _ (by omega))
    · simp only [prevState, hcT (352 + (u + 1)) (by omega) (by omega), if_true]
      congr 1
    · refine digAt_of_cells6 fun l hl ↦ ?_
      have := hyc 0 (by norm_num) l hl
      simpa using this
  · rw [e]
    refine one (352 + 32 + t) (by omega) (by omega) _ fun l hl ↦ ?_
    have := hyc (t + 1) (by omega) l hl
    rw [show 3584 + 383 + (t + 1) = 3584 + (352 + 32 + t) by omega] at this
    exact this

end Lvm6.QK.W

end ScopeLvm6QKWire

section ScopeLvm6QKClaim
-- New for lvm6 (WP CB). The interface between CB's layer gadget and its neighbours: how the node
-- circuit carries a Keccak GKR claim (value, `μ`, point, and its 1600 weights kept structured), and
-- the frozen HAR statements of one layer and of the two input ends (`docs/lvm6/stages/CB-circuit.md`).


/-!
# A Keccak claim in the circuit (CB, frozen interface)

The circuit never writes a claim's `1600` weights (season 1's WP-0: ≈ 9 k rows a layer). It keeps
what they are made of (`WRep`):

* `first rl`: leanVM's first claim, `firstWeightsF r_lane` (`weights_{64ℓ+z} = eq(r_lane, ℓ)·x^z`),
  carried by the cells of `r_lane` (the head's lane table is the gadget's business);
* `lt pos β`: the claim after a layer, `linearTransposeF (batchWF pos β)` (K0's `layerTailE2N`),
  carried by the cells of the 11 position challenges and `β`.

**`ClaimRep M o cl`**: the cells `o` represent the claim `cl` (value, `μ`, point, weights).

Frozen statements (generators as arguments, as `Lvm6QKStmt`):
* **`LayerHarStmt G`**: `G κ step q claim gate` re-executes K0's `layer6 κ step` (FORMAT6 §6.2 row 8,
  items `P18.layer κ`, lanes from `q`) on a represented claim and hands on a represented claim.
* **`TreeEndHarStmt G`**: `G κ q claim gate` re-executes `treeEnd6 (κ−4)` (row 10, `treeEndItems`) on
  a represented claim (`lt` weights, point of `κ − 3` coordinates) and hands on the end's cells.
* **`SpEndHarStmt G`**: the same for the sponge's `spongeEnd6 (h−4)` (§6.3).
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)

/-- How a claim's weights are carried. -/
inductive WRep where
  /-- leanVM's first claim, from the lane point's cells. -/
  | first (rl : List C2)
  /-- After a layer: `linearTransposeF (batchWF pos β)`. -/
  | lt (pos : List C2) (β : C2)

/-- The weights the cells stand for. -/
def wOf (M : Mem) : WRep → List E2
  | .first rl => firstWeightsF (rl.map (ev2 M))
  | .lt pos β => linearTransposeF (batchWF (pos.map (ev2 M)) (ev2 M β))

/-- **A claim in the circuit.** -/
structure ClaimC where
  value : C2
  mu : List C2
  point : List C2
  w : WRep

/-- **The cells represent the claim.** -/
def ClaimRep (M : Mem) (o : ClaimC) (cl : KClaim E2) : Prop :=
  ev2 M o.value = cl.value ∧ o.mu.map (ev2 M) = cl.mu ∧ o.point.map (ev2 M) = cl.point ∧
    wOf M o.w = cl.weights

/-- The items of the tree's input end (`16:1` RMFE zero-midstate: 4 low + top bit + 3 slot bits + 64 slices). -/
def treeEndItems : List Item := rep 8 (rnd 2 2) ++ [.E 64]

/-- **One layer** (statement): for `κ ≥ 5`, `step < 24`, with the gate on and the claim represented
(point of `κ − 4` coordinates), the gadget re-executes `layer6 κ step` and represents the next claim
(with `lt` weights). -/
def LayerHarStmt (G : ℕ → ℕ → ℕ → ClaimC → Cell → BM ClaimC) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ step, step < 24 → ∀ (q : ℕ) (claim : ClaimC) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = κ - 4 → ∀ cl : KClaim E2, ClaimRep M claim cl →
      HsA c M (G κ step q claim gate) fun o ↦
        Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl)
          (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ ∃ pos β, o.w = .lt pos β)

/-- **The tree's input end** (statement). -/
def TreeEndHarStmt (G : ℕ → ℕ → ClaimC → Cell → BM (List C2 × List C2 × List C2)) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ (q : ℕ) (claim : ClaimC) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = κ - 4 → (∃ pos β, claim.w = .lt pos β ∧ pos.length = 11) →
      ∀ cl : KClaim E2, ClaimRep M claim cl →
        HsA c M (G κ q claim gate) fun o ↦
          Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
            (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s)

/-- The items of the multi-segment sponge's input end (zero-RMFE: 8 slot rounds + 64 slices). -/
def spEndItemsMulti : List Item := rep 8 (rnd 2 2) ++ [.E 64]

/-- **One multi-segment layer** (`D = 3, S = 8`, zero-RMFE, statement): `step < 3`, `point.length = κ + 3`. -/
def LayerMultiHarStmt (G : ℕ → ℕ → ℕ → ClaimC → Cell → BM ClaimC) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ step, step < 3 → ∀ (q : ℕ) (claim : ClaimC) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = κ + 3 → ∀ cl : KClaim E2, ClaimRep M claim cl →
      HsA c M (G κ step q claim gate) fun o ↦
        Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl)
          (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ + 3 ∧ ∃ pos β, o.w = .lt pos β)

/-- **The multi-segment sponge's input end** (statement). -/
def SpEndMultiHarStmt (G : ℕ → ℕ → ClaimC → Cell → BM (List C2 × List C2 × List C2)) : Prop :=
  ∀ h, 5 ≤ h → ∀ (q : ℕ) (claim : ClaimC) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = h + 3 → (∃ pos β, claim.w = .lt pos β ∧ pos.length = 11) →
      ∀ cl : KClaim E2, ClaimRep M claim cl →
        HsA c M (G h q claim gate) fun o ↦
          Runs M (layItems spEndItemsMulti q) (Lvm6.KB.spongeEnd6Multi h cl)
            (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s)

end Lvm6.QK

end ScopeLvm6QKClaim

section ScopeLvm6QCFin
-- New for lvm6 (WP CC8). The final WHIR level in the node circuit (CC-8 of `Lvm6QCFinStmt`): the
-- generator `finGen` and its HAR `finHar`, with the gadgets it places itself: the claim folded by
-- the level's rounds (`foldsCG`), the row check (`chkEqsG`), the tail sumcheck (season 1's `sc2`,
-- re-executing W1's `sumP`), the final message's multilinear extension at the tail point (`mleG`)
-- and the terminal check `wC · m̃(τ) = claim`.






/-!
# The final level (generator and HAR)

Every gadget here is one generator call per instance with no instance constant in its body
(PHI-decision §3.2 item 4): a round's claim fold `foldCG`, a row check `chkEqG`, a fold step of the
message table `mleStep`; lanes enter as stream cells (`ld2`), the rest as cells.

* `roundPoly_ev2`, **`sc2_runsSum`**: `sc2 R q claim` re-executes W1's `sumP` (`R(2, g)` rounds,
  `c₁ = claim + c₂` in characteristic 2), for any `Φ`, `M` and start claim equal to the cell's.
* `foldCG`, `foldsCG`, `hs_foldsCG`: `foldClaim` per round, `foldsC` over the rounds' cells.
* `chkEqsG`, `hsA_chkEqsG`: pairwise asserted equality of two lists of cells.
* `mleL_succ`, `mleG`, `hs_mleG`: `mleL (s ∘ bitsToNat)` at `τ`, by folding the table `τ_0` first.
* `finGen`; **`finHar Fv : FinHarStmt Fv (finGen Fv.nf Fv.t)`** (CC-8).
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level rep rnd)

variable {c : Ctx} {M : Mem}

theorem two_E2 : (2 : E2) = 0 := CharTwo.two_eq_zero

theorem ev2_of_zero {z : C2} (hz : z.val M = 0) : ev2 M z = 0 := by
  show FE2.ringEquivE2 (z.val M) = 0
  rw [hz, map_zero]

/-- A cell assertion pulls through any family of postconditions. -/
theorem hsA_pi {α : Type} {ι : Sort _} {m : BM α} {P : ι → α → Prop}
    (h : ∀ i, HsA c M m (P i)) : HsA c M m fun o ↦ ∀ i, P i o :=
  fun p hh ha i ↦ h i p hh ha

theorem ev2_getD {z : C2} (hz2 : ev2 M z = 0) : ∀ (l : List C2) (j : ℕ),
    ev2 M (l.getD j z) = (l.map (ev2 M)).getD j 0
  | [], j => by simp [hz2]
  | x :: l, j => by
    cases j with
    | zero => rfl
    | succ j => exact ev2_getD hz2 l j

theorem getD_of_map {l : List C2} {n : ℕ} {G : ℕ → FE2} (hl : l.map (C2.val M) = (List.range n).map G)
    {j : ℕ} (hj : j < n) (d : C2) : (l.getD j d).val M = G j := by
  have hlen : l.length = n := by simpa using congrArg List.length hl
  have h := List.getElem_of_eq hl (by simp only [List.length_map]; omega : j < (l.map (C2.val M)).length)
  simp only [List.getElem_map, List.getElem_range] at h
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact h

/-! ## The tail sumcheck -/

theorem roundPoly_ev2 {claim c0 c2 r x : C2}
    (hx : x.val M = scStep2 (c0.val M) (c2.val M) (r.val M) (claim.val M)) :
    Whir.roundPoly (ev2 M claim) (ev2 M c0) (ev2 M c2) (ev2 M r) = ev2 M x := by
  have e : ev2 M x = ((ev2 M claim + ev2 M c2) + ev2 M c2 * ev2 M r) * ev2 M r + ev2 M c0 := by
    simp only [ev2, hx, scStep2, FE2.toE2_add, FE2.fe2_mul_eq]
  rw [e, Whir.roundPoly]
  linear_combination (-(ev2 M c0) - ev2 M c2) * ev2 M r * two_E2

/-- **`sc2` re-executes W1's tail sumcheck** `sumP` from the claim the cell holds: the challenges
are the answers' lanes, the terminal check reads the final claim cell. -/
theorem sc2_runsSum {g : ℕ} (hg : g ≤ 64) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc2 R q claim) fun o ↦ ∀ (Φ Mf : List E2 → E2) (τ : List E2) (cl : E2),
      RunsO M (bl (layItems (Lvm6.rep R (rnd 2 g)) q)) (Whir.sumP Whir.chalE2 g Φ Mf R τ cl)
        fun b ↦ cl = ev2 M claim →
          b = decide (Φ (τ ++ o.1.map (ev2 M)) * Mf (τ ++ o.1.map (ev2 M)) = ev2 M o.2)
  | 0, q, claim => hs_pure fun Φ Mf τ cl ↦ runsO_of_eq rfl (runsO_pure fun hcl ↦ by
      subst hcl
      simp)
  | R + 1, q, claim => by
    refine hs_bind (hs_scRound2 q claim) fun rc ⟨h1, h2⟩ ↦
      hs_bind (sc2_runsSum hg R (q + 14) rc.2) fun res hres ↦ hs_pure fun Φ Mf τ cl ↦ ?_
    have hl : bl (layItems (Lvm6.rep (R + 1) (rnd 2 g)) q) = bl (layItems [.E 1] q) ++
        (bl (layItems [.E 1] (q + 2)) ++ (bl (layItems [.G g, .D 0] (q + 4)) ++
          bl (layItems (Lvm6.rep R (rnd 2 g)) (q + 14)))) := by
      rw [rep_succ, lay_rnd2]
      simp [layItems, bl]
    show RunsO M _ (Whir.readF Whir.chalE2 >>= fun c₀ ↦ Whir.readF Whir.chalE2 >>= fun c₂ ↦
      Whir.chalE2.grp g 0 >>= fun v ↦ Whir.sumP Whir.chalE2 g Φ Mf R (τ ++ [v.getD 0 0])
        (Whir.roundPoly cl c₀ c₂ (v.getD 0 0))) _
    refine runsO_bind' hl (runsO_readF M q) fun c0 hc0 ↦ runsO_bind' rfl (runsO_readF M (q + 2))
      fun c2 hc2 ↦ runsO_bind' rfl (runsO_ground M hg 0 (q + 4)) fun v hv ↦ ?_
    have hr : v.getD 0 0 = ev2 M (ld2 (q + 5)) := by rw [hv]; rfl
    rw [hr]
    refine runsO_mono (hres Φ Mf (τ ++ [ev2 M (ld2 (q + 5))]) _) fun b hb hcl ↦ ?_
    rw [hb (by rw [hcl, hc0, hc2]; exact roundPoly_ev2 h2), h1]
    simp only [List.map_cons, List.append_assoc, List.singleton_append]

/-- `sc2 R q claim`'s challenges are `R` cells (with `sc2_runsSum`, for `finHar`'s `WAt` at the tail point). -/
theorem sc2_runsSumL {g : ℕ} (hg : g ≤ 64) (R q : ℕ) (claim : C2) :
    Hs c M (sc2 R q claim) fun o ↦ o.1.length = R ∧ ∀ (Φ Mf : List E2 → E2) (τ : List E2) (cl : E2),
      RunsO M (bl (layItems (Lvm6.rep R (rnd 2 g)) q)) (Whir.sumP Whir.chalE2 g Φ Mf R τ cl)
        fun b ↦ cl = ev2 M claim →
          b = decide (Φ (τ ++ o.1.map (ev2 M)) * Mf (τ ++ o.1.map (ev2 M)) = ev2 M o.2) :=
  fun p hp ↦ ⟨by rw [(hs_sc2 (c := c) (M := M) R q claim p hp).1]; simp [sc2Ans],
    sc2_runsSum hg R q claim p hp⟩

/-! ## The claim through the rounds -/

/-- **One round's claim fold** (`foldClaim`, characteristic 2):
`α·(α·w + σ + u₀) + β·(α·(c₁ + c₀) + c₀) + u₀`. -/
def foldCG (σ : C2) (r : RndC) : BM C2 :=
  g2Add σ r.u₀ >>= fun a1 ↦ g2Mul r.α r.w a1 >>= fun a2 ↦ g2Add r.c₁ r.c₀ >>= fun d ↦
    g2Mul r.α d r.c₀ >>= fun b1 ↦ g2Mul r.β b1 r.u₀ >>= fun b2 ↦ g2Mul r.α a2 b2

theorem hs_foldCG (σ : C2) (r : RndC) : Hs c M (foldCG σ r) fun x ↦ ∀ rr, RndRep M r rr →
    ev2 M x = Whir.foldClaim (ev2 M σ) rr.α rr.β rr.u₀ rr.w rr.c₀ rr.c₁ := by
  refine hs_bind (hs_g2Add _ _) fun a1 h1 ↦ hs_bind (hs_g2Mul _ _ _) fun a2 h2 ↦
    hs_bind (hs_g2Add _ _) fun d hd ↦ hs_bind (hs_g2Mul _ _ _) fun b1 hb1 ↦
    hs_bind (hs_g2Mul _ _ _) fun b2 hb2 ↦ hs_mono (hs_g2Mul _ _ _) fun x hx rr hr ↦ ?_
  obtain ⟨hu, hw, hc0, hc1, hα, hβ⟩ := hr
  rw [ev2_mul hx, ev2_mul hb2, ev2_mul hb1, ev2_add hd, ev2_mul h2, ev2_add h1, ← hu, ← hw, ← hc0,
    ← hc1, ← hα, ← hβ]
  simp only [Whir.foldClaim]
  linear_combination (ev2 M r.α * ev2 M r.u₀ + ev2 M r.α * ev2 M r.β * ev2 M r.c₀) * two_E2

/-- The claim folded by the rounds' cells, first round first. -/
def foldsCG : C2 → List RndC → BM C2
  | σ, [] => pure σ
  | σ, r :: rc => foldCG σ r >>= fun σ' ↦ foldsCG σ' rc

theorem hs_foldsCG : ∀ (rc : List RndC) (σ : C2), Hs c M (foldsCG σ rc) fun x ↦
    ∀ rs, RndsRep M rc rs → ev2 M x = Whir.foldsC rs.length rs (ev2 M σ)
  | [], σ => hs_pure fun rs hr ↦ by cases hr; rfl
  | r :: rc, σ => hs_bind (hs_foldCG σ r) fun σ' h' ↦ hs_mono (hs_foldsCG rc σ') fun x hx rs hr ↦ by
    cases hr with
    | cons hr1 hr2 =>
      rw [hx _ hr2, h' _ hr1]
      rfl

/-! ## The row check -/

/-- `x = y` asserted (`x + y = 0`). -/
def chkEqG (x y : C2) (gate : Cell) : BM Unit := g2Add x y >>= fun d ↦ g2Assert d gate

/-- Pairwise asserted equality. -/
def chkEqsG : List C2 → List C2 → Cell → BM Unit
  | x :: xs, y :: ys, gate => chkEqG x y gate >>= fun _ ↦ chkEqsG xs ys gate
  | _, _, _ => pure ()

theorem hsA_chkEqsG {gate : Cell} (hg : gate.val M = 1) : ∀ xs ys : List C2,
    HsA c M (chkEqsG xs ys gate) fun _ ↦ xs.length = ys.length → xs.map (ev2 M) = ys.map (ev2 M)
  | [], [] => hsA_pure fun _ ↦ rfl
  | [], _ :: _ => hsA_pure fun h ↦ absurd h (by simp)
  | _ :: _, [] => hsA_pure fun h ↦ absurd h (by simp)
  | x :: xs, y :: ys => by
    refine hsA_bind (hsA_bind (hsA_of_hs (hs_g2Add x y)) fun d hd ↦
      hsA_mono (hsA_g2Assert d gate hg) fun _ h0 ↦ (show ev2 M x = ev2 M y from ?_)) fun _ hxy ↦
      hsA_mono (hsA_chkEqsG hg xs ys) fun _ h hl ↦ ?_
    · have h3 : x.val M + y.val M = 0 := by rw [← hd]; exact h0
      simp only [ev2]
      congr 1
      linear_combination h3 - fe2_add_self (y.val M)
    · simp only [List.map_cons, hxy, h (by simpa using hl)]

/-! ## The message's multilinear extension -/

theorem mleL_zero (f : ℕ → E2) (y : List E2) :
    Whir.mleL (κ := 0) (fun u ↦ f (bitsToNat u)) y = f 0 := by
  simp [Whir.mleL, Whir.prodL, bitsToNat]

/-- **One variable of the multilinear extension**: the table folded by the first coordinate. -/
theorem mleL_succ (κ : ℕ) (f : ℕ → E2) (y : List E2) :
    Whir.mleL (κ := κ + 1) (fun u ↦ f (bitsToNat u)) y =
      Whir.mleL (κ := κ) (fun u ↦ (1 - y.headD 0) * f (2 * bitsToNat u) +
        y.headD 0 * f (2 * bitsToNat u + 1)) y.tail := by
  have hP : ∀ (b : Bool) (u : Fin κ → Bool),
      Whir.prodL (fun i X ↦ if h : i < κ + 1 then
        (if (Fin.cons b u : Fin (κ + 1) → Bool) ⟨i, h⟩ then X else 1 - X) else 1) (κ + 1) y =
      (if b then y.headD 0 else 1 - y.headD 0) *
        Whir.prodL (fun i X ↦ if h : i < κ then (if u ⟨i, h⟩ then X else 1 - X) else 1) κ y.tail := by
    intro b u
    rw [Whir.prodL]
    congr 1
    congr 1
    funext i X
    by_cases hi : i < κ
    · rw [dif_pos (by omega : i + 1 < κ + 1), dif_pos hi]
      rfl
    · rw [dif_neg (by omega : ¬(i + 1 < κ + 1)), dif_neg hi]
  unfold Whir.mleL
  rw [Whir.sum_cube_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  beta_reduce
  rw [hP false u, hP true u, LeanVM.Protocol.Whir.Sound.bitsToNat_cons,
    LeanVM.Protocol.Whir.Sound.bitsToNat_cons]
  simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [add_comm 1 (2 * bitsToNat u)]
  ring

/-- One fold step of the table at `r`: `r·(t_{2j} + t_{2j+1}) + t_{2j}`. -/
def mleStep (z r : C2) (tab : List C2) (j : ℕ) : BM C2 :=
  g2Add (tab.getD (2 * j) z) (tab.getD (2 * j + 1) z) >>= fun d ↦ g2Mul r d (tab.getD (2 * j) z)

/-- **The multilinear extension of a table of `2^κ` cells** at `τ` (`z` a zero cell). -/
def mleG (z : C2) : ℕ → List C2 → List C2 → BM C2
  | 0, tab, _ => pure (tab.getD 0 z)
  | κ + 1, tab, τ => mapB (mleStep z (τ.headD z) tab) (List.range (2 ^ κ)) >>= fun tab' ↦
      mleG z κ tab' τ.tail

theorem hs_mleG {z : C2} (hz : z.val M = 0) : ∀ (κ : ℕ) (tab τ : List C2) (f : ℕ → E2),
    (∀ j, j < 2 ^ κ → ev2 M (tab.getD j z) = f j) →
    Hs c M (mleG z κ tab τ) fun o ↦
      ev2 M o = Whir.mleL (κ := κ) (fun u ↦ f (bitsToNat u)) (τ.map (ev2 M))
  | 0, tab, τ, f, hf => hs_pure (by rw [mleL_zero]; exact hf 0 (by norm_num))
  | κ + 1, tab, τ, f, hf => by
    have hz2 := ev2_of_zero (M := M) hz
    refine hs_bind (hs_mapB _ (fun j ↦ (τ.headD z).val M * ((tab.getD (2 * j) z).val M +
        (tab.getD (2 * j + 1) z).val M) + (tab.getD (2 * j) z).val M)
      (fun j ↦ hs_bind (hs_g2Add _ _) fun d hd ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
        rw [hr, hd]) _) fun tab' ht ↦ ?_
    refine hs_mono (hs_mleG hz κ tab' τ.tail (fun j ↦ (1 - (τ.map (ev2 M)).headD 0) * f (2 * j) +
      (τ.map (ev2 M)).headD 0 * f (2 * j + 1)) fun j hj ↦ ?_) fun o ho ↦ ?_
    · have hv := getD_of_map ht hj z
      have h0 := hf (2 * j) (by rw [pow_succ]; omega)
      have h1 := hf (2 * j + 1) (by rw [pow_succ]; omega)
      have hτ : (τ.map (ev2 M)).headD 0 = ev2 M (τ.headD z) := by cases τ <;> simp [hz2]
      have e : ev2 M (tab'.getD j z) = ev2 M (τ.headD z) * (ev2 M (tab.getD (2 * j) z) +
          ev2 M (tab.getD (2 * j + 1) z)) + ev2 M (tab.getD (2 * j) z) := by
        simp only [ev2, hv, FE2.toE2_add, FE2.fe2_mul_eq]
      rw [hτ, ← h0, ← h1, e]
      linear_combination (ev2 M (τ.headD z) * ev2 M (tab.getD (2 * j) z)) * two_E2
    · have htl : (τ.map (ev2 M)).tail = τ.tail.map (ev2 M) := by cases τ <;> rfl
      rw [ho, mleL_succ, htl]

/-! ## The final level -/

/-- **The final level's generator**: the rounds' cells, the scalars, the positions (`posG` on the
query group's answers), the row check (`fvG` against `fpG`, asserted pairwise), the claim folded by
the rounds, the tail sumcheck from it, the message's extension and the weight cell `wG` at the tail
point, and the terminal check `wC · m̃(τ) + claim = 0`. -/
def finGen {kq : ℕ} (nf t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (fvG : List RndC → List Cell → List (List (Option ℕ)) → Cell → BM (List C2))
    (fpG : List C2 → List Cell → Cell → BM (List C2)) (wG : List RndC → List C2 → Cell → BM C2)
    (_g gT κ ℓ : ℕ) (lev : Level) (wdI a : ℕ) (σc : C2) (gate : Cell) : BM FinOutC :=
  let rc := roundsCells ℓ a
  let sc := (List.range nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)
  let ao := finOpenAt nf kq ℓ a
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nf + 9) j) gate >>= fun ps ↦
  fvG rc ps (openRows lev wdI (ao - 4) t) gate >>= fun fs ↦
  fpG sc ps gate >>= fun es ↦
  chkEqsG fs es gate >>= fun _ ↦
  foldsCG σc rc >>= fun σf ↦
  sc2 κ (ao + t * openStride lev) σf >>= fun sr ↦
  g2Zero σc >>= fun z ↦
  mleG z κ sc sr.1 >>= fun mv ↦
  wG rc sr.1 gate >>= fun wv ↦
  g2Mul wv mv sr.2 >>= fun e ↦
  g2Assert e gate >>= fun _ ↦
  pure ⟨rc, sc, ps, sr.1⟩

theorem layFin_eq (nf kq t κ : ℕ) (lev : Level) (wdI g gq gT ℓ a : ℕ) :
    layFin nf kq t κ lev wdI g gq gT ℓ a = layRounds g ℓ a ++ (bl (layItems [.E nf] (a + 27 * ℓ)) ++
      ([.b (.d (a + 27 * ℓ + 2 * nf) 0)] ++ (bl (layItems [.G gq, .D kq] (a + 27 * ℓ + 2 * nf + 9)) ++
        ([.o (openRows lev wdI (finOpenAt nf kq ℓ a - 4) t)] ++
          bl (layItems (Lvm6.rep κ (rnd 2 gT)) (finOpenAt nf kq ℓ a + t * openStride lev)))))) := by
  simp only [layFin, layItems, bl, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil]

/-- **CC-8 proved**: the final level's generator re-executes `finP` with the terminal check `chkE`. -/
theorem finHar {n : ℕ} (Fv : Whir.FinIface E2 n) : FinHarStmt Fv (finGen Fv.nf Fv.t) := by
  intro fv posG fvG fpG ℓ w Pre wG hpos hfv hfp hw g gq gT i κ hg hgq hgT hwκ lev wdI a σ σc gate c M hgate
  unfold finGen
  refine hsA_bind (hpos c M _ gate hgate) fun ps hps ↦ ?_
  refine hsA_bind (hsA_pi fun rs ↦ hsA_pi fun (hr : RndsRep M (roundsCells ℓ a) rs) ↦
    hfv c M _ rs hr [] ps _ gate hgate) fun fs hfs ↦ ?_
  refine hsA_bind (hfp c M _ ps gate hgate) fun es hes ↦ ?_
  refine hsA_bind (hsA_chkEqsG hgate fs es) fun _ hEq ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_foldsCG _ σc)) fun σf hσf ↦ ?_
  refine hsA_bind (hsA_of_hs (sc2_runsSumL (M := M) hgT κ _ σf)) fun sr ⟨hsrl, hsr⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero σc)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_mleG hz κ _ sr.1
    (fun j ↦ (((List.range Fv.nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)).map (ev2 M)).getD j 0)
    fun j _ ↦ ?_)) fun mv hmv ↦ ?_
  · exact ev2_getD (ev2_of_zero hz) _ j
  refine hsA_bind (hsA_pi fun (hP : Pre M) ↦ hsA_pi fun rs ↦
    hsA_pi fun (hr : RndsRep M (roundsCells ℓ a) rs) ↦ hsA_pi fun (hl : rs.length = ℓ) ↦
      hw c M hP _ rs hr hl sr.1 (hsrl.trans hwκ.symm) gate hgate) fun wv hwv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul wv mv sr.2)) fun e he ↦ ?_
  refine hsA_bind (hsA_g2Assert e gate hgate) fun _ hE ↦ hsA_pure ?_
  -- the program
  unfold Whir.finP
  refine runsO_bind' (layFin_eq _ _ _ _ _ _ _ _ _ _ _) (runsO_roundsP M hg ℓ a) fun rs hrs ↦ ?_
  refine runsO_bind' rfl (runsO_readFs M Fv.nf (a + 27 * ℓ)) fun s hs ↦ ?_
  refine runsO_bind' rfl (runsO_sep M (a + 27 * ℓ + 2 * Fv.nf)) fun _ _ ↦ ?_
  refine runsO_bind' rfl (runsO_ground M hgq Fv.kq (a + 27 * ℓ + 2 * Fv.nf + 9)) fun qv hqv ↦ ?_
  refine runsO_bind' rfl (runsO_query M i _ _) fun rows hrows ↦ ?_
  have hlen : rs.length = ℓ := by rw [← hrs.length_eq]; simp [roundsCells]
  have hsv : ((List.range Fv.nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)).map (ev2 M) = s := by
    rw [hs, List.map_map]
    rfl
  have hgv : Whir.fPos Fv qv = Fv.pos (fun j ↦ ev2 M (ansAt (a + 27 * ℓ + 2 * Fv.nf + 9) j)) := by
    unfold Whir.fPos
    congr 1
    funext j
    show qv.getD j 0 = _
    exact ground_ans hqv (j := j) (by omega)
  have hpp : posOf M ps = List.ofFn fun k ↦ (Whir.fPos Fv qv k : ℕ) := by rw [hps, hgv]
  have hf1 := hfs rs hrs (Whir.fPos Fv qv) hpp
  have hf2 := hes (Whir.fPos Fv qv) hpp
  have hcond : ∀ k, fv rs (Whir.fPos Fv qv) rows k =
      (Fv.fpoly s Whir.lane0).eval (Fv.dom (Whir.fPos Fv qv k)) := by
    have hl1 : fs.length = es.length := by
      have a1 := congrArg List.length hf1
      have a2 := congrArg List.length hf2
      simp only [List.length_map, List.length_ofFn] at a1 a2
      omega
    have h := hEq hl1
    rw [hf1, hf2, hsv] at h
    have h' := List.ofFn_injective h
    intro k
    rw [hrows]
    exact congrFun h' k
  rw [if_pos hcond]
  unfold Whir.chkE
  refine runsO_mono (hsr _ _ [] _) fun b hb hP hσ ↦ ?_
  have hσ' : Whir.foldsC ℓ rs σ = ev2 M σf := by rw [hσf rs hrs, hlen, hσ]
  rw [hb hσ', List.nil_append, decide_eq_true_iff, ← hwv hP rs hrs hlen]
  have hm : Whir.mleL (Whir.msgOf κ s) (sr.1.map (ev2 M)) = ev2 M mv := by
    rw [hmv, ← hsv]
    rfl
  rw [hm]
  have h0 : ev2 M wv * ev2 M mv + ev2 M sr.2 = 0 := by
    rw [← ev2_mul he, ev2_of_zero hE]
  linear_combination h0 - ev2 M sr.2 * two_E2

end Lvm6.QC

end ScopeLvm6QCFin

section ScopeLvm6QCRing6
-- New for lvm6 (WP CC). Generator and HAR of the ring phase of `prog6` (ASM's `ringPhase6`,
-- FORMAT6 v2.4 §6.5): the bind, the two ring maps and `λ₀` from the stream, both ring targets and
-- the batch in §6.5's claim order (CC-5′ of `Lvm6QCStmt`).



/-!
# The ring phase (generator and HAR)

`ringPhaseGen g svT svS vs a`: the 33 answers of the group whose nonce is at `a + 9` (`ansAt`):
tree `f` 0–7, `g` 8–15, sponge `f` 16–23, `g` 24–31, `λ₀` 32; the two `ring_target`s (`tgtG`);
Horner at `λ₀` over `placeC tT tS vs` (ASM's `placeRing` on cells: claim 0, the tree ring claim, 13
claims, the sponge ring claim, the rest). **`ringPhaseHar : RingPhaseHarStmt ringPhaseGen`**.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6.Ring (ringTarget)

/-- ASM's `placeRing` on any list. -/
def placeC {α : Type} (rt rs : α) (st : List α) : List α :=
  st.take 1 ++ rt :: (st.drop 1).take 12 ++ rs :: st.drop 13

theorem map_placeRing {β : Type} (f : StackClaim6 → β) (rt rs : StackClaim6) (st : List StackClaim6) :
    (placeRing rt rs st).map f = placeC (f rt) (f rs) (st.map f) := by
  simp [placeRing, placeC, List.map_append, List.map_take, List.map_drop]

theorem map_placeC {α β : Type} (f : α → β) (rt rs : α) (st : List α) :
    (placeC rt rs st).map f = placeC (f rt) (f rs) (st.map f) := by
  simp [placeC, List.map_append, List.map_take, List.map_drop]

/-- The cells of the group whose nonce is at `a`. -/
def ring6Cells (a : ℕ) (val : C2) : RingPhC :=
  ⟨(List.range 8).map (ansAt a), (List.range 8).map fun j ↦ ansAt a (8 + j),
    (List.range 8).map fun j ↦ ansAt a (16 + j), (List.range 8).map fun j ↦ ansAt a (24 + j),
    ansAt a 32, val⟩

/-- **The ring phase's generator**. -/
def ringPhaseGen (_g : ℕ) (svT svS vs : List C2) (a : ℕ) (_gate : Cell) : BM RingPhC :=
  let c := ring6Cells (a + 9) default
  g2Zero c.lam >>= fun z ↦ g2Const (FE2.ofK FK.x) c.lam >>= fun x ↦ tgtG z x svT c.ft c.gt >>= fun tT ↦
    tgtG z x svS c.fs c.gs >>= fun tS ↦ hornerG z c.lam (placeC tT tS vs) >>= fun v ↦
      pure (ring6Cells (a + 9) v)

theorem tgt_ev2 {c : Ctx} {M : Mem} {z x : C2} (hz : z.val M = 0) (hx : x.val M = FE2.ofK FK.x)
    (sv fs gs : List C2) :
    Hs c M (tgtG z x sv fs gs) fun r ↦
      ev2 M r = ringTarget Ring.genE2 (sv.map (ev2 M)) (fs.map (ev2 M)) (gs.map (ev2 M)) :=
  hs_mono (hs_tgtG hz hx sv fs gs) fun r hr ↦ by
    rw [ev2, hr, Ring.toE2_ringTarget, map_ev2, map_ev2, map_ev2]

/-- **The ring phase runs**, for any value cell meeting the batch's value. -/
theorem runsO_ringPhase6 (M : Mem) (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hok : ringOK sh sl) (svT svS vs : List C2) (a : ℕ) (v : C2)
    (hv : sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
      st.map (·.2) = vs.map (ev2 M) → ev2 M v = (claimOf6 sl st
        ((((ring6Cells (a + 9) v).ft.map (ev2 M), (ring6Cells (a + 9) v).gt.map (ev2 M)),
          ((ring6Cells (a + 9) v).fs.map (ev2 M), (ring6Cells (a + 9) v).gs.map (ev2 M))),
          ev2 M (ring6Cells (a + 9) v).lam)).2) :
    RunsO M (layRing6 sh.gRing a) (ringPhase6 sh sl st)
      (fun out ↦ sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
        st.map (·.2) = vs.map (ev2 M) → RingPhRep sl st M (ring6Cells (a + 9) v) out) := by
  intro hpw
  have hg : sh.gRing ≤ 64 := hok.2.1
  have e : layRing6 sh.gRing a = [] ++ ([.b (.d a 0)] ++ ([.b (.k (a + 9))] ++
      (([.b (.d (a + 9 + 1) sh.gRing)] ++
        (bl ((List.range 32).map fun i ↦ LEv.d (a + 9 + 10 + 9 * i) 0) ++ [])) ++ ([] ++ [])))) := by
    simp [layRing6, layItems, bl]
  have hpow : kToNat (lk M (a + 9 + 1 + 2)) < 2 ^ (64 - sh.gRing) :=
    hpw (a + 9 + 1) sh.gRing (by rw [e]; simp)
  rw [e] at hpw ⊢
  have hS : RunsO M ([.b (.d (a + 9 + 1) sh.gRing)] ++
      (bl ((List.range 32).map fun i ↦ LEv.d (a + 9 + 10 + 9 * i) 0) ++ []))
      (VerifierProgram.sampleChallenges 33) (fun cs ↦ cs.map e2OfE =
        ev2 M (ld2 (a + 9 + 1)) :: draws M (a + 9 + 10) 32 ∧ powOK sh.gRing (cs.headD 0)) := by
    show RunsO M _ (VerifierProgram.sampleChallenge >>= fun x ↦
      VerifierProgram.sampleChallenges 32 >>= fun xs ↦ pure (x :: xs)) _
    refine runsO_bind (runsO_sample M (a + 9 + 1) sh.gRing) fun x hx ↦
      runsO_bind (runsO_samples M 32 (a + 9 + 10)) fun xs hxs ↦ runsO_pure ⟨by rw [List.map_cons, hx.1, hxs], ?_⟩
    rw [List.headD_cons, powOK_iff_lane2 hg, hx.2]
    exact hpow
  unfold ringPhase6 ringBody
  refine runsO_bind (runsO_require hok) (fun _ _ ↦ runsO_bind (runsO_sep M a) fun _ _ ↦
    runsO_bind (p := VerifierProgram.readScalar) (runsO_readScalar M (a + 9)) fun _ _ ↦
    runsO_bind (p := VerifierProgram.sampleChallenges 33) hS fun cs hcs ↦
      runsO_bind (runsO_require hcs.2) fun _ _ ↦ runsO_pure ?_) hpw
  intro h1 h2
  have hO : ringOut6 cs = ((((ring6Cells (a + 9) v).ft.map (ev2 M), (ring6Cells (a + 9) v).gt.map (ev2 M)),
      ((ring6Cells (a + 9) v).fs.map (ev2 M), (ring6Cells (a + 9) v).gs.map (ev2 M))),
      ev2 M (ring6Cells (a + 9) v).lam) := by
    have b0 := ans_slice hcs.1 0 8 (by omega)
    have b1 := ans_slice hcs.1 8 8 (by omega)
    have b2 := ans_slice hcs.1 16 8 (by omega)
    have b3 := ans_slice hcs.1 24 8 (by omega)
    simp only [List.drop_zero, Nat.zero_add] at b0
    simp only [ringOut6, ring6Cells, List.map_map, Function.comp_def, b0, b1, b2, b3,
      List.drop_drop]
    rw [ground_ansE hcs.1 (j := 32) (by omega)]
  rw [hO]
  exact ⟨rfl, hv h1 h2⟩

/-- **CC-5′ proved**: the generator re-executes ASM's ring phase. -/
theorem ringPhaseHar : RingPhaseHarStmt ringPhaseGen := by
  intro sh sl st hok hJ svT svS vs a gate c M _
  dsimp only [ringPhaseGen]
  have hlz : ∀ v : C2, (ring6Cells (a + 9) v).lam = ansAt (a + 9) 32 := fun _ ↦ rfl
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const (FE2.ofK FK.x) _)
    fun x hx ↦ hs_bind (tgt_ev2 hz hx svT _ _) fun tT hT ↦ hs_bind (tgt_ev2 hz hx svS _ _)
    fun tS hS' ↦ hs_bind (hs_hornerG hz _ (placeC tT tS vs)) fun v hvv ↦ hs_pure ?_)
  refine runsO_ringPhase6 M sh sl st hok svT svS vs a v fun h1 h2 ↦ ?_
  obtain ⟨cT, cS, rfl⟩ : ∃ cT cS, sl = [cT, cS] := by
    rcases sl with _ | ⟨cT, _ | ⟨cS, _ | ⟨c3, rest⟩⟩⟩ <;> simp at h1
    exact ⟨cT, cS, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  simp only [claimOf6, Ring.batch, List.getD_cons_zero, List.getD_cons_succ]
  rw [map_placeRing, ← List.length_map (f := fun c : StackClaim6 ↦ c.2), map_placeRing, dotF_powersF, h2]
  simp only [ringOf, Ring.ringClaim, h1.1, h1.2]
  dsimp only [ring6Cells] at hT hS' ⊢
  rw [← hT, ← hS', ← map_placeC]
  show FE2.toE2 (v.val M) = _
  rw [hvv, toE2_polyEvalF, ← map_ev2]
  rfl

end Lvm6.QC

end ScopeLvm6QCRing6

section ScopeLvm6VTwC
-- New for lvm6 (WP V1c): claim 44 in closed form (WP CLG's carry recursion `cmF_cons`/`cmTab_cons`, copied from
-- `Lvm6QCFinM` (CLG b6702608) without its gadgets), its word-field table `cmTabF` (`cmTabF_spec`), the sponge phase's
-- claims as fast claims, the fast sponge phase (SPH's `spongePhase6`), and the fast commitment phase `commit6`.





/-!
# Claim 44, the sponge phase and the commitment, in the word field

* CLG's recursion (`cmF`, `cmF_cons`, `cmTab`, `cmTab_cons`, `cmIdx_lt`); `eqPt_bitsF'`, `eqAtF_aligned'`,
  **`cMW_eqW`** (any window: the weight of claim 44 on `M` bits at `2^r·s` is `eq(pt_r…pt_{M−1}, s)·cmTab … 0`)
  and its `P17` instance **`cMW_eq'`** (`eq(pt₁₈…₂₃, 33)·cmTab … 0`).
* `cmTabF` (one level: eight branch weights, 72 entries of four products), **`cmTabF_spec`**.
* `spSF` (the sponge phase's slices and claims 16–45 as `FClaim`s), **`spSF_dec`**; **`fSpongePhase6`**,
  **`tw_spongePhase6`**; `PhF` (a phase's slices and claims), `PhF.dec`.
* **`fCommit6`**, **`tw_commit6`**.
-/

set_option autoImplicit false

namespace Lvm6.V.C44

open LeanVM.Parameters Lvm Lvm6


/-- `F(c, X, L) = Σ_{x<X, ℓ<L} eq(ρ, x)·eq(λ, ℓ)·eq(Y, 17x + ℓ + c)`. -/
noncomputable def cmF (ρ lam Y : List E2) (c X L : ℕ) : E2 :=
  ∑ x ∈ Finset.range X, ∑ l ∈ Finset.range L,
    E2V.eqAtF ρ x * E2V.eqAtF lam l * E2V.eqAtF Y (17 * x + l + c)

theorem cmF_congr (ρ lam Y : List E2) {c c' X X' L L' : ℕ} (h1 : c = c') (h2 : X = X') (h3 : L = L') :
    cmF ρ lam Y c X L = cmF ρ lam Y c' X' L' := by
  subst h1 h2 h3; rfl

/-- The low coordinate's factor at bit `a` (`1` once the point is exhausted). -/
def cmHd : List E2 → ℕ → E2
  | [], _ => 1
  | r :: _, a => if a = 1 then r else 1 + r

theorem eqAtF_two (ρ : List E2) (x a : ℕ) (ha : a < 2) :
    E2V.eqAtF ρ (2 * x + a) = cmHd ρ a * E2V.eqAtF ρ.tail x := by
  cases ρ with
  | nil => simp [cmHd, E2V.eqAtF]
  | cons r rs =>
    rw [E2V.eqAtF_succ, show (2 * x + a) / 2 = x by omega, List.tail_cons]
    simp only [cmHd]
    by_cases h : a = 1
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]

/-- `⌊(X + 1 − a)/2⌋`: the bound on `x'` for `x = 2x' + a < X`. -/
def cmHalf (X a : ℕ) : ℕ := (X + 1 - a) / 2

theorem sum_par (g : ℕ → E2) (X : ℕ) :
    ∑ x ∈ Finset.range X, g x = ∑ x ∈ Finset.range (cmHalf X 0), g (2 * x + 0) +
      ∑ x ∈ Finset.range (cmHalf X 1), g (2 * x + 1) := by
  simp only [cmHalf, add_zero, Nat.sub_zero, Nat.add_sub_cancel]
  rcases Nat.even_or_odd' X with ⟨n, rfl | rfl⟩
  · rw [E2V.sum_range_two_mulW, Finset.sum_add_distrib, show (2 * n + 1) / 2 = n by omega,
      show 2 * n / 2 = n by omega]
  · rw [Finset.sum_range_succ, E2V.sum_range_two_mulW, Finset.sum_add_distrib,
      show (2 * n + 1 + 1) / 2 = n + 1 by omega, show (2 * n + 1) / 2 = n by omega,
      Finset.sum_range_succ]
    ring

theorem sum2_par (g : ℕ → ℕ → E2) (X L : ℕ) :
    ∑ x ∈ Finset.range X, ∑ l ∈ Finset.range L, g x l =
      ∑ x ∈ Finset.range (cmHalf X 0), ∑ l ∈ Finset.range (cmHalf L 0), g (2 * x + 0) (2 * l + 0) +
      ∑ x ∈ Finset.range (cmHalf X 0), ∑ l ∈ Finset.range (cmHalf L 1), g (2 * x + 0) (2 * l + 1) +
      (∑ x ∈ Finset.range (cmHalf X 1), ∑ l ∈ Finset.range (cmHalf L 0), g (2 * x + 1) (2 * l + 0) +
      ∑ x ∈ Finset.range (cmHalf X 1), ∑ l ∈ Finset.range (cmHalf L 1), g (2 * x + 1) (2 * l + 1)) := by
  rw [sum_par (fun x ↦ ∑ l ∈ Finset.range L, g x l) X]
  simp only [sum_par (g _) L, Finset.sum_add_distrib]

/-- The weight of branch `(a, b)` at carry `c`. -/
def cmW (ρ lam : List E2) (y : E2) (c a b : ℕ) : E2 :=
  cmHd ρ a * cmHd lam b * (if (a + b + c) % 2 = 1 then y else 1 + y)

theorem cmF_cons (ρ lam Y : List E2) (y : E2) (c X L : ℕ) :
    cmF ρ lam (y :: Y) c X L =
      cmW ρ lam y c 0 0 * cmF ρ.tail lam.tail Y ((17 * 0 + 0 + c) / 2) (cmHalf X 0) (cmHalf L 0) +
      cmW ρ lam y c 0 1 * cmF ρ.tail lam.tail Y ((17 * 0 + 1 + c) / 2) (cmHalf X 0) (cmHalf L 1) +
      (cmW ρ lam y c 1 0 * cmF ρ.tail lam.tail Y ((17 * 1 + 0 + c) / 2) (cmHalf X 1) (cmHalf L 0) +
      cmW ρ lam y c 1 1 * cmF ρ.tail lam.tail Y ((17 * 1 + 1 + c) / 2) (cmHalf X 1) (cmHalf L 1)) := by
  have key : ∀ a b, a < 2 → b < 2 → ∀ Xr Lr, (∑ x ∈ Finset.range Xr, ∑ l ∈ Finset.range Lr,
      E2V.eqAtF ρ (2 * x + a) * E2V.eqAtF lam (2 * l + b) *
        E2V.eqAtF (y :: Y) (17 * (2 * x + a) + (2 * l + b) + c)) =
      cmW ρ lam y c a b * cmF ρ.tail lam.tail Y ((17 * a + b + c) / 2) Xr Lr := by
    intro a b ha hb Xr Lr
    rw [cmF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eqAtF_two ρ x a ha, eqAtF_two lam l b hb, E2V.eqAtF_succ,
      show (17 * (2 * x + a) + (2 * l + b) + c) / 2 = 17 * x + l + (17 * a + b + c) / 2 by omega]
    unfold cmW
    by_cases h : (a + b + c) % 2 = 1
    · rw [if_pos (show (17 * (2 * x + a) + (2 * l + b) + c) % 2 = 1 by omega), if_pos h]
      ring
    · rw [if_neg (show ¬ (17 * (2 * x + a) + (2 * l + b) + c) % 2 = 1 by omega), if_neg h]
      ring
  rw [cmF, sum2_par (fun x l ↦ E2V.eqAtF ρ x * E2V.eqAtF lam l * E2V.eqAtF (y :: Y) (17 * x + l + c))]
  rw [key 0 0 (by norm_num) (by norm_num), key 0 1 (by norm_num) (by norm_num),
    key 1 0 (by norm_num) (by norm_num), key 1 1 (by norm_num) (by norm_num)]

/-! ## The level tables -/

/-- Entry `j` of a level's table: carry `j/4`, bounds `X + (j/2 mod 2)`, `L + (j mod 2)`. -/
noncomputable def cmTab (ρ lam Y : List E2) (X L j : ℕ) : E2 :=
  cmF ρ lam Y (j / 4) (X + j / 2 % 2) (L + j % 2)

/-- Where branch `(a, b)` of a state lands in the next level's table (base `X/2`, `L/2`). -/
def cmIdx (a b c X' L' X L : ℕ) : ℕ :=
  (17 * a + b + c) / 2 * 4 + (cmHalf X' a - X / 2) * 2 + (cmHalf L' b - L / 2)

theorem cmTab_cons (ρ lam Y : List E2) (y : E2) (X L i : ℕ) :
    cmTab ρ lam (y :: Y) X L i =
      cmW ρ lam y (i / 4) 0 0 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 0 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      cmW ρ lam y (i / 4) 0 1 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 0 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      (cmW ρ lam y (i / 4) 1 0 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 1 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      cmW ρ lam y (i / 4) 1 1 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 1 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L)) := by
  have e : ∀ a b, a < 2 → b < 2 → cmF ρ.tail lam.tail Y ((17 * a + b + i / 4) / 2)
      (cmHalf (X + i / 2 % 2) a) (cmHalf (L + i % 2) b) =
      cmTab ρ.tail lam.tail Y (X / 2) (L / 2) (cmIdx a b (i / 4) (X + i / 2 % 2) (L + i % 2) X L) := by
    intro a b ha hb
    unfold cmTab cmIdx
    have hx1 : cmHalf (X + i / 2 % 2) a ≤ X / 2 + 1 := by unfold cmHalf; omega
    have hx2 : X / 2 ≤ cmHalf (X + i / 2 % 2) a := by unfold cmHalf; omega
    have hl1 : cmHalf (L + i % 2) b ≤ L / 2 + 1 := by unfold cmHalf; omega
    have hl2 : L / 2 ≤ cmHalf (L + i % 2) b := by unfold cmHalf; omega
    generalize cmHalf (X + i / 2 % 2) a = hX at *
    generalize cmHalf (L + i % 2) b = hL at *
    generalize (17 * a + b + i / 4) / 2 = q
    exact cmF_congr _ _ _ (by omega) (by omega) (by omega)
  show cmF ρ lam (y :: Y) (i / 4) (X + i / 2 % 2) (L + i % 2) = _
  rw [cmF_cons, e 0 0 (by norm_num) (by norm_num), e 0 1 (by norm_num) (by norm_num),
    e 1 0 (by norm_num) (by norm_num), e 1 1 (by norm_num) (by norm_num)]

theorem cmIdx_lt {a b i X L : ℕ} (ha : a < 2) (hb : b < 2) (hi : i < 72) :
    cmIdx a b (i / 4) (X + i / 2 % 2) (L + i % 2) X L < 72 := by
  unfold cmIdx
  have hx1 : cmHalf (X + i / 2 % 2) a ≤ X / 2 + 1 := by unfold cmHalf; omega
  have hl1 : cmHalf (L + i % 2) b ≤ L / 2 + 1 := by unfold cmHalf; omega
  have hq : (17 * a + b + i / 4) / 2 ≤ 17 := by omega
  generalize cmHalf (X + i / 2 % 2) a = hX at *
  generalize cmHalf (L + i % 2) b = hL at *
  generalize (17 * a + b + i / 4) / 2 = q at *
  omega



end Lvm6.V.C44

namespace Lvm6.V.C44

open LeanVM.Parameters Lvm Lvm6

theorem two_E2' : (2 : E2) = 0 := CharTwo.two_eq_zero

theorem eqPt_cons' (a b : E2) (x y : List E2) : eqPt (a :: x) (b :: y) = (1 + a + b) * eqPt x y := by
  unfold eqPt
  rw [List.zipWith_cons_cons, List.prod_cons]
  linear_combination (a * b * (List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) x y).prod) * two_E2'

theorem eqPt_bitsF' : ∀ (y : List E2) (w n : ℕ), eqPt (E2V.bitsF w n) y = E2V.eqAtF (y.take n) w
  | _, _, 0 => by simp [E2V.bitsF, eqPt]
  | [], _, _ + 1 => by simp [E2V.bitsF, eqPt]
  | y0 :: y, w, n + 1 => by
    rw [E2V.bitsF, eqPt_cons', eqPt_bitsF' y (w / 2) n, List.take_succ_cons, E2V.eqAtF_succ]
    split_ifs
    · linear_combination (E2V.eqAtF (y.take n) (w / 2)) * two_E2'
    · ring

theorem eqAtF_aligned' (m a i : ℕ) (hi : i < 2 ^ m) (X : List E2) :
    E2V.eqAtF X (2 ^ m * a + i) = E2V.eqAtF (X.take m) i * E2V.eqAtF (X.drop m) a := by
  by_cases h : m ≤ X.length
  · have ht : (X.take m).length = m := by simp [h]
    conv_lhs => rw [← List.take_append_drop m X]
    rw [E2V.eqAtF_append, ht, E2V.eqAtF_mod (X.take m) (2 ^ m * a + i), ht,
      show (2 ^ m * a + i) % 2 ^ m = i by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi],
      show (2 ^ m * a + i) / 2 ^ m = a by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hi, Nat.zero_add]]
  · have hl : X.length ≤ m := by omega
    rw [List.take_of_length_le hl, List.drop_eq_nil_of_le hl,
      show E2V.eqAtF ([] : List E2) a = 1 from rfl, mul_one, E2V.eqAtF_mod X (2 ^ m * a + i),
      E2V.eqAtF_mod X i]
    congr 1
    obtain ⟨k, hk⟩ : 2 ^ X.length ∣ 2 ^ m := Nat.pow_dvd_pow 2 hl
    rw [hk, mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_left]

/-- **Claim 44's weight in closed form** on any window (CLG's `cMW_eq`): the stream words `17x + ℓ` (`x < X`)
at `2^r·s` on `M` bits, when they fit the window (`17·X ≤ 2^r`). -/
theorem cMW_eqW (M r s X : ℕ) (hX : 17 * X ≤ 2 ^ r) (lam ρ pt : List E2) :
    ∑ i ∈ Finset.range 17 ×ˢ Finset.range X, E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ r * s) M) pt =
    E2V.eqAtF ((pt.take M).drop r) s * cmTab ρ lam ((pt.take M).take r) X 17 0 := by
  rw [show cmTab ρ lam ((pt.take M).take r) X 17 0 =
    cmF ρ lam ((pt.take M).take r) 0 X 17 from rfl, cmF, Finset.mul_sum, Finset.sum_product,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hx' := Finset.mem_range.mp hx
  have hl' := Finset.mem_range.mp hl
  rw [eqPt_bitsF', show 17 * x + l + 2 ^ r * s = 2 ^ r * s + (17 * x + l) by ring,
    eqAtF_aligned' r s (17 * x + l) (by omega), add_zero]
  ring

/-- **Claim 44's weight in closed form** at `P17` (`C_rec = ⟨16, 45·2^16⟩`, 22 bits). -/
theorem cMW_eq' (lam ρ pt : List E2) :
    ∑ i ∈ Finset.range 17 ×ˢ Finset.range 3072, E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ 16 * 45) 22) pt =
    E2V.eqAtF ((pt.take 22).drop 16) 45 * cmTab ρ lam ((pt.take 22).take 16) 3072 17 0 :=
  cMW_eqW 22 16 45 3072 (by norm_num) lam ρ pt

theorem cM_weight' (lk : SP.LinkOut) (pt : List E2) :
    (SP.cM lk).1 pt = E2V.eqAtF ((pt.take 22).drop 16) 45 *
      cmTab lk.2.1.1 (lk.1.drop 12) ((pt.take 22).take 16) 3072 17 0 := by
  rw [← cMW_eq']
  unfold SP.cM
  dsimp only

theorem cmW_mod (ρ lam : List E2) (y : E2) (c a b : ℕ) : cmW ρ lam y c a b = cmW ρ lam y (c % 2) a b := by
  unfold cmW
  rw [show (a + b + c % 2) % 2 = (a + b + c) % 2 by omega]

end Lvm6.V.C44

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset

/-! ## Claim 44 in the word field -/

theorem ofFn_getD {n : ℕ} (f : Fin n → FE2) {i : ℕ} (h : i < n) : (Array.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- `cmHd` in the word field. -/
def cmHdF : List FE2 → ℕ → FE2
  | [], _ => 1
  | r :: _, a => if a = 1 then r else 1 + r

theorem toE2_cmHdF (ρ : List FE2) (a : ℕ) : FE2.toE2 (cmHdF ρ a) = C44.cmHd (ρ.map FE2.toE2) a := by
  cases ρ with
  | nil => exact toE2_one'
  | cons r rs =>
    simp only [cmHdF, C44.cmHd, List.map_cons]
    split_ifs
    · rfl
    · exact (toE2_add' 1 r).trans (by rw [toE2_one'])

/-- `cmW` in the word field. -/
def cmWF (ρ lam : List FE2) (y : FE2) (c a b : ℕ) : FE2 :=
  cmHdF ρ a * cmHdF lam b * (if (a + b + c) % 2 = 1 then y else 1 + y)

theorem toE2_cmWF (ρ lam : List FE2) (y : FE2) (c a b : ℕ) :
    FE2.toE2 (cmWF ρ lam y c a b) = C44.cmW (ρ.map FE2.toE2) (lam.map FE2.toE2) (FE2.toE2 y) c a b := by
  unfold cmWF C44.cmW
  rw [toE2_mul', toE2_mul', toE2_cmHdF, toE2_cmHdF]
  split_ifs
  · rfl
  · rw [toE2_add', toE2_one']

/-- The last level: `(Σ_{x<X} eq(ρ, x))·(Σ_{ℓ<L} eq(λ, ℓ))`. -/
def cmBaseF (ρ lam : List FE2) (X L : ℕ) : FE2 :=
  (∑ x ∈ range X, eqAtF ρ x) * ∑ l ∈ range L, eqAtF lam l

/-- **CLG's level tables in the word field**: per level eight branch weights, then 72 entries of four products. -/
def cmTabF (ρ lam : List FE2) : List FE2 → ℕ → ℕ → Array FE2
  | [], X, L => Array.ofFn (n := 72) fun j => cmBaseF ρ lam (X + j.1 / 2 % 2) (L + j.1 % 2)
  | y :: Y, X, L =>
    let nxt := cmTabF ρ.tail lam.tail Y (X / 2) (L / 2)
    let ws : Array FE2 := Array.ofFn (n := 8) fun k => cmWF ρ lam y (k.1 / 4) (k.1 / 2 % 2) (k.1 % 2)
    Array.ofFn (n := 72) fun i =>
      let p := i.1 / 4 % 2
      let X' := X + i.1 / 2 % 2
      let L' := L + i.1 % 2
      ws.getD (4 * p + 0) 0 * nxt.getD (C44.cmIdx 0 0 (i.1 / 4) X' L' X L) 0 +
        ws.getD (4 * p + 1) 0 * nxt.getD (C44.cmIdx 0 1 (i.1 / 4) X' L' X L) 0 +
        (ws.getD (4 * p + 2) 0 * nxt.getD (C44.cmIdx 1 0 (i.1 / 4) X' L' X L) 0 +
        ws.getD (4 * p + 3) 0 * nxt.getD (C44.cmIdx 1 1 (i.1 / 4) X' L' X L) 0)

theorem ws_getD (ρ lam : List FE2) (y : FE2) (p a b : ℕ) (hp : p < 2) (ha : a < 2) (hb : b < 2) :
    (Array.ofFn (n := 8) fun k : Fin 8 => cmWF ρ lam y (k.1 / 4) (k.1 / 2 % 2) (k.1 % 2)).getD (4 * p + (2 * a + b)) 0 =
      cmWF ρ lam y p a b := by
  rw [ofFn_getD _ (by omega)]
  dsimp only
  rw [show (4 * p + (2 * a + b)) / 4 = p by omega, show (4 * p + (2 * a + b)) / 2 % 2 = a by omega,
    show (4 * p + (2 * a + b)) % 2 = b by omega]

theorem cmTabF_spec : ∀ (Y ρ lam : List FE2) (X L i : ℕ), i < 72 →
    FE2.toE2 ((cmTabF ρ lam Y X L).getD i 0) =
      C44.cmTab (ρ.map FE2.toE2) (lam.map FE2.toE2) (Y.map FE2.toE2) X L i
  | [], ρ, lam, X, L, i, hi => by
    rw [cmTabF, ofFn_getD _ hi]
    show FE2.toE2 (cmBaseF ρ lam _ _) = C44.cmF _ _ [] (i / 4) _ _
    unfold cmBaseF C44.cmF
    rw [toE2_mul', ← coe_tE, map_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_eqAtF, map_eqAtF, show E2V.eqAtF ([] : List E2) (17 * x + l + i / 4) = 1 from rfl, mul_one]
  | y :: Y, ρ, lam, X, L, i, hi => by
    simp only [cmTabF]
    rw [ofFn_getD _ hi]
    dsimp only
    rw [List.map_cons, C44.cmTab_cons]
    have hp : i / 4 % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have e := fun (a b : ℕ) (ha : a < 2) (hb : b < 2) =>
      (ws_getD ρ lam y (i / 4 % 2) a b hp ha hb)
    have t := fun (a b : ℕ) (ha : a < 2) (hb : b < 2) =>
      cmTabF_spec Y ρ.tail lam.tail (X / 2) (L / 2) _ (C44.cmIdx_lt (X := X) (L := L) ha hb hi)
    rw [show (4 * (i / 4 % 2) + 0) = 4 * (i / 4 % 2) + (2 * 0 + 0) from rfl,
      show (4 * (i / 4 % 2) + 1) = 4 * (i / 4 % 2) + (2 * 0 + 1) from rfl,
      show (4 * (i / 4 % 2) + 2) = 4 * (i / 4 % 2) + (2 * 1 + 0) from rfl,
      show (4 * (i / 4 % 2) + 3) = 4 * (i / 4 % 2) + (2 * 1 + 1) from rfl,
      e 0 0 (by norm_num) (by norm_num), e 0 1 (by norm_num) (by norm_num), e 1 0 (by norm_num) (by norm_num),
      e 1 1 (by norm_num) (by norm_num)]
    simp only [toE2_add', toE2_mul', toE2_cmWF, t 0 0 (by norm_num) (by norm_num), t 0 1 (by norm_num) (by norm_num),
      t 1 0 (by norm_num) (by norm_num), t 1 1 (by norm_num) (by norm_num), List.map_tail]
    rw [← C44.cmW_mod, ← C44.cmW_mod, ← C44.cmW_mod, ← C44.cmW_mod]

/-- **Claim 44 as a fast claim** (`ρ'`, `λ`, value). -/
def cMF (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => eqAtF ((x.take 22).drop 16) 45 * (cmTabF ρ' lam ((x.take 22).take 16) 3072 17).getD 0 0, v⟩

/-! ## The sponge phase's claims -/

/-- A fast link output and its value. -/
abbrev LkF : Type := List FE2 × (List FE2 × FE2) × List FE2

/-- A lane-sum claim `Σ_{ℓ<n} eq(λ, ℓ)·eq(p ++ bits(base + ℓ, w), ·)`. -/
def laneSF (lam p : List FE2) (base n w : ℕ) (v : FE2) : FClaim :=
  ⟨fun x => ∑ l ∈ range n, eqAtF lam l * eqPtF (p ++ bitsF (base + l) w) x, v⟩

theorem laneSF_dec (lam p : List FE2) (base n w : ℕ) (v : FE2) :
    (laneSF lam p base n w v).dec = (fun pt => ∑ l ∈ range n, eqAtF (lam.map FE2.toE2) l *
      eqPt (p.map FE2.toE2 ++ bitsF (base + l) w) pt, FE2.toE2 v) := by
  simp only [FClaim.dec, laneSF]
  congr 1
  funext x
  rw [← coe_tE, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_eqAtF, coe_tE, toE2_eqPtF, map_toE2_ofE2, List.map_append, ← coe_tE, map_bitsF tE]

theorem cMF_dec (lk : LkF) : (cMF lk.2.1.1 (lk.1.drop 12) (lk.2.2.getD 2 0)).dec = SP.cM (lkD lk) := by
  simp only [FClaim.dec, cMF]
  refine Prod.ext (funext fun x => ?_) (toE2_getD _ _)
  dsimp only
  rw [C44.cM_weight', toE2_mul', toE2_eqAtF, cmTabF_spec _ _ _ _ _ _ (by norm_num)]
  simp only [List.map_drop, List.map_take, map_toE2_ofE2, lkD, scD]

/-- A phase's output in the word field: the slices and the claims. -/
abbrev PhF : Type := SliceF × List FClaim

/-- Its value in `E2` (WP S's `TreeOut`). -/
def PhF.dec (p : PhF) : Lvm6.TreeOut := ⟨p.1.dec, p.2.map FClaim.dec⟩

/-- The tree phase's output as a `PhF`. -/
def treePhF (t : TreeSF) : PhF := (⟨t.pt, t.s⟩, t.cols.map pcF)

theorem treePhF_dec (t : TreeSF) : PhF.dec (treePhF t) = t.dec := by
  simp only [PhF.dec, treePhF, TreeSF.dec, SliceF.dec, List.map_map, Function.comp_def, pcF_dec]

/-- **The sponge phase's output** (SPH's `spS`) in the word field. -/
def spSF (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 2 2, o.2.2.2.s⟩,
    pcF (o.1 ++ o.2.2.1.ϱm ++ bitsF 2 2, o.2.2.1.cout) ::
      ((List.range 25).map (fun l => pcF (o.1 ++ bitsF (736 + l) 10, o.2.1.getD l 0)) ++
        [laneSF (lk.1.drop 12) lk.2.1.1 736 25 10 (lk.2.2.getD 0 0),
          laneSF (lk.1.drop 12) lk.2.1.1 512 25 10 (lk.2.2.getD 1 0),
          cMF lk.2.1.1 (lk.1.drop 12) (lk.2.2.getD 2 0),
          laneSF (lk.1.drop 12) (lk.2.1.1.take 10) 2848 17 12 (lk.2.2.getD 3 0)]))

theorem spSF_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) :
    PhF.dec (spSF o lk) = SP.spS (spD o) (lkD lk) := by
  simp only [PhF.dec, spSF, SP.spS, SliceF.dec, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    List.map_nil, pcF_dec, pcDec, laneSF_dec, cMF_dec, SP.cOut, SP.cTied, SP.cY, SP.cIn, SP.cX, spD, coreD, lkD, scD,
    HeadOutF.dec, EndOutF.dec, toE2_getD, List.map_drop, List.map_take, ← coe_tE, map_bitsF tE, map_getD]
  all_goals rfl

/-- **Fast `spongePhase6 sh`** (SPH, zero-RMFE multi-segment `D = 3, S = 8`). -/
def fSpongePhase6 (sh : Lvm6.Shape) : VF PhF :=
  if SP.SpShapeOK sh then
    VF.bind (fSpCaller6Multi 12) fun o => VF.bind (fKsLink 12 10 SP.contRows6) fun lk => VF.pure (spSF o lk)
  else fun _ _ => none

theorem tw_spongePhase6 (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    TwinF PhF.dec (SP.spongePhase6 sh x) (fSpongePhase6 sh) := by
  unfold SP.spongePhase6 fSpongePhase6 SP.spongeBody
  split
  · exact tw_bind (tw_spCaller6Multi 12) fun o => tw_bind (tw_ksLink 12 10 SP.contRows6) fun lk =>
      tw_pure (spSF_dec o lk)
  · intro π tr
    rw [replayP_fail]
    exact Option.Rel.none

/-! ## The commitment phase -/

/-- **Fast `commit6 sh`** (§6.1). -/
def fCommit6 (sh : Lvm6.Shape) : VF FClaim :=
  VF.bind (fCommit (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrp (sh.lvl 0).gOod (sh.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.pure (pcF (z, y))

theorem tw_commit6 (sh : Lvm6.Shape) : TwinF FClaim.dec (Lvm6.commit6 sh) (fCommit6 sh) := by
  unfold Lvm6.commit6
  refine tw_bind (tw_commit _ _) fun _ => ?_
  refine tw_bind (d := fun _ => ()) (tw_sample fun _ => tw_pure rfl) fun _ => ?_
  refine tw_bind (tw_grp _ _ : TwinF _ (grp6 _ _) _) fun z => tw_bind tw_e2Read fun y => tw_pure ?_
  exact pcF_dec (z, y)

end Lvm6.V

end ScopeLvm6VTwC

section ScopeSmallCapsLayerStatic




namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

-- The original plan remains row-major for the mathematical WHIR verifier.
-- This derived plan describes the signed trace as it is read by the circuit.
def signedFrom (start : Nat) (remaining : List PE6) : List Open6Q → List PE6
  | [] => remaining
  | o :: rest =>
    let count := (1 + o.path) * o.t
    let gap := o.i0 - start
    remaining.take gap ++ openingLayerEntries o ++
      signedFrom (o.i0 + count) (remaining.drop (gap + count)) rest

noncomputable def signedPlan : List PE6 := signedFrom 0 planP17 opensTabP17

def physicalPlan : List PE6 := signedFrom 0 (planOf P17) opensP17

theorem physicalPlan_eq : physicalPlan = signedPlan := by
  rw [physicalPlan, signedPlan, planOf_P17_eq, opensP17_eq]


theorem signedCount : signedPlan.length = 3263 := by
  decide +kernel

theorem signedGeometry : hashedLen6 signedPlan = 401688 := by
  decide +kernel

theorem signedWords : Lvm.KSponge.nBlk (hashedLen6 signedPlan) = 2954 := by
  rw [signedGeometry]
  decide +kernel

theorem signedStream : streamOkL6 signedPlan = true := by
  rw [streamOkL6_eq_F]
  decide +kernel

noncomputable def openMetadata : List (Nat × Nat × Nat) :=
  opensTabP17.map fun o => (eLane6 signedPlan o.i0, o.t * 13, o.path)


theorem signedQOk : qOkS6 signedPlan opensTabP17 16 6 11 = true := by
  rw [qOkS6_eq_F]
  decide +kernel

end Multiproof.SmallCaps

end ScopeSmallCapsLayerStatic

section ScopeSmallCapsSiteChecks




namespace Multiproof.SmallCaps

open Lvm6 Lvm6.Q Multiproof.Plan

def openWidths (o : Open6Q) : Nat := (1 + o.path) * o.t

/-- A shape check over two linear lists. The physical offsets are computed by
one pass over the signed plan before inspecting each opening's slice. -/
def checkLanes (P : List PE6) (o : Open6Q) : Bool :=
  let offsets := (offsL P 1).map (· / 8)
  let base := offsets.getD o.i0 0
  let actual := (offsets.drop o.i0).take (openWidths o)
  let expected := (List.range (openWidths o)).map fun i => entryStart base o (i % o.t) (i / o.t)
  actual == expected

def checkKinds (P : List PE6) (o : Open6Q) : Bool :=
  ((P.drop o.i0).take (openWidths o)) == openingLayerEntries o

theorem lanesChecked : (opensTabP17.all (checkLanes signedPlan)) = true := by
  decide +kernel

theorem kindsChecked : (opensTabP17.all (checkKinds signedPlan)) = true := by
  decide +kernel

theorem coverageChecked :
    signedPlan.zipIdx.all (fun (e, i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0 ≤ i && i < o.i0 + openWidths o)) = true := by
  decide +kernel

end Multiproof.SmallCaps

end ScopeSmallCapsSiteChecks
