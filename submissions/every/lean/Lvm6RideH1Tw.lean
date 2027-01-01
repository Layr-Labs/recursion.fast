/-
  Fast compiled `FE2` twin of the Wave 1A ridden H(0) + FROB6 middle body (`Lvm6.RideH1.rideBodyH1`).

  Defines `fRideBodyH1` in `VF` over `FE2` (reusing `LClaim`/`WRep`, `fLayerTail`, `fLayerTailH`,
  `fFirstMulti`, `contShiftFast`, `fAcc`, `fFrobEnd6B`, `treeColsF`, `laneSF`, `cMF`, `typedClaimsF`)
  and proves `tw_rideBodyH1` with standard axioms only.
-/
import Lvm6RideH1Prog
import Lvm6VTwH
import Lvm6VTwL
import Lvm6VTwLH
import Lvm6KMultiTw
import Lvm6VTwC
import Lvm6VTwX
import Lvm6VTwTTy
import Lvm6VTwT
import Lvm6VTwFrob6
import Lvm6VPhiReg
import Lvm6VM2K

set_option autoImplicit false

namespace Lvm6.RideH1

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6 Lvm6.K Lvm6.KPack Lvm6.KB Lvm6.V Lvm6.V.Frob6 Lvm6.FrobK Lvm6.QC.Frob6 Lvm6.AsmFrob6 Lvm6.QK.En.Frob6
open Finset

/-! ## Small `FE2 → E2` homomorphism helpers -/

private theorem toE2_eqPre : ∀ (a b : List FE2),
    FE2.toE2 (eqPre a b) = eqPre (a.map FE2.toE2) (b.map FE2.toE2)
  | [], _ => by simp [eqPre]
  | _ :: _, [] => by simp [eqPre]
  | x :: xs, y :: ys => by
    simp only [eqPre, List.map_cons, toE2_mul', toE2_add', toE2_one', toE2_eqPre xs ys]

private theorem toE2_selXF (xl : ℕ) (pt : List FE2) :
    FE2.toE2 (selXF xl pt) = selXF xl (pt.map FE2.toE2) := by
  simp only [selXF, ← coe_tE, map_prodF, List.map_drop]

private theorem toE2_eqEvalF (a b : List FE2) :
    FE2.toE2 (eqEvalF a b) = eqEvalF (a.map FE2.toE2) (b.map FE2.toE2) :=
  Lvm6.V.map_eqEvalF tE a b

private theorem toE2_contShiftFast (rows : List ℕ) (a b : List FE2) :
    FE2.toE2 (contShiftFast rows a b) = contShiftF rows (a.map FE2.toE2) (b.map FE2.toE2) := by
  rw [contShiftFast_eq, ← coe_tE, map_contShiftF]

private theorem toE2_sumF (l : List FE2) : FE2.toE2 (sumF l) = sumF (l.map FE2.toE2) := by
  simp only [← coe_tE, map_sumF]

private theorem toE2_iotaGB (h step : ℕ) (c : LClaim) :
    FE2.toE2 (iotaGB h step c.point c.W.rc) = iotaSB h step c.dec := by
  have hiota : iotaSB h step c.dec = iotaGB h step c.dec.point (rcRefF c.dec.weights) := rfl
  rw [hiota, LClaim.dec, ← coe_tE, map_iotaGB]
  congr 1
  funext x
  exact toE2_rc c.W x

private theorem toE2_iotaGT (step : ℕ) (c : LClaim) :
    FE2.toE2 (iotaGT step c.W.rc) = iotaST step c.dec := by
  have hiota : iotaST step c.dec = iotaGT step (rcRefF c.dec.weights) := rfl
  rw [hiota, LClaim.dec, ← coe_tE, map_iotaGT]
  congr 1
  funext x
  exact toE2_rc c.W x

private theorem WRep_arr_toList_dec (W : WRep) : W.arr.toList.map FE2.toE2 = W.dec := by
  have h := toKF_dec ⟨0, [], [], W⟩
  simpa [toKF, KClaimF.dec, LClaim.dec] using congrArg KClaim.weights h

private theorem toE2_arr_getD_dec (W : WRep) (i : ℕ) :
    FE2.toE2 (W.arr.getD i 0) = W.dec.getD i 0 := by
  rw [← WRep_arr_toList_dec W]
  exact toE2_arr_getD W.arr i

private theorem twF_bind {α β α' β' : Type} {d : β → α} {R' : ByteArray → β' → α' → Prop}
    {p : VerifierProgram α} {fp : VF β} {f : α → VerifierProgram α'} {fg : β → VF β'}
    (hp : TwinF d p fp) (hf : ∀ b, Twin R' (f (d b)) (fg b)) : Twin R' (p >>= f) (VF.bind fp fg) :=
  twin_bind hp fun _ b _ h _ => by subst h; exact hf b _ _

/-! ## Fast tree & sponge Frobenius end weight evaluators -/

private def shWF (w : Array FE2) (o z : ℕ) : FE2 :=
  if z < 56 then w.getD (64 * o + z + 8) 0 else w.getD (64 * (o + 1) + z - 56) 0

private theorem toE2_shWF (W : WRep) (o z : ℕ) :
    FE2.toE2 (shWF W.arr o z) = shW W.dec o z := by
  unfold shWF shW
  split_ifs <;> exact toE2_arr_getD_dec W _

private def treeOmF (rtop ϱtop : FE2) (w : Array FE2) (ϱs : List FE2) : List FE2 :=
  let cP := (1 + rtop) * (1 + ϱtop)
  let cL := rtop * ϱtop
  let e8 := (List.range 8).map (eqAtF ϱs) |>.toArray
  (List.range 64).map fun z =>
    sumF ((List.range 8).map fun o =>
      let sh := shWF w o z
      e8.getD o 0 * (cP * sh + (if o < 4 then cL * sh else 0)))

private theorem treeOmF_dec (rtop ϱtop : FE2) (W : WRep) (ϱs : List FE2) :
    (treeOmF rtop ϱtop W.arr ϱs).map FE2.toE2 =
      (List.range 64).map fun z =>
        treeWt (FE2.toE2 rtop) (FE2.toE2 ϱtop) W.dec (ϱs.map FE2.toE2) z := by
  simp only [treeOmF, List.map_map, Function.comp_def]
  refine List.map_congr_left fun z _ => ?_
  rw [toE2_sumF, List.map_map, sumF_map_range]
  unfold treeWt
  refine Finset.sum_congr rfl fun o ho => ?_
  have ho8 : o < 8 := Finset.mem_range.1 ho
  have he : ((List.range 8).map (eqAtF ϱs)).toArray.getD o 0 = eqAtF ϱs o := by
    simp [Array.getD, ho8]
  simp only [Function.comp_def, he, toE2_mul', toE2_add', toE2_one', pwP, pwL, ho8, ↓reduceIte]
  rw [← coe_tE, map_eqAtF]
  change eqAtF (ϱs.map FE2.toE2) o * _ = _
  refine congrArg (HMul.hMul _) ?_
  rw [coe_tE, toE2_shWF W o z]
  by_cases h4 : o < 4
  · rw [ite_eq_left h4, ite_eq_left h4, toE2_mul', toE2_mul', toE2_shWF W o z]
  · rw [ite_eq_right h4, ite_eq_right h4, toE2_zero', mul_zero]

private def spOmF (rseg : List FE2) (w : Array FE2) (ϱs : List FE2) : List FE2 :=
  let eSeg := (List.range 8).map (eqAtF rseg) |>.toArray
  let eSlot := (List.range 200).map (eqAtF ϱs) |>.toArray
  (List.range 64).map fun z =>
    sumF ((List.range 8).map fun m =>
      eSeg.getD m 0 * sumF ((List.range 25).map fun l =>
        eSlot.getD (25 * m + l) 0 * w.getD (64 * l + z) 0))

private theorem spOmF_dec (rseg : List FE2) (W : WRep) (ϱs : List FE2) :
    (spOmF rseg W.arr ϱs).map FE2.toE2 =
      (List.range 64).map fun z =>
        spWtB (rseg.map FE2.toE2) W.dec (ϱs.map FE2.toE2) z := by
  simp only [spOmF, List.map_map, Function.comp_def]
  refine List.map_congr_left fun z _ => ?_
  rw [toE2_sumF, List.map_map, sumF_map_range]
  unfold spWtB
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm8 : m < 8 := Finset.mem_range.1 hm
  have heS : ((List.range 8).map (eqAtF rseg)).toArray.getD m 0 = eqAtF rseg m := by
    simp [Array.getD, hm8]
  simp only [Function.comp_def, heS]
  rw [toE2_mul', ← coe_tE, map_eqAtF]
  change eqAtF (rseg.map FE2.toE2) m * _ = _
  refine congrArg (HMul.hMul _) ?_
  rw [coe_tE, toE2_sumF, List.map_map, sumF_map_range]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl25 : l < 25 := Finset.mem_range.1 hl
  have hml : 25 * m + l < 200 := by omega
  have heL : ((List.range 200).map (eqAtF ϱs)).toArray.getD (25 * m + l) 0 = eqAtF ϱs (25 * m + l) := by
    simp [Array.getD, hml]
  simp only [Function.comp_def, heL]
  rw [toE2_mul', ← coe_tE, map_eqAtF, coe_tE, toE2_arr_getD_dec]

/-! ## Held-point length tracker (static schedule check for `spL` 26 and `wire` 21) -/

private structure PtLens where
  spOut : ℕ := 0
  spL0 : ℕ := 0
  spL1 : ℕ := 0
  spL2 : ℕ := 0
  spEnd : ℕ := 0
  link : ℕ := 0
  zc : ℕ := 0
  wire : ℕ := 0
  deriving DecidableEq

private def PtLens.get (p : PtLens) : Rider1 → ℕ
  | .spOut => p.spOut
  | .spL0 => p.spL0
  | .spL1 => p.spL1
  | .spL2 => p.spL2
  | .spEnd => p.spEnd
  | .link => p.link
  | .zc => p.zc
  | .wire => p.wire

private def PtLens.set (p : PtLens) (r : Rider1) (v : ℕ) : PtLens :=
  match r with
  | .spOut => { p with spOut := v }
  | .spL0 => { p with spL0 := v }
  | .spL1 => { p with spL1 := v }
  | .spL2 => { p with spL2 := v }
  | .spEnd => { p with spEnd := v }
  | .link => { p with link := v }
  | .zc => { p with zc := v }
  | .wire => { p with wire := v }

private theorem PtLens.get_set (p : PtLens) (r r' : Rider1) (v : ℕ) :
    (p.set r v).get r' = if r' = r then v else p.get r' := by
  cases r <;> cases r' <;> rfl

private def PtLens.steps (p : PtLens) : List Seg → Option PtLens
  | [] => some p
  | .plain _ :: rest => p.steps rest
  | .ride r k₀ m false :: rest =>
    if k₀ = 0 ∨ p.get r = k₀ then (p.set r (k₀ + m)).steps rest else none
  | .ride r k₀ m true :: rest =>
    if (k₀ = 0 ∨ p.get r = k₀) ∧ k₀ + m = r.len then p.steps rest else none

private def PtLens.afterLayers (p : PtLens) : List ℕ → Option PtLens
  | [] => some p
  | L :: Ls =>
    (p.steps (zPlan L)).bind fun p1 =>
    (p1.steps (sPlan L)).bind fun p2 =>
    p2.afterLayers Ls

private theorem w1a_ptLens_ok :
    ((({} : PtLens).steps l0Plan).bind fun p0 => p0.afterLayers (List.range' 1 23)).isSome = true := by
  decide

/-! ## Fast rider state and segment runner -/

/-- `FE2` twin of `RSt1`. -/
structure RSt1F where
  τ : List FE2 := []
  spR : List FE2 := []
  spV : List FE2 := []
  spSl : List FE2 := []
  spCst : FE2 := 0
  kchal : List FE2 := []
  heldVal : Rider1 → FE2 := fun _ ↦ 0
  heldPt : Rider1 → List FE2 := fun _ ↦ []
  spCl : LClaim := ⟨0, [], [], .mat #[]⟩
  spOmPt : List FE2 := []
  spCout : FE2 := 0
  spFrob : BitClaimF := ⟨[], [], 0⟩
  lkPt : List FE2 := []
  lkVals : List FE2 := []
  rx : List FE2 := []
  abc : List FE2 := []
  γ : FE2 := 0
  ry : List FE2 := []
  vs : List FE2 := []
  rv : List FE2 := []

private def PtOk (p : PtLens) (st : RSt1F) : Prop := ∀ r, (st.heldPt r).length = p.get r

def RSt1F.dec (st : RSt1F) : RSt1 :=
  { τ := st.τ.map FE2.toE2
    spR := st.spR.map FE2.toE2
    spV := st.spV.map FE2.toE2
    spSl := st.spSl.map FE2.toE2
    spCst := FE2.toE2 st.spCst
    kchal := st.kchal.map FE2.toE2
    heldVal := fun r ↦ FE2.toE2 (st.heldVal r)
    heldPt := fun r ↦ (st.heldPt r).map FE2.toE2
    spCl := st.spCl.dec
    spOmPt := st.spOmPt.map FE2.toE2
    spCout := FE2.toE2 st.spCout
    spFrob := st.spFrob.dec
    lkPt := st.lkPt.map FE2.toE2
    lkVals := st.lkVals.map FE2.toE2
    rx := st.rx.map FE2.toE2
    abc := st.abc.map FE2.toE2
    γ := FE2.toE2 st.γ
    ry := st.ry.map FE2.toE2
    vs := st.vs.map FE2.toE2
    rv := st.rv.map FE2.toE2 }

def RSt1F.setHeld (st : RSt1F) (r : Rider1) (v : FE2) (pt : List FE2) : RSt1F :=
  { st with
    heldVal := fun r' ↦ if r' = r then v else st.heldVal r'
    heldPt := fun r' ↦ if r' = r then pt else st.heldPt r' }

private theorem RSt1F_setHeld_dec (st : RSt1F) (r : Rider1) (v : FE2) (pt : List FE2) :
    (st.setHeld r v pt).dec = st.dec.setHeld r (FE2.toE2 v) (pt.map FE2.toE2) := by
  simp only [RSt1F.setHeld, RSt1F.dec, RSt1.setHeld]
  congr 1 <;> funext r' <;> split_ifs <;> rfl

def startValF (st : RSt1F) (r : Rider1) (k₀ : ℕ) : FE2 :=
  if k₀ > 0 then st.heldVal r
  else match r with
    | .spOut => st.spCst
    | .spL0 => st.spCl.value + iotaGB 12 0 st.spCl.point st.spCl.W.rc
    | .spL1 => st.spCl.value + iotaGB 12 1 st.spCl.point st.spCl.W.rc
    | .spL2 => st.spCl.value + iotaGB 12 2 st.spCl.point st.spCl.W.rc
    | .spEnd => st.spCl.value
    | .link => 0
    | .zc => 0
    | .wire => wBatchF st.γ st.abc

private theorem toE2_startValF (st : RSt1F) (r : Rider1) (k₀ : ℕ) :
    FE2.toE2 (startValF st r k₀) = startVal st.dec r k₀ := by
  unfold startValF startVal
  split_ifs
  · rfl
  · cases r with
    | spOut => rfl
    | spL0 => simp only [RSt1F.dec, toE2_add', toE2_iotaGB]; rfl
    | spL1 => simp only [RSt1F.dec, toE2_add', toE2_iotaGB]; rfl
    | spL2 => simp only [RSt1F.dec, toE2_add', toE2_iotaGB]; rfl
    | spEnd => rfl
    | link => exact toE2_zero'
    | zc => exact toE2_zero'
    | wire => exact toE2_wBatchF st.γ st.abc

def startPtF (st : RSt1F) (r : Rider1) (k₀ : ℕ) : List FE2 :=
  if k₀ > 0 then st.heldPt r else []

private theorem startPtF_dec (st : RSt1F) (r : Rider1) (k₀ : ℕ) :
    (startPtF st r k₀).map FE2.toE2 = startPt st.dec r k₀ := by
  unfold startPtF startPt
  split_ifs <;> rfl

private theorem startPtF_len {p : PtLens} {st : RSt1F} (hp : PtOk p st) {r : Rider1} {k₀ : ℕ}
    (hk : k₀ = 0 ∨ p.get r = k₀) : (startPtF st r k₀).length = k₀ := by
  unfold startPtF
  split_ifs with h
  · rcases hk with rfl | hEq
    · omega
    · rw [hp r, hEq]
  · simp; omega

/-- Fast `endProg1` in `VF` over `FE2`. -/
def fEndProg1 (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ)
    (r : Rider1) (pt : List FE2) (st : RSt1F) : VF (FE2 × RSt1F) :=
  match r with
  | .spOut =>
    VF.bind fReadF fun cout =>
    VF.pure (midWtMultiF (st.spSl.take 3) (st.spSl.drop 3) pt * cout,
      { st with spOmPt := pt, spCout := cout })
  | .spL0 | .spL1 | .spL2 =>
    VF.bind (fE2Reads 3) fun t =>
    VF.bind (fE2Sample gC2) fun beta =>
    let pRow := pt.take 15
    let pPos := pt.drop 15
    let endF := eqPre st.spCl.point pRow *
      st.spCl.W.dot (z6 pPos) (eqKernelAF (z6 pPos)) (eqKernelAF (pPos.drop 6)) *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0)
    let nxt : LClaim := ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], pRow,
      .tro (z6 pPos) (eqKernelAF (z6 pPos)) (laneWA (eqKernelAF (pPos.drop 6)) beta) (z6_length _) rfl⟩
    VF.pure (endF, { st with spCl := nxt })
  | .spEnd =>
    VF.bind fReadF fun vSp =>
    let bc : BitClaimF :=
      ⟨st.spCl.point.take 12 ++ pt ++ bitsF 2 2,
        spOmF (st.spCl.point.drop 12) st.spCl.W.arr pt, vSp⟩
    VF.pure (vSp, { st with spFrob := bc })
  | .link =>
    VF.bind (fE2Reads 4) fun vals =>
    let endF := contShiftFast contRows (st.kchal.take 12) pt * vals.getD 0 0 +
      eqEvalF (st.kchal.take 12) pt * (vals.getD 1 0 + vals.getD 2 0 + selXF 10 pt * vals.getD 3 0)
    VF.pure (endF, { st with lkPt := pt, lkVals := vals })
  | .zc =>
    VF.bind (fE2Reads 3) fun v =>
    VF.bind (fE2Sample Ty.gGamma) fun γ =>
    let endF := eqPre st.τ pt * (v.getD 0 0 * v.getD 1 0 + v.getD 2 0)
    VF.pure (endF, { st with rx := pt, abc := v, γ := γ })
  | .wire =>
    VF.bind (fE2Reads 4) fun vs =>
    VF.bind (fE2Reads 4) fun rv =>
    VF.bind (fAcc ev accY accP (st.rx ++ pt) vs) fun _ =>
    let endF := wGF st.γ vs * (sumF rv + virtF Ti pw pt)
    VF.pure (endF, { st with ry := pt, vs := vs, rv := rv })

private def erD (er : FE2 × RSt1F) : E2 × RSt1 := (FE2.toE2 er.1, er.2.dec)

private theorem tw_endProg1_spL {p : PtLens} (st : RSt1F) (hp : PtOk p st) (pt : List FE2)
    (hpt : pt.length = 26) :
    TwinP (fun er => PtOk p er.2) erD
      (e2Reads 3 >>= fun t ↦ e2Sample gC2 >>= fun beta ↦
        let pRow := (pt.map FE2.toE2).take 15
        let pPos := (pt.map FE2.toE2).drop 15
        let endF := eqPre st.dec.spCl.point pRow *
          dotF ((eqKernelF pPos).take 1600) st.dec.spCl.weights *
          (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0)
        let nxt : KClaim E2 :=
          ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], pRow,
            linearTransposeF (batchWF pPos beta)⟩
        pure (endF, { st.dec with spCl := nxt }))
      (VF.bind (fE2Reads 3) fun t =>
        VF.bind (fE2Sample gC2) fun beta =>
        let pRow := pt.take 15
        let pPos := pt.drop 15
        let endF := eqPre st.spCl.point pRow *
          st.spCl.W.dot (z6 pPos) (eqKernelAF (z6 pPos)) (eqKernelAF (pPos.drop 6)) *
          (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0)
        let nxt : LClaim := ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], pRow,
          .tro (z6 pPos) (eqKernelAF (z6 pPos)) (laneWA (eqKernelAF (pPos.drop 6)) beta) (z6_length _) rfl⟩
        VF.pure (endF, { st with spCl := nxt })) := by
  refine twF_bind (tw_e2Reads 3) fun t => twF_bind (tw_e2Sample gC2) fun beta => twP_pure ?_ hp
  dsimp only [erD]
  have h11 : (pt.drop 15).length = 11 := by simp [hpt]
  have hl : ((pt.map FE2.toE2).drop 15).length = 11 := by rw [← List.map_drop, List.length_map]; exact h11
  have hwDot : FE2.toE2 (st.spCl.W.dot (z6 (pt.drop 15)) (eqKernelAF (z6 (pt.drop 15)))
      (eqKernelAF ((pt.drop 15).drop 6))) =
      dotF ((eqKernelF ((pt.map FE2.toE2).drop 15)).take 1600) st.dec.spCl.weights := by
    change FE2.toE2 _ = dotF ((eqKernelF _).take 1600) st.spCl.dec.weights
    rw [dot_weightedRef _ _ hl, toE2_dot _ _ (z6_length _), z6_eq (by omega)]
    simp only [← coe_tE, map_eqKernelAF, LClaim.dec, List.map_take, List.map_drop]
  have hwNxt : (WRep.tro (z6 (pt.drop 15)) (eqKernelAF (z6 (pt.drop 15)))
      (laneWA (eqKernelAF ((pt.drop 15).drop 6)) beta) (z6_length _) rfl).dec =
      linearTransposeF (batchWF ((pt.map FE2.toE2).drop 15) (FE2.toE2 beta)) := by
    have hl' : ((pt.drop 15).map FE2.toE2).length = 11 := by rw [List.length_map]; exact h11
    simp only [WRep.dec]
    rw [← List.map_drop, z6_eq (by omega), batchWF_outer _ hl', map_laneWA, ← coe_tE,
      map_eqKernelAF, map_eqKernelAF, List.map_take, List.map_drop]; simp only [List.map_drop]
  refine Prod.ext ?_ ?_
  · simp only [toE2_mul', toE2_add', toE2_one', toE2_getD, toE2_eqPre, hwDot, RSt1F.dec, LClaim.dec, List.map_take]
  · simp only [RSt1F.dec, LClaim.dec, toE2_add', toE2_mul', toE2_getD, List.map_nil, List.map_take, hwNxt]

private theorem tw_endProg1 {p : PtLens} (Ti : Ty.TInst6) (hTi : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (pw : ℕ → FK) {ev : List FE2 → FE2} (hev : PhiOk ev Ti.Q Ti.lay)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ)
    (r : Rider1) (pt : List FE2) (hpt : pt.length = r.len) (st : RSt1F) (hp : PtOk p st) :
    TwinP (fun er => PtOk p er.2) erD
      (endProg1 Ti pw (accP.map FE2.toE2, FE2.toE2 accY) contRows r (pt.map FE2.toE2) st.dec)
      (fEndProg1 Ti pw ev accP accY contRows r pt st) := by
  cases r with
  | spOut =>
    unfold endProg1 fEndProg1
    refine twF_bind tw_e2Read fun cout => twP_pure ?_ hp
    simp only [erD, RSt1F.dec, toE2_mul', toE2_midWtMultiF, List.map_take, List.map_drop]
  | spL0 => exact tw_endProg1_spL st hp pt hpt
  | spL1 => exact tw_endProg1_spL st hp pt hpt
  | spL2 => exact tw_endProg1_spL st hp pt hpt
  | spEnd =>
    unfold endProg1 fEndProg1
    refine twF_bind tw_e2Read fun vSp => twP_pure ?_ hp
    have hb : (bitsF 2 2 : List FE2).map FE2.toE2 = bitsF 2 2 := map_bitsF tE 2 2
    simp only [erD, RSt1F.dec, BitClaimF.dec, LClaim.dec, List.map_append, List.map_take,
      List.map_drop, hb, spOmF_dec]
  | link =>
    unfold endProg1 fEndProg1
    refine twF_bind (tw_e2Reads 4) fun vals => twP_pure ?_ hp
    simp only [erD, RSt1F.dec, toE2_add', toE2_mul', toE2_getD, toE2_contShiftFast,
      toE2_eqEvalF, toE2_selXF, List.map_take]
  | zc =>
    unfold endProg1 fEndProg1
    refine twF_bind (tw_e2Reads 3) fun v => twF_bind (tw_e2Sample Ty.gGamma) fun γ => twP_pure ?_ hp
    simp only [erD, RSt1F.dec, toE2_mul', toE2_add', toE2_getD, toE2_eqPre]
  | wire =>
    unfold endProg1 fEndProg1
    refine twF_bind (tw_e2Reads 4) fun vs => twF_bind (tw_e2Reads 4) fun rv => ?_
    rw [← show (st.rx ++ pt).map FE2.toE2 = st.dec.rx ++ pt.map FE2.toE2 by simp [RSt1F.dec]]
    refine twF_bind (tw_acc hev accY accP (st.rx ++ pt) vs) fun _ => twP_pure ?_ hp
    simp only [erD, RSt1F.dec, toE2_mul', toE2_add', toE2_wGF, toE2_sumF,
      toE2_virtF hTi hlay pw pt hpt]

/-- Fast `runSegs` in `VF` over `FE2`. -/
def fRunSegs (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (count g : ℕ) :
    List Seg → FE2 → RSt1F → VF (List FE2 × FE2 × RSt1F)
  | [], cv, st => VF.pure ([], cv, st)
  | .plain m :: rest, cv, st =>
    VF.bind (fSumcheck g cv count (List.replicate m none)) fun lv =>
    VF.bind (fRunSegs Ti pw ev accP accY contRows count g rest lv.2 st) fun r =>
    VF.pure (lv.1 ++ r.1, r.2.1, r.2.2)
  | .ride r k₀ m false :: rest, cv, st =>
    VF.bind (fE2Sample gC1) fun μ =>
    let v0 := cv + μ * startValF st r k₀
    VF.bind (fSumcheck g v0 count (List.replicate m none)) fun lv =>
    VF.bind fReadF fun b =>
    let st' := st.setHeld r b (startPtF st r k₀ ++ lv.1)
    VF.bind (fRunSegs Ti pw ev accP accY contRows count g rest (lv.2 + μ * b) st') fun res =>
    VF.pure (lv.1 ++ res.1, res.2.1, res.2.2)
  | .ride r k₀ m true :: rest, cv, st =>
    VF.bind (fE2Sample gC1) fun μ =>
    let v0 := cv + μ * startValF st r k₀
    VF.bind (fSumcheck g v0 count (List.replicate m none)) fun lv =>
    VF.bind (fEndProg1 Ti pw ev accP accY contRows r (startPtF st r k₀ ++ lv.1) st) fun er =>
    VF.bind (fRunSegs Ti pw ev accP accY contRows count g rest (lv.2 + μ * er.1) er.2) fun res =>
    VF.pure (lv.1 ++ res.1, res.2.1, res.2.2)

private def rsD (r : List FE2 × FE2 × RSt1F) : List E2 × E2 × RSt1 :=
  (r.1.map FE2.toE2, FE2.toE2 r.2.1, r.2.2.dec)

private def segsLen : List Seg → ℕ
  | [] => 0
  | .plain m :: rest => m + segsLen rest
  | .ride _ _ m _ :: rest => m + segsLen rest

private theorem twP_runSegs (Ti : Ty.TInst6) (hTi : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (pw : ℕ → FK) {ev : List FE2 → FE2} (hev : PhiOk ev Ti.Q Ti.lay)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (count g : ℕ) :
    ∀ (ss : List Seg) (p p' : PtLens), p.steps ss = some p' →
    ∀ (cv : FE2) (st : RSt1F), PtOk p st →
    TwinP (fun r => r.1.length = segsLen ss ∧ PtOk p' r.2.2) rsD
      (runSegs Ti pw (accP.map FE2.toE2, FE2.toE2 accY) contRows count g ss (FE2.toE2 cv) st.dec)
      (fRunSegs Ti pw ev accP accY contRows count g ss cv st)
  | [], p, p', hst, cv, st, hp => by
    simp only [PtLens.steps, Option.some.injEq] at hst; subst hst
    exact twP_pure rfl ⟨rfl, hp⟩
  | .plain m :: rest, p, p', hst, cv, st, hp => by
    unfold runSegs fRunSegs segsLen
    simp only [PtLens.steps] at hst
    refine twP_bind (tw_sumcheckPlainL g count m cv) fun lv hlv => ?_
    refine twP_bind (twP_runSegs Ti hTi hlay pw hev accP accY contRows count g rest p p' hst lv.2 st hp) fun r hr => ?_
    exact twP_pure (by simp [rsD, scD]) ⟨by simp [hlv, hr.1], hr.2⟩
  | .ride r k₀ m false :: rest, p, p', hst, cv, st, hp => by
    unfold runSegs fRunSegs segsLen
    simp only [PtLens.steps] at hst
    split_ifs at hst with hk
    refine twF_bind (tw_e2Sample gC1) fun μ => ?_
    have hv0 : FE2.toE2 (cv + μ * startValF st r k₀) = FE2.toE2 cv + FE2.toE2 μ * startVal st.dec r k₀ := by
      rw [toE2_add', toE2_mul', toE2_startValF]
    rw [← hv0]
    refine twP_bind (tw_sumcheckPlainL g count m _) fun lv hlv => ?_
    refine twF_bind tw_e2Read fun b => ?_
    have hst' : (st.setHeld r b (startPtF st r k₀ ++ lv.1)).dec =
        st.dec.setHeld r (FE2.toE2 b) (startPt st.dec r k₀ ++ (scD lv).1) := by
      rw [RSt1F_setHeld_dec, List.map_append, startPtF_dec]; rfl
    have hp' : PtOk (p.set r (k₀ + m)) (st.setHeld r b (startPtF st r k₀ ++ lv.1)) := fun r' => by
      simp only [RSt1F.setHeld, PtLens.get_set]
      split_ifs with heq
      · simp [startPtF_len hp hk, hlv]
      · exact hp r'
    rw [← hst', show (scD lv).2 + FE2.toE2 μ * FE2.toE2 b = FE2.toE2 (lv.2 + μ * b) by
      simp [scD]]
    refine twP_bind (twP_runSegs Ti hTi hlay pw hev accP accY contRows count g rest _ p' hst _ _ hp') fun res hres => ?_
    exact twP_pure (by simp [rsD, scD]) ⟨by simp [hlv, hres.1], hres.2⟩
  | .ride r k₀ m true :: rest, p, p', hst, cv, st, hp => by
    unfold runSegs fRunSegs segsLen
    simp only [PtLens.steps] at hst
    split_ifs at hst with hk
    refine twF_bind (tw_e2Sample gC1) fun μ => ?_
    have hv0 : FE2.toE2 (cv + μ * startValF st r k₀) = FE2.toE2 cv + FE2.toE2 μ * startVal st.dec r k₀ := by
      rw [toE2_add', toE2_mul', toE2_startValF]
    rw [← hv0]
    refine twP_bind (tw_sumcheckPlainL g count m _) fun lv hlv => ?_
    have hpt : (startPtF st r k₀ ++ lv.1).map FE2.toE2 = startPt st.dec r k₀ ++ (scD lv).1 := by
      rw [List.map_append, startPtF_dec]; rfl
    have hlen : (startPtF st r k₀ ++ lv.1).length = r.len := by
      rw [List.length_append, startPtF_len hp hk.1, hlv, hk.2]
    rw [← hpt]
    refine twP_bind (tw_endProg1 Ti hTi hlay pw hev accP accY contRows r _ hlen st hp) fun er her => ?_
    rw [show (scD lv).2 + FE2.toE2 μ * (erD er).1 = FE2.toE2 (lv.2 + μ * er.1) by
      simp [scD, erD]]
    refine twP_bind (twP_runSegs Ti hTi hlay pw hev accP accY contRows count g rest p p' hst _ er.2 her) fun res hres => ?_
    exact twP_pure (by simp [rsD, scD]) ⟨by simp [hlv, hres.1], hres.2⟩

/-! ## Fast layers, preambles, `treeEndFrob6`, stacked claims, and `fRideBodyH1` -/

private def lcStD (r : LClaim × RSt1F) : KClaim E2 × RSt1 := (r.1.dec, r.2.dec)

def fLayer0RH1 (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (claim : LClaim) (st : RSt1F) :
    VF (LClaim × RSt1F) :=
  VF.bind (fPackRoundsN gC3 claim.point (claim.value + iotaGT 0 claim.W.rc)) fun vp =>
  VF.bind (fRunSegs Ti pw ev accP accY contRows 4 gC3 l0Plan vp.1 st) fun r1 =>
  VF.bind (fVacRounds gC3 r1.2.1 4 3) fun r2 =>
  VF.bind (fLayerTail claim vp.2 (r1.1 ++ r2.1, r2.2)) fun c' =>
  VF.pure (c', r1.2.2)

private theorem twP_layer0RH1 (Ti : Ty.TInst6) (hTi : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (pw : ℕ → FK) {ev : List FE2 → FE2} (hev : PhiOk ev Ti.Q Ti.lay)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ)
    {p p' : PtLens} (hsteps : p.steps l0Plan = some p') (claim : LClaim) (st : RSt1F) (hp : PtOk p st) :
    TwinP (fun r => PtOk p' r.2) lcStD
      (layer0RH1 Ti pw (accP.map FE2.toE2, FE2.toE2 accY) contRows claim.dec st.dec)
      (fLayer0RH1 Ti pw ev accP accY contRows claim st) := by
  unfold layer0RH1 fLayer0RH1
  have hv : claim.dec.value + iotaST 0 claim.dec = FE2.toE2 (claim.value + iotaGT 0 claim.W.rc) := by
    rw [toE2_add', toE2_iotaGT]; rfl
  rw [hv]
  refine twF_bind (tw_packRoundsN gC3 claim.point _) fun vp => ?_
  refine twP_bind (twP_runSegs Ti hTi hlay pw hev accP accY contRows 4 gC3 l0Plan p p' hsteps vp.1 st hp) fun r1 hr1 => ?_
  refine twP_bind (tw_vacRoundsL gC3 4 r1.2.1 3) fun r2 hr2 => ?_
  have hl11 : (r1.1 ++ r2.1).length = 11 := by
    have h8 : segsLen l0Plan = 8 := by decide
    simp [hr1.1, hr2, h8]
  have hsc : scD (r1.1 ++ r2.1, r2.2) = ((rsD r1).1 ++ (scD r2).1, (scD r2).2) := by
    simp [scD, rsD]
  rw [← hsc]
  exact twF_bind (tw_layerTail claim vp.2 (r1.1 ++ r2.1, r2.2) hl11) fun c' => twP_pure rfl hr1.2

def fLayerHRH1 (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (L : ℕ) (claim : LClaim) (st : RSt1F) :
    VF (LClaim × RSt1F) :=
  VF.bind (fPackRoundsN gC3 claim.point (claim.value + iotaGT L claim.W.rc)) fun vp =>
  VF.bind (fRunSegs Ti pw ev accP accY contRows 4 gC3 (zPlan L) vp.1 st) fun rz =>
  VF.bind (fRunSegs Ti pw ev accP accY contRows 3 gC2 (sPlan L) rz.2.1 rz.2.2) fun rs =>
  VF.bind (fLayerTailH claim vp.2 rz.1 (rs.1, rs.2.1)) fun c' =>
  VF.pure (c', rs.2.2)

private theorem twP_layerHRH1 (Ti : Ty.TInst6) (hTi : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (pw : ℕ → FK) {ev : List FE2 → FE2} (hev : PhiOk ev Ti.Q Ti.lay)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ)
    (L : ℕ) (hzL : segsLen (zPlan L) = 6) {p p1 p2 : PtLens}
    (hz : p.steps (zPlan L) = some p1) (hs : p1.steps (sPlan L) = some p2)
    (claim : LClaim) (st : RSt1F) (hp : PtOk p st) :
    TwinP (fun r => PtOk p2 r.2) lcStD
      (layerHRH1 Ti pw (accP.map FE2.toE2, FE2.toE2 accY) contRows L claim.dec st.dec)
      (fLayerHRH1 Ti pw ev accP accY contRows L claim st) := by
  unfold layerHRH1 fLayerHRH1
  have hv : claim.dec.value + iotaST L claim.dec = FE2.toE2 (claim.value + iotaGT L claim.W.rc) := by
    rw [toE2_add', toE2_iotaGT]; rfl
  rw [hv]
  refine twF_bind (tw_packRoundsN gC3 claim.point _) fun vp => ?_
  refine twP_bind (twP_runSegs Ti hTi hlay pw hev accP accY contRows 4 gC3 (zPlan L) p p1 hz vp.1 st hp) fun rz hrz => ?_
  refine twP_bind (twP_runSegs Ti hTi hlay pw hev accP accY contRows 3 gC2 (sPlan L) p1 p2 hs rz.2.1 rz.2.2 hrz.2) fun rs hrs => ?_
  exact twF_bind (tw_layerTailH claim vp.2 rz.1 (rs.1, rs.2.1) (hrz.1.trans hzL)) fun c' =>
    twP_pure rfl hrs.2

def fLayersHRH1 (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) :
    List ℕ → LClaim → RSt1F → VF (LClaim × RSt1F)
  | [], claim, st => VF.pure (claim, st)
  | L :: Ls, claim, st =>
    VF.bind (fLayerHRH1 Ti pw ev accP accY contRows L claim st) fun r =>
    fLayersHRH1 Ti pw ev accP accY contRows Ls r.1 r.2

private theorem twP_layersHRH1 (Ti : Ty.TInst6) (hTi : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (pw : ℕ → FK) {ev : List FE2 → FE2} (hev : PhiOk ev Ti.Q Ti.lay)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) :
    ∀ (Ls : List ℕ), (∀ L ∈ Ls, segsLen (zPlan L) = 6) →
    ∀ (p p' : PtLens), p.afterLayers Ls = some p' →
    ∀ (claim : LClaim) (st : RSt1F), PtOk p st →
    TwinP (fun r => PtOk p' r.2) lcStD
      (layersHRH1 Ti pw (accP.map FE2.toE2, FE2.toE2 accY) contRows Ls claim.dec st.dec)
      (fLayersHRH1 Ti pw ev accP accY contRows Ls claim st)
  | [], _, p, p', hst, _, _, hp => by
    simp only [PtLens.afterLayers, Option.some.injEq] at hst; subst hst
    exact twP_pure rfl hp
  | L :: Ls, hLs, p, p', hst, claim, st, hp => by
    unfold layersHRH1 fLayersHRH1
    simp only [PtLens.afterLayers] at hst
    rcases hz : p.steps (zPlan L) with _ | p1
    · rw [hz] at hst; simp at hst
    rw [hz, Option.bind_some] at hst
    rcases hs : p1.steps (sPlan L) with _ | p2
    · rw [hs] at hst; simp at hst
    rw [hs, Option.bind_some] at hst
    refine twP_bind (twP_layerHRH1 Ti hTi hlay pw hev accP accY contRows L (hLs L (by simp)) hz hs claim st hp)
      fun r hr => ?_
    exact twP_layersHRH1 Ti hTi hlay pw hev accP accY contRows Ls (fun j hj => hLs j (by simp [hj])) p2 p' hst r.1 r.2 hr

def fPreRidersProg : VF RSt1F :=
  VF.bind (fE2Samples Ty.gTau Lvm.Typed.xVars) fun τ =>
  VF.bind (fE2Samples gC1 12) fun spR =>
  VF.bind (fE2Reads 25) fun spV =>
  VF.bind (fGPoint gSegB 7) fun spSl =>
  VF.bind fReadF fun spCst =>
  VF.bind (fE2Samples gC1 17) fun kchal =>
  VF.pure
    { τ := τ
      spR := spR
      spV := spV
      spSl := spSl
      spCst := spCst
      kchal := kchal
      spCl := fFirstMulti spR (spSl.take 3) (spSl.drop 3) spV spCst }

private theorem twP_preRidersProg : TwinP (PtOk ({} : PtLens)) RSt1F.dec preRidersProg fPreRidersProg := by
  unfold preRidersProg fPreRidersProg
  refine twF_bind (tw_e2Samples _ _) fun τ =>
    twF_bind (tw_e2Samples _ _) fun spR =>
    twF_bind (tw_e2Reads 25) fun spV =>
    twF_bind (tw_gPoint _ _) fun spSl =>
    twF_bind tw_e2Read fun spCst =>
    twF_bind (tw_e2Samples _ _) fun kchal => twP_pure ?_ (fun r => by cases r <;> rfl)
  simp only [RSt1F.dec, fFirstMulti_dec, BitClaimF.dec, List.map_take, List.map_drop, List.map_nil, toE2_zero']

private def fTreeEndFrob6 (cl : LClaim) : VF BitClaimF :=
  VF.bind (fSumcheck gC2 (treeV'F 18 (toKF cl)) 3 (List.replicate 4 none)) fun lv =>
  VF.pure ⟨cl.point.take 17 ++ lv.1 ++ [0],
    treeOmF (cl.point.getD 17 0) (lv.1.getD 0 0) cl.W.arr (lv.1.drop 1), lv.2⟩

private theorem tw_treeEndFrob6 (cl : LClaim) :
    TwinF (fun bc : BitClaimF => bc.dec)
      (treeEndFrob6 18 cl.dec >>= fun en => pure (⟨en.pt, en.om, en.v⟩ : BitClaim))
      (fTreeEndFrob6 cl) := by
  unfold treeEndFrob6 fTreeEndFrob6
  have hv : treeV' 18 cl.dec = FE2.toE2 (treeV'F 18 (toKF cl)) := by
    rw [toE2_treeV'F, toKF_dec]
  rw [hv, bind_assoc]
  refine tw_bind (tw_sumcheckPlain gC2 3 4 _) fun lv => ?_
  rw [pure_bind]
  refine tw_pure ?_
  simp only [BitClaimF.dec, LClaim.dec, scD, List.map_append, List.map_take, List.map_cons,
    List.map_nil, toE2_zero', toE2_getD, List.map_drop, treeOmF_dec]

/-- Fast stacked claims matching `stackedClaimsH1` (46 claims in `FClaim` form). -/
def fStackedClaimsH1 (h : Digest) (Ti : Ty.TInst6)
    (δ : List K) (ρ dd : List FE2) (u : FE2) (o : List FE2) (st : RSt1F) : List FClaim :=
  let trOut : TreeOutF := ⟨δ, ρ, dd, u, o, ⟨[], ⟨0, [], [], .mat #[]⟩⟩, ⟨[], [], []⟩⟩
  let treeSt : List FClaim := (treeColsF 18 h trOut).map pcF
  let spSt : List FClaim :=
    pcF (st.spR ++ st.spOmPt ++ bitsF 2 2, st.spCout) ::
      ((List.range 25).map (fun l => pcF (st.spR ++ bitsF (736 + l) 10, st.spV.getD l 0)) ++
        [laneSF (st.kchal.drop 12) st.lkPt 736 25 10 (st.lkVals.getD 0 0),
          laneSF (st.kchal.drop 12) st.lkPt 512 25 10 (st.lkVals.getD 1 0),
          cMF st.lkPt (st.kchal.drop 12) (st.lkVals.getD 2 0),
          laneSF (st.kchal.drop 12) (st.lkPt.take 10) 2848 17 12 (st.lkVals.getD 3 0)])
  let tc := typedClaimsF Ti st.ry st.rv
  let tySt : List FClaim := tc.1.map recClaimF ++ tc.2
  treeSt ++ spSt ++ tySt

private theorem fStackedClaimsH1_dec (h : Digest) (Ti : Ty.TInst6)
    (δ : List K) (ρ dd : List FE2) (u : FE2) (o : List FE2) (st : RSt1F) :
    (fStackedClaimsH1 h Ti δ ρ dd u o st).map FClaim.dec =
      stackedClaimsH1 h Ti δ (ρ.map FE2.toE2) (dd.map FE2.toE2) (FE2.toE2 u) (o.map FE2.toE2) st.dec := by
  unfold fStackedClaimsH1 stackedClaimsH1
  simp only [List.map_append]
  congr 1
  · congr 1
    · rw [List.map_map]
      have ht := treeColsF_dec 18 h ⟨δ, ρ, dd, u, o, ⟨[], ⟨0, [], [], .mat #[]⟩⟩, ⟨[], [], []⟩⟩
      simp only [treeColsS, TreeOutF.dec, TreeHeadOutF.dec, EndOutF.dec, LClaim.dec, WRep.dec,
        List.map_nil, toE2_zero'] at ht
      rw [← ht, List.map_map]
      refine List.map_congr_left fun c _ => ?_
      simp [pcF_dec, pcDec]
    · have hsp := congrArg Lvm6.TreeOut.claims
        (spSF_dec (st.spR, st.spV, (⟨st.spSl, st.spCst, st.spCl, st.spOmPt, st.spCout⟩, ⟨[], [], []⟩))
          (st.kchal, (st.lkPt, 0), st.lkVals))
      simpa only [PhF.dec, spSF, spD, coreD, lkD, scD, HeadOutF.dec, EndOutF.dec,
        toE2_zero', List.map_nil, RSt1F.dec] using hsp
  · have htc := typedClaimsF_dec Ti st.ry st.rv
    simp only [RSt1F.dec, Ty.claimsOnStack, List.map_map, Function.comp_def, recClaimF_dec]
    rw [← htc]
    rfl

private structure RidePreOutF where
  δ : List K
  ρ : List FE2
  dd : List FE2
  u : FE2
  o : List FE2
  st : RSt1F
  trBc : BitClaimF
  spBc : BitClaimF

private def RidePreOutF.dec (p : RidePreOutF) : RidePreOut :=
  ⟨p.δ, p.ρ.map FE2.toE2, p.dd.map FE2.toE2, FE2.toE2 p.u, p.o.map FE2.toE2, p.st.dec, p.trBc.dec, p.spBc.dec⟩

private def fRidePrefixH1 (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) : VF RidePreOutF :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint gRho 16) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint gSeg 4) fun lanes =>
  VF.bind fPreRidersProg fun st0 =>
  let cl0 := fFirst (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o')
  VF.bind (fLayer0RH1 Ti pw ev accP accY contRows cl0 st0) fun r0 =>
  VF.bind (fLayersHRH1 Ti pw ev accP accY contRows (List.range' 1 23) r0.1 r0.2) fun r23 =>
  VF.bind (fTreeEndFrob6 r23.1) fun trBc =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', r23.2, trBc, r23.2.spFrob⟩

private theorem tw_ridePrefixH1 (Ti : Ty.TInst6) (hTi : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (pw : ℕ → FK) {ev : List FE2 → FE2} (hev : PhiOk ev Ti.Q Ti.lay)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) :
    TwinF RidePreOutF.dec
      (ridePrefixH1 Ti pw (accP.map FE2.toE2, FE2.toE2 accY) contRows)
      (fRidePrefixH1 Ti pw ev accP accY contRows) := by
  have hOK := w1a_ptLens_ok
  rcases hP0 : ({} : PtLens).steps l0Plan with _ | p0
  · rw [hP0] at hOK; simp at hOK
  rw [hP0, Option.bind_some] at hOK
  rcases hPf : p0.afterLayers (List.range' 1 23) with _ | pf
  · rw [hPf] at hOK; simp at hOK
  unfold ridePrefixH1 fRidePrefixH1
  have hLs : ∀ L ∈ List.range' 1 23, segsLen (zPlan L) = 6 := by decide
  refine tw_bind (tw_kReads 4) fun δ =>
    tw_bind (tw_gPoint gRho 16) fun ρ =>
    tw_bind (tw_e2Reads 8) fun dd =>
    tw_bind (tw_e2Sample gU) fun u =>
    tw_bind (tw_e2Reads 21) fun o' =>
    tw_bind (tw_gPoint gSeg 4) fun lanes =>
    twP_bind twP_preRidersProg fun st0 hst0 => ?_
  have hcl0 : (fFirst (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o')).dec =
      firstClaimT (FE2.toE2 u :: ρ.map FE2.toE2) ((lanes.map FE2.toE2).take 2 ++ [0, 0, 0])
        (oLow (FE2.toE2 u) (dd.map FE2.toE2) ++ o'.map FE2.toE2) := by
    have h := fFirst_dec (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o')
    simpa [List.map_append, List.map_take, map_oLowF, toE2_zero'] using h
  rw [← hcl0]
  refine twP_bind (twP_layer0RH1 Ti hTi hlay pw hev accP accY contRows hP0 _ st0 hst0) fun r0 hr0 =>
    twP_bind (twP_layersHRH1 Ti hTi hlay pw hev accP accY contRows (List.range' 1 23) hLs p0 pf hPf r0.1 r0.2 hr0) fun r23 _ => ?_
  dsimp only [lcStD, id]
  have htail :
      (treeEndFrob6 18 r23.1.dec >>= fun trEn =>
        pure (⟨δ, ρ.map FE2.toE2, dd.map FE2.toE2, FE2.toE2 u,
          oLow (FE2.toE2 u) (dd.map FE2.toE2) ++ o'.map FE2.toE2,
          r23.2.dec, ⟨trEn.pt, trEn.om, trEn.v⟩, r23.2.dec.spFrob⟩ : RidePreOut)) =
      ((treeEndFrob6 18 r23.1.dec >>= fun en => pure (⟨en.pt, en.om, en.v⟩ : BitClaim)) >>= fun trBc =>
        pure (⟨δ, ρ.map FE2.toE2, dd.map FE2.toE2, FE2.toE2 u,
          oLow (FE2.toE2 u) (dd.map FE2.toE2) ++ o'.map FE2.toE2,
          r23.2.dec, trBc, r23.2.dec.spFrob⟩ : RidePreOut)) := by
    simp [VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  rw [htail]
  refine tw_bind (tw_treeEndFrob6 r23.1) fun trBc => tw_pure ?_
  simp only [RidePreOutF.dec, List.map_append, map_oLowF, RSt1F.dec]

/-- **Fast Wave 1A unified middle body** (`rideBodyH1` in `VF` over `FE2` + `fFrobEnd6B`). -/
def fRideBodyH1 (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (h : Digest) :
    VF (FClaim × List FClaim) :=
  VF.bind (fRidePrefixH1 Ti pw ev accP accY contRows) fun p =>
  VF.bind (fFrobEnd6B p.trBc p.spBc) fun fr =>
  VF.pure (fr.2.2, fStackedClaimsH1 h Ti p.δ p.ρ p.dd p.u p.o p.st)

/-- **Twin theorem for `fRideBodyH1`**. -/
theorem tw_rideBodyH1 (Ti : Ty.TInst6) (hTi : Ti.Ok) (hlay : QD.TyLayOk Ti)
    (pw : ℕ → FK) {ev : List FE2 → FE2} (hev : PhiOk ev Ti.Q Ti.lay)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (h : Digest) :
    TwinF (fun o : FClaim × List FClaim => (o.1.dec, o.2.map FClaim.dec))
      (rideBodyH1 Ti pw (accP.map FE2.toE2, FE2.toE2 accY) contRows h)
      (fRideBodyH1 Ti pw ev accP accY contRows h) := by
  unfold rideBodyH1 fRideBodyH1
  refine tw_bind (tw_ridePrefixH1 Ti hTi hlay pw hev accP accY contRows) fun p =>
    tw_bind (tw_frobEnd6B p.trBc p.spBc) fun fr => tw_pure ?_
  simp only [fStackedClaimsH1_dec, RidePreOutF.dec]


/-! ## Fast `m2B` + zero-GMP `rcB` + factored-region (`typedClaimsFX`) twin of `fRideBodyH1` -/

private def laneFormsCB (corr : ℕ → FE2) (ℓ : Array FE2) : Array FE2 :=
  laneFormsOf ((Array.range 25).map fun l => m2B (ℓ.getD (Lvm.keccakPi l) 0) (corr (rhoA.getD l 0)))
    ((Array.range 25).map fun l => m2B (ℓ.getD (Lvm.keccakPi l) 0) (corr ((rhoA.getD l 0 + 1) % 64)))

private theorem laneFormsCB_eq (corr : ℕ → FE2) (ℓ : Array FE2) :
    laneFormsCB corr ℓ = laneFormsC corr ℓ := by
  simp only [laneFormsCB, laneFormsC, m2B_mul]

private def laneReadB (eqZ : Array FE2) (w : Array FE2) : Array FE2 :=
  (Array.range 25).map fun l => sumRangeFE2 64 fun z => m2B (eqZ.getD z 0) (w.getD (64 * l + z) 0)

private theorem laneReadB_eq (eqZ w : Array FE2) :
    laneReadB eqZ w = Lvm6.H.laneRead eqZ w.toList := by
  simp only [laneReadB, Lvm6.H.laneRead]
  refine Array.map_congr_left fun l _ => ?_
  rw [sumRangeFE2_eq, sumF_map_range]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [m2B_mul, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

private def wrepLanesB : WRep → List FE2 → Array FE2 → Array FE2
  | .mat w, _, eqZ => laneReadB eqZ w
  | .tro pA _ ℓ _ _, q, _ => laneFormsCB (corrAFB (corrTabFB q pA)) ℓ

private theorem wrepLanesB_eq : wrepLanesB = WRep.lanes := by
  funext W q eqZ
  cases W with
  | mat w => exact laneReadB_eq eqZ w
  | tro pA _ ℓ _ _ => simp only [wrepLanesB, WRep.lanes, laneFormsCB_eq, corrAFB_eq, corrTabFB_eq]

private def slotAB (eL : Array FE2) (beta : FE2) (S : ℕ) : FE2 :=
  m2B (if S < 8 then beta else m2B beta beta) (eL.getD (S % 8) 0)

private theorem slotAB_eq (eL : Array FE2) (beta : FE2) (S : ℕ) :
    slotAB eL beta S = Lvm6.H.slotA eL beta S := by
  simp only [slotAB, Lvm6.H.slotA, m2B_mul]

private def slotBB (eL : Array FE2) (m0 m1 : FE2) (S : ℕ) : FE2 :=
  m2B (if S < 8 then m0 else m1) (eL.getD (S % 8) 0)

private theorem slotBB_eq (eL : Array FE2) (m0 m1 : FE2) (S : ℕ) :
    slotBB eL m0 m1 S = Lvm6.H.slotB eL m0 m1 S := by
  simp only [slotBB, Lvm6.H.slotB, m2B_mul]

private def hLaneWB (W eL : Array FE2) (m0 m1 beta kappa : FE2) : Array FE2 :=
  let lam := m2B (m2B m1 (eL.getD 7 0)) kappa
  (Array.range 25).map fun L =>
    let r := L / 5
    let x := L % 5
    let w (i : ℕ) : FE2 := W.getD (5 * r + i % 5) 0
    let a (h : ℕ) : FE2 := slotAB eL beta (5 * h + r)
    let b (h : ℕ) : FE2 := slotBB eL m0 m1 (5 * h + r)
    m2B lam (w x + w (x + 3)) +
      if x = 0 then a 0 + m2B (b 2) (w 3)
      else if x = 1 then m2B (b 0) (w 4) + m2B (b 1) (w 0)
      else if x = 2 then a 1
      else if x = 3 then m2B (b 1) (w 1) + m2B (b 2) (w 2)
      else a 2

private theorem hLaneWB_eq (W eL : Array FE2) (m0 m1 beta kappa : FE2) :
    hLaneWB W eL m0 m1 beta kappa = Lvm6.H.hLaneW W eL m0 m1 beta kappa := by
  simp only [hLaneWB, Lvm6.H.hLaneW, slotAB_eq, slotBB_eq, m2B_mul]

private def fLayerTailHB (c : LClaim) (point pHi : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fE2Sample gC2) fun beta =>
  let q := z6 pHi
  let A := eqKernelAFB q
  let eL := eqKernelAFB lv.1
  VF.pure ⟨lv.2 + m2B beta (m.getD 0 0 + m2B beta (m.getD 1 0 + eL.getD 7 0)), [], point,
    .tro q A (hLaneWB (wrepLanesB c.W q A) eL (m.getD 0 0) (m.getD 1 0) beta 1) (z6_length _)
      (eqKernelAFB_eq _)⟩

private theorem fLayerTailHB_eq : fLayerTailHB = fLayerTailH := by
  funext c point pHi lv
  simp only [fLayerTailHB, fLayerTailH, eqKernelAFB_eq, wrepLanesB_eq, hLaneWB_eq, m2B_mul]

private def treeOmFB (rtop ϱtop : FE2) (w : Array FE2) (ϱs : List FE2) : List FE2 :=
  let cP := m2B (1 + rtop) (1 + ϱtop)
  let cL := m2B rtop ϱtop
  let e8 := (List.range 8).map (eqAtFB ϱs) |>.toArray
  (List.range 64).map fun z =>
    sumRangeFE2 8 fun o =>
      let sh := shWF w o z
      m2B (e8.getD o 0) (m2B cP sh + (if o < 4 then m2B cL sh else 0))

private theorem eqAtFB_fun (r : List FE2) : eqAtFB r = E2V.eqAtF r := funext (eqAtFB_eq r)

private theorem treeOmFB_eq (rtop ϱtop : FE2) (w : Array FE2) (ϱs : List FE2) :
    treeOmFB rtop ϱtop w ϱs = treeOmF rtop ϱtop w ϱs := by
  unfold treeOmFB treeOmF
  refine List.map_congr_left fun z _ => ?_
  rw [sumRangeFE2_eq, sumF_map_range]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [eqAtFB_fun, m2B_mul]

private def spOmFB (rseg : List FE2) (w : Array FE2) (ϱs : List FE2) : List FE2 :=
  let eSeg := (List.range 8).map (eqAtFB rseg) |>.toArray
  let eSlot := (List.range 200).map (eqAtFB ϱs) |>.toArray
  (List.range 64).map fun z =>
    sumRangeFE2 8 fun m =>
      m2B (eSeg.getD m 0) (sumRangeFE2 25 fun l =>
        m2B (eSlot.getD (25 * m + l) 0) (w.getD (64 * l + z) 0))

private theorem spOmFB_eq (rseg : List FE2) (w : Array FE2) (ϱs : List FE2) :
    spOmFB rseg w ϱs = spOmF rseg w ϱs := by
  unfold spOmFB spOmF
  refine List.map_congr_left fun z _ => ?_
  rw [sumRangeFE2_eq, sumF_map_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sumRangeFE2_eq, sumF_map_range]
  simp only [eqAtFB_fun, m2B_mul]

private def eqPreFB : List FE2 → List FE2 → FE2
  | r :: rs, a :: as => m2B (1 + r + a) (eqPreFB rs as)
  | _, _ => 1

private theorem eqPreFB_eq : ∀ (a b : List FE2), eqPreFB a b = eqPre a b
  | r :: rs, a :: as => by rw [eqPreFB, eqPre, m2B_mul, eqPreFB_eq rs as]
  | [], _ => rfl
  | _ :: _, [] => rfl

private def virtFB (Ti : Ty.TInst6) (pw : ℕ → FK) (ry : List FE2) : FE2 :=
  let pb := QD.pubBase Ti
  let t := eqKernelAFB (ry.take 10)
  m2B (eqAtFB (ry.drop 10) (pb / 2 ^ 10))
      (sumRangeFE2 (2 ^ 10) fun j => FE2.mulK (t.getD j 0) (pw (pb + j))) +
    sumF ((QD.onesOf Ti).map fun R => eqAtFB (ry.drop R.log) (R.base / 2 ^ R.log))

private theorem virtFB_eq (Ti : Ty.TInst6) (pw : ℕ → FK) (ry : List FE2) :
    virtFB Ti pw ry = virtF Ti pw ry := by
  simp only [virtFB, virtF, eqKernelAFB_eq, eqAtFB_eq, sumRangeFE2_eq, sumF_map_range, m2B_mul]

private def startValFB (st : RSt1F) (r : Rider1) (k₀ : ℕ) : FE2 :=
  if k₀ > 0 then st.heldVal r
  else match r with
    | .spOut => st.spCst
    | .spL0 => st.spCl.value + iotaGB 12 0 st.spCl.point st.spCl.W.rcB
    | .spL1 => st.spCl.value + iotaGB 12 1 st.spCl.point st.spCl.W.rcB
    | .spL2 => st.spCl.value + iotaGB 12 2 st.spCl.point st.spCl.W.rcB
    | .spEnd => st.spCl.value
    | .link => 0
    | .zc => 0
    | .wire => wBatchF st.γ st.abc

private theorem startValFB_eq (st : RSt1F) (r : Rider1) (k₀ : ℕ) :
    startValFB st r k₀ = startValF st r k₀ := by
  unfold startValFB startValF
  split_ifs
  · rfl
  · cases r <;> simp only [WRep.rcB_eq]

private def fEndProg1B (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ)
    (r : Rider1) (pt : List FE2) (st : RSt1F) : VF (FE2 × RSt1F) :=
  match r with
  | .spOut =>
    VF.bind fReadF fun cout =>
    VF.pure (m2B (midWtMultiF (st.spSl.take 3) (st.spSl.drop 3) pt) cout,
      { st with spOmPt := pt, spCout := cout })
  | .spL0 | .spL1 | .spL2 =>
    VF.bind (fE2Reads 3) fun t =>
    VF.bind (fE2Sample gC2) fun beta =>
    let pRow := pt.take 15
    let pPos := pt.drop 15
    let zq := z6 pPos
    let A := eqKernelAFB zq
    let eqL := eqKernelAFB (pPos.drop 6)
    let endF := m2B (m2B (eqPreFB st.spCl.point pRow) (st.spCl.W.dotB zq A eqL))
      (t.getD 0 0 + m2B (1 + t.getD 1 0) (t.getD 2 0))
    let nxt : LClaim := ⟨t.getD 0 0 + m2B beta (t.getD 1 0 + m2B beta (t.getD 2 0)), [], pRow,
      .tro zq A (laneWAB eqL beta) (z6_length _) (eqKernelAFB_eq _)⟩
    VF.pure (endF, { st with spCl := nxt })
  | .spEnd =>
    VF.bind fReadF fun vSp =>
    let bc : BitClaimF :=
      ⟨st.spCl.point.take 12 ++ pt ++ bitsF 2 2,
        spOmFB (st.spCl.point.drop 12) st.spCl.W.arrB pt, vSp⟩
    VF.pure (vSp, { st with spFrob := bc })
  | .link =>
    VF.bind (fE2Reads 4) fun vals =>
    let endF := m2B (contShiftHB contRows (st.kchal.take 12) pt) (vals.getD 0 0) +
      m2B (eqPreFB (st.kchal.take 12) pt) (vals.getD 1 0 + vals.getD 2 0 + m2B (selXF 10 pt) (vals.getD 3 0))
    VF.pure (endF, { st with lkPt := pt, lkVals := vals })
  | .zc =>
    VF.bind (fE2Reads 3) fun v =>
    VF.bind (fE2Sample Ty.gGamma) fun γ =>
    let endF := m2B (eqPreFB st.τ pt) (m2B (v.getD 0 0) (v.getD 1 0) + v.getD 2 0)
    VF.pure (endF, { st with rx := pt, abc := v, γ := γ })
  | .wire =>
    VF.bind (fE2Reads 4) fun vs =>
    VF.bind (fE2Reads 4) fun rv =>
    VF.bind (fAcc ev accY accP (st.rx ++ pt) vs) fun _ =>
    let endF := m2B (wGF st.γ vs) (sumF rv + virtFB Ti pw pt)
    VF.pure (endF, { st with ry := pt, vs := vs, rv := rv })

private theorem foldl_mul_acc (x : FE2) : ∀ (a : FE2) (l : List FE2),
    l.foldl (· * ·) (x * a) = x * l.foldl (· * ·) a
  | _, [] => rfl
  | a, b :: bs => by
    simp only [List.foldl_cons, mul_assoc]
    exact foldl_mul_acc x (a * b) bs

private theorem eqPre_eq_eqEvalF : ∀ (a b : List FE2), eqPre a b = eqEvalF a b
  | r :: rs, a :: as => by
    simp only [eqPre, eqEvalF, List.zipWith_cons_cons, prodF, List.foldl_cons, one_mul,
      eqPre_eq_eqEvalF rs as]
    have h := foldl_mul_acc (1 + r + a) 1 (List.zipWith (fun x z => 1 + x + z) rs as)
    simpa only [mul_one] using h.symm
  | [], _ => rfl
  | _ :: _, [] => rfl

private theorem fEndProg1B_eq (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ)
    (r : Rider1) (pt : List FE2) (st : RSt1F) :
    fEndProg1B Ti pw ev accP accY contRows r pt st =
      fEndProg1 Ti pw ev accP accY contRows r pt st := by
  cases r <;> simp only [fEndProg1B, fEndProg1, eqPreFB_eq, eqPre_eq_eqEvalF, WRep.dotB_eq,
    eqKernelAFB_eq, laneWAB_eq, spOmFB_eq, WRep.arrB_eq, contShiftHB_eq, contShiftH_eq,
    contShiftFast_eq, virtFB_eq, m2B_mul]

private def fRunSegsB (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (count g : ℕ) :
    List Seg → FE2 → RSt1F → VF (List FE2 × FE2 × RSt1F)
  | [], cv, st => VF.pure ([], cv, st)
  | .plain m :: rest, cv, st =>
    VF.bind (fSumcheckB g cv count (List.replicate m none)) fun lv =>
    VF.bind (fRunSegsB Ti pw ev accP accY contRows count g rest lv.2 st) fun res =>
    VF.pure (lv.1 ++ res.1, res.2.1, res.2.2)
  | .ride r k₀ m false :: rest, cv, st =>
    VF.bind (fE2Sample gC1) fun μ =>
    let v0 := cv + m2B μ (startValFB st r k₀)
    VF.bind (fSumcheckB g v0 count (List.replicate m none)) fun lv =>
    VF.bind fReadF fun b =>
    let st' := st.setHeld r b (startPtF st r k₀ ++ lv.1)
    VF.bind (fRunSegsB Ti pw ev accP accY contRows count g rest (lv.2 + m2B μ b) st') fun res =>
    VF.pure (lv.1 ++ res.1, res.2.1, res.2.2)
  | .ride r k₀ m true :: rest, cv, st =>
    VF.bind (fE2Sample gC1) fun μ =>
    let v0 := cv + m2B μ (startValFB st r k₀)
    VF.bind (fSumcheckB g v0 count (List.replicate m none)) fun lv =>
    VF.bind (fEndProg1B Ti pw ev accP accY contRows r (startPtF st r k₀ ++ lv.1) st) fun er =>
    VF.bind (fRunSegsB Ti pw ev accP accY contRows count g rest (lv.2 + m2B μ er.1) er.2) fun res =>
    VF.pure (lv.1 ++ res.1, res.2.1, res.2.2)

private theorem fRunSegsB_eq (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (count g : ℕ) :
    ∀ (ss : List Seg) (cv : FE2) (st : RSt1F),
      fRunSegsB Ti pw ev accP accY contRows count g ss cv st =
        fRunSegs Ti pw ev accP accY contRows count g ss cv st
  | [], _, _ => rfl
  | .plain m :: rest, cv, st => by
    simp only [fRunSegsB, fRunSegs, fSumcheckB_eq, fRunSegsB_eq Ti pw ev accP accY contRows count g rest]
  | .ride r k₀ m false :: rest, cv, st => by
    simp only [fRunSegsB, fRunSegs, startValFB_eq, fSumcheckB_eq, m2B_mul,
      fRunSegsB_eq Ti pw ev accP accY contRows count g rest]
  | .ride r k₀ m true :: rest, cv, st => by
    simp only [fRunSegsB, fRunSegs, startValFB_eq, fSumcheckB_eq, fEndProg1B_eq, m2B_mul,
      fRunSegsB_eq Ti pw ev accP accY contRows count g rest]

private def fLayer0RH1B (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (claim : LClaim) (st : RSt1F) :
    VF (LClaim × RSt1F) :=
  VF.bind (fPackRoundsN gC3 claim.point (claim.value + iotaGT 0 claim.W.rcB)) fun vp =>
  VF.bind (fRunSegsB Ti pw ev accP accY contRows 4 gC3 l0Plan vp.1 st) fun r1 =>
  VF.bind (fVacRounds gC3 r1.2.1 4 3) fun r2 =>
  VF.bind (fLayerTailB claim vp.2 (r1.1 ++ r2.1, r2.2)) fun c' =>
  VF.pure (c', r1.2.2)

private theorem fLayer0RH1B_eq (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (claim : LClaim) (st : RSt1F) :
    fLayer0RH1B Ti pw ev accP accY contRows claim st =
      fLayer0RH1 Ti pw ev accP accY contRows claim st := by
  simp only [fLayer0RH1B, fLayer0RH1, WRep.rcB_eq, fRunSegsB_eq, fLayerTailB_eq]

private def fLayerHRH1B (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (L : ℕ) (claim : LClaim) (st : RSt1F) :
    VF (LClaim × RSt1F) :=
  VF.bind (fPackRoundsN gC3 claim.point (claim.value + iotaGT L claim.W.rcB)) fun vp =>
  VF.bind (fRunSegsB Ti pw ev accP accY contRows 4 gC3 (zPlan L) vp.1 st) fun rz =>
  VF.bind (fRunSegsB Ti pw ev accP accY contRows 3 gC2 (sPlan L) rz.2.1 rz.2.2) fun rs =>
  VF.bind (fLayerTailHB claim vp.2 rz.1 (rs.1, rs.2.1)) fun c' =>
  VF.pure (c', rs.2.2)

private theorem fLayerHRH1B_eq (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (L : ℕ) (claim : LClaim) (st : RSt1F) :
    fLayerHRH1B Ti pw ev accP accY contRows L claim st =
      fLayerHRH1 Ti pw ev accP accY contRows L claim st := by
  simp only [fLayerHRH1B, fLayerHRH1, WRep.rcB_eq, fRunSegsB_eq, fLayerTailHB_eq]

private def fLayersHRH1B (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) :
    List ℕ → LClaim → RSt1F → VF (LClaim × RSt1F)
  | [], claim, st => VF.pure (claim, st)
  | L :: Ls, claim, st =>
    VF.bind (fLayerHRH1B Ti pw ev accP accY contRows L claim st) fun r =>
    fLayersHRH1B Ti pw ev accP accY contRows Ls r.1 r.2

private theorem fLayersHRH1B_eq (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) :
    ∀ (Ls : List ℕ) (claim : LClaim) (st : RSt1F),
      fLayersHRH1B Ti pw ev accP accY contRows Ls claim st =
        fLayersHRH1 Ti pw ev accP accY contRows Ls claim st
  | [], _, _ => rfl
  | L :: Ls, claim, st => by
    simp only [fLayersHRH1B, fLayersHRH1, fLayerHRH1B_eq,
      fLayersHRH1B_eq Ti pw ev accP accY contRows Ls]

private def fPreRidersProgB : VF RSt1F :=
  VF.bind (fE2Samples Ty.gTau Lvm.Typed.xVars) fun τ =>
  VF.bind (fE2Samples gC1 12) fun spR =>
  VF.bind (fE2Reads 25) fun spV =>
  VF.bind (fGPoint gSegB 7) fun spSl =>
  VF.bind fReadF fun spCst =>
  VF.bind (fE2Samples gC1 17) fun kchal =>
  VF.pure
    { τ := τ
      spR := spR
      spV := spV
      spSl := spSl
      spCst := spCst
      kchal := kchal
      spCl := fFirstMultiB spR (spSl.take 3) (spSl.drop 3) spV spCst }

private theorem fPreRidersProgB_eq : fPreRidersProgB = fPreRidersProg := by
  simp only [fPreRidersProgB, fPreRidersProg, fFirstMultiB_eq]

private def fTreeEndFrob6B (cl : LClaim) : VF BitClaimF :=
  VF.bind (fSumcheckB gC2 (treeV'F 18 (toKFB cl)) 3 (List.replicate 4 none)) fun lv =>
  VF.pure ⟨cl.point.take 17 ++ lv.1 ++ [0],
    treeOmFB (cl.point.getD 17 0) (lv.1.getD 0 0) cl.W.arrB (lv.1.drop 1), lv.2⟩

private theorem fTreeEndFrob6B_eq (cl : LClaim) : fTreeEndFrob6B cl = fTreeEndFrob6 cl := by
  simp only [fTreeEndFrob6B, fTreeEndFrob6, fSumcheckB_eq, toKFB_eq, treeOmFB_eq, WRep.arrB_eq]

/-- Fast stacked claims with factored region claims (`typedClaimsFX`) and `m2B` point/lane/CM evaluators. -/
def fStackedClaimsH1X (h : Digest) (Ti : Ty.TInst6)
    (δ : List K) (ρ dd : List FE2) (u : FE2) (o : List FE2) (st : RSt1F) : List FClaim :=
  let trOut : TreeOutF := ⟨δ, ρ, dd, u, o, ⟨[], ⟨0, [], [], .mat #[]⟩⟩, ⟨[], [], []⟩⟩
  let treeSt : List FClaim := (treeColsF 18 h trOut).map pcFB
  let spSt : List FClaim :=
    pcFB (st.spR ++ st.spOmPt ++ bitsF 2 2, st.spCout) ::
      ((List.range 25).map (fun l => pcFB (st.spR ++ bitsF (736 + l) 10, st.spV.getD l 0)) ++
        [laneSFB (st.kchal.drop 12) st.lkPt 736 25 10 (st.lkVals.getD 0 0),
          laneSFB (st.kchal.drop 12) st.lkPt 512 25 10 (st.lkVals.getD 1 0),
          cMFB st.lkPt (st.kchal.drop 12) (st.lkVals.getD 2 0),
          laneSFB (st.kchal.drop 12) (st.lkPt.take 10) 2848 17 12 (st.lkVals.getD 3 0)])
  let tc := typedClaimsFX Ti st.ry st.rv
  let tySt : List FClaim := tc.1.map recClaimF ++ tc.2
  treeSt ++ spSt ++ tySt

theorem fStackedClaimsH1X_eq (h : Digest) (Ti : Ty.TInst6) (hregs : regsOkB Ti = true)
    (δ : List K) (ρ dd : List FE2) (u : FE2) (o : List FE2) (st : RSt1F) :
    fStackedClaimsH1X h Ti δ ρ dd u o st = fStackedClaimsH1 h Ti δ ρ dd u o st := by
  simp only [fStackedClaimsH1X, fStackedClaimsH1, pcFB_eq, laneSFB_eq, cMFB_eq,
    typedClaimsFX_eq Ti hregs]

private def fRidePrefixH1B (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) : VF RidePreOutF :=
  VF.bind (fKReads 4) fun δ =>
  VF.bind (fGPoint gRho 16) fun ρ =>
  VF.bind (fE2Reads 8) fun dd =>
  VF.bind (fE2Sample gU) fun u =>
  VF.bind (fE2Reads 21) fun o' =>
  VF.bind (fGPoint gSeg 4) fun lanes =>
  VF.bind fPreRidersProgB fun st0 =>
  let cl0 := fFirstB (u :: ρ) (lanes.take 2 ++ [0, 0, 0]) (oLowF u dd ++ o')
  VF.bind (fLayer0RH1B Ti pw ev accP accY contRows cl0 st0) fun r0 =>
  VF.bind (fLayersHRH1B Ti pw ev accP accY contRows (List.range' 1 23) r0.1 r0.2) fun r23 =>
  VF.bind (fTreeEndFrob6B r23.1) fun trBc =>
  VF.pure ⟨δ, ρ, dd, u, oLowF u dd ++ o', r23.2, trBc, r23.2.spFrob⟩

private theorem fRidePrefixH1B_eq (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) :
    fRidePrefixH1B Ti pw ev accP accY contRows = fRidePrefixH1 Ti pw ev accP accY contRows := by
  simp only [fRidePrefixH1B, fRidePrefixH1, fPreRidersProgB_eq, fFirstB_eq, fLayer0RH1B_eq,
    fLayersHRH1B_eq, fTreeEndFrob6B_eq]

/-- **Fast `m2B` + factored-region Wave 1A unified middle body** (`= fRideBodyH1` under `regsOkB Ti`). -/
def fRideBodyH1X (Ti : Ty.TInst6) (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (h : Digest) :
    VF (FClaim × List FClaim) :=
  VF.bind (fRidePrefixH1B Ti pw ev accP accY contRows) fun p =>
  VF.bind (fFrobEnd6B p.trBc p.spBc) fun fr =>
  VF.pure (fr.2.2, fStackedClaimsH1X h Ti p.δ p.ρ p.dd p.u p.o p.st)

theorem fRideBodyH1X_eq (Ti : Ty.TInst6) (hregs : regsOkB Ti = true)
    (pw : ℕ → FK) (ev : List FE2 → FE2)
    (accP : List FE2) (accY : FE2) (contRows : List ℕ) (h : Digest) :
    fRideBodyH1X Ti pw ev accP accY contRows h = fRideBodyH1 Ti pw ev accP accY contRows h := by
  simp only [fRideBodyH1X, fRideBodyH1, fRidePrefixH1B_eq, fStackedClaimsH1X_eq h Ti hregs]

end Lvm6.RideH1
