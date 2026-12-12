-- New for H6 (shape B, helper L3): computable twins of the shape-B sponge body (`Lvm6PhBSp.spongeBodyB`): the
-- two-half link `ksLinkProgE2H` (selector `Π_{xl ≤ j < hh} ρ'_j`), claim 30 (link `M`, two stream slots) in the
-- closed form of `Lvm6VTwC` (`cmTabF`), and the sponge output `spSB` as fast claims.
import Lvm6VTwC
import Lvm6PhBSp
import Lvm6KMultiTw

/-!
# Fast twins: the shape-B sponge body

* **`fLinkHalfB`**, **`tw_linkHalfB`**: `ksLinkProgE2H hh xl rows` (as `fKsLink` with `selXF xl (ρ'.take hh)`).
* `cMB_weight` (claim 30's weight = `(Σ_t eq(ρ'_13, t)·eq(pt_{18..22}, 14 + t))·cmTab`), `cMBF`, `cMBF_dec`.
* `spSBF`, **`spSBF_dec`**; **`fSpongeBodyB`**, **`tw_spongeBodyB : TwinF PhF.dec SPB.spongeBodyB fSpongeBodyB`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset

/-! ## The two-half link -/

/-- `KsH.linkVals` in the word field. -/
def linkValsF (sh eq sel fin : FE2) (v3 : List FE2) : List FE2 :=
  [v3.getD 0 0, (fin + sh * v3.getD 0 0) * eq⁻¹ + v3.getD 1 0 + sel * v3.getD 2 0, v3.getD 1 0, v3.getD 2 0]

theorem map_linkValsF (sh eq sel fin : FE2) (v3 : List FE2) :
    (linkValsF sh eq sel fin v3).map FE2.toE2 =
      KsH.linkVals (FE2.toE2 sh) (FE2.toE2 eq) (FE2.toE2 sel) (FE2.toE2 fin) (v3.map FE2.toE2) := by
  simp only [linkValsF, KsH.linkVals, List.map_cons, List.map_nil, toE2_add', toE2_mul', FE2.toE2_inv,
    toE2_getD]

/-- **Fast `ksLinkProgE2H hh xl rows`** (`link-in`: `in` derived). -/
def fLinkHalfB (hh xl : ℕ) (rows : List ℕ) : VF (List FE2 × (List FE2 × FE2) × List FE2) :=
  VF.bind (fE2Samples gC1 (hh + 1 + 5)) fun kchal =>
  VF.bind (fSumcheck gC2 0 3 (List.replicate (hh + 1) none)) fun kshift =>
  VF.bind (fE2Reads 3) fun v3 =>
  let vals := linkValsF (contShiftFast rows (kchal.take (hh + 1)) kshift.1) (eqEvalF (kchal.take (hh + 1)) kshift.1) (selXF xl (kshift.1.take hh)) kshift.2 v3
  VF.guard (decide (kshift.2 = contShiftFast rows (kchal.take (hh + 1)) kshift.1 * vals.getD 0 0 +
      eqEvalF (kchal.take (hh + 1)) kshift.1 *
        (vals.getD 1 0 + vals.getD 2 0 + selXF xl (kshift.1.take hh) * vals.getD 3 0)))
    (VF.pure (kchal, kshift, vals))

theorem tw_linkHalfB (hh xl : ℕ) (rows : List ℕ) :
    TwinF lkD (KsH.ksLinkProgE2H hh xl rows) (fLinkHalfB hh xl rows) := by
  unfold KsH.ksLinkProgE2H
  refine tw_bind (tw_e2Samples _ _) fun kchal => ?_
  refine tw_bind (tw_sumcheckPlain gC2 3 (hh + 1) 0) fun kshift => ?_
  refine tw_bind (tw_e2Reads 3) fun v3 => ?_
  have hv : KsH.linkVals (contShiftF rows ((kchal.map FE2.toE2).take (hh + 1)) (scD kshift).1)
      (eqEvalF ((kchal.map FE2.toE2).take (hh + 1)) (scD kshift).1) (KsH.selXHF hh xl (scD kshift).1)
      (scD kshift).2 (v3.map FE2.toE2) =
      (linkValsF (contShiftFast rows (kchal.take (hh + 1)) kshift.1) (eqEvalF (kchal.take (hh + 1)) kshift.1) (selXF xl (kshift.1.take hh)) kshift.2 v3).map FE2.toE2 := by
    rw [map_linkValsF, contShiftFast_eq]
    simp only [scD, ← coe_tE, map_contShiftF, map_eqEvalF, KsH.selXHF, selXF, map_prodF, List.map_take,
      List.map_drop]
  dsimp only
  rw [hv]
  generalize linkValsF (contShiftFast rows (kchal.take (hh + 1)) kshift.1) (eqEvalF (kchal.take (hh + 1)) kshift.1) (selXF xl (kshift.1.take hh)) kshift.2 v3 = vals
  refine tw_guard _ _ ?_ (tw_pure rfl)
  refine Iff.trans (Eq.congr_right ?_) (toE2_eq_iff _ _)
  rw [contShiftFast_eq]
  simp only [scD, ← coe_tE, map_add, map_mul, map_contShiftF, map_eqEvalF, map_getD, KsH.selXHF, selXF,
    map_prodF, List.map_take, List.map_drop]

/-! ## Claim 30 in closed form -/

theorem cMB_weight (lam ρ pt : List E2) :
    ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 7168), eqAtF lam i.1 *
      (eqAtF [ρ.getD 13 0] i.2.1 * eqAtF (ρ.take 13) i.2.2) *
      eqPt (bitsF (17 * i.2.2 + i.1 + 2 ^ 18 * SPB.streamSlotB i.2.1) 23) pt =
    (∑ t ∈ range 2, eqAtF [ρ.getD 13 0] t * eqAtF ((pt.take 23).drop 18) (SPB.streamSlotB t)) *
      C44.cmTab (ρ.take 13) lam ((pt.take 23).take 18) 7168 17 0 := by
  rw [Finset.sum_mul]
  have h : ∀ t ∈ range 2, eqAtF [ρ.getD 13 0] t * eqAtF ((pt.take 23).drop 18) (SPB.streamSlotB t) *
      C44.cmTab (ρ.take 13) lam ((pt.take 23).take 18) 7168 17 0 =
      eqAtF [ρ.getD 13 0] t * ∑ j ∈ range 17 ×ˢ range 7168, eqAtF lam j.1 * eqAtF (ρ.take 13) j.2 *
        eqPt (bitsF (17 * j.2 + j.1 + 2 ^ 18 * SPB.streamSlotB t) 23) pt := by
    intro t _
    rw [C44.cMW_eqW 23 18 (SPB.streamSlotB t) 7168 (by norm_num), mul_assoc]
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_product, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem cMB_fst (lk : SP.LinkOut) (pt : List E2) :
    (SPB.cMB lk).1 pt = (∑ t ∈ range 2, eqAtF [lk.2.1.1.getD 13 0] t * eqAtF ((pt.take 23).drop 18) (SPB.streamSlotB t)) *
      C44.cmTab (lk.2.1.1.take 13) (lk.1.drop 14) ((pt.take 23).take 18) 7168 17 0 := by
  rw [← cMB_weight]
  unfold SPB.cMB
  dsimp only

/-- **Claim 30 as a fast claim** (`ρ'`, `λ`, value). -/
def cMBF (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => (∑ t ∈ range 2, eqAtF [ρ'.getD 13 0] t * eqAtF ((x.take 23).drop 18) (SPB.streamSlotB t)) *
      (cmTabF (ρ'.take 13) lam ((x.take 23).take 18) 7168 17).getD 0 0, v⟩

theorem cMBF_dec (lk : LkF) : (cMBF lk.2.1.1 (lk.1.drop 14) (lk.2.2.getD 2 0)).dec = SPB.cMB (lkD lk) := by
  simp only [FClaim.dec, cMBF]
  refine Prod.ext (funext fun x => ?_) (toE2_getD _ _)
  dsimp only
  rw [cMB_fst, toE2_mul', cmTabF_spec _ _ _ _ _ _ (by norm_num), ← coe_tE, map_sum]
  simp only [map_mul, map_eqAtF, List.map_cons, List.map_nil, map_getD, coe_tE, List.map_drop, List.map_take,
    map_toE2_ofE2, lkD, scD, toE2_getD]

/-! ## The sponge output -/

/-- **The shape-B sponge output** (`SPB.spSB`) in the word field. -/
def spSBF (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 0 1, o.2.2.2.s⟩,
    pcF (o.1 ++ o.2.2.1.ϱm ++ bitsF 0 1, o.2.2.1.cout) ::
      ((List.range 25).map (fun l => pcF (o.1 ++ bitsF (200 + l) 9, o.2.1.getD l 0)) ++
        [laneSF (lk.1.drop 14) lk.2.1.1 200 25 9 (lk.2.2.getD 0 0),
          laneSF (lk.1.drop 14) lk.2.1.1 0 25 9 (lk.2.2.getD 1 0),
          cMBF lk.2.1.1 (lk.1.drop 14) (lk.2.2.getD 2 0),
          laneSF (lk.1.drop 14) (lk.2.1.1.take 10 ++ [lk.2.1.1.getD 13 0]) 1824 17 12 (lk.2.2.getD 3 0)]))

theorem spSBF_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : LkF) :
    PhF.dec (spSBF o lk) = SPB.spSB (spD o) (lkD lk) := by
  simp only [PhF.dec, spSBF, SPB.spSB, SliceF.dec, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.map_nil, pcF_dec, pcDec, laneSF_dec, cMBF_dec, SPB.cOutB, SPB.cTiedB, SPB.cYB,
    SPB.cInB, SPB.cXB, spD, coreD, lkD, scD, HeadOutF.dec, EndOutF.dec, toE2_getD, List.map_drop, List.map_take,
    ← coe_tE, map_bitsF tE, map_getD, Nat.zero_add]
  all_goals rfl

/-! ## The sponge body -/

/-- **Fast `SPB.spongeBodyB`**: multi-segment caller at `h = 14`, the two-half link, the placement. -/
def fSpongeBodyB : VF PhF :=
  VF.bind (fSpCaller6Multi 14) fun o => VF.bind (fLinkHalfB 13 10 SPB.contRowsB) fun lk => VF.pure (spSBF o lk)

theorem tw_spongeBodyB : TwinF PhF.dec SPB.spongeBodyB fSpongeBodyB := by
  unfold SPB.spongeBodyB fSpongeBodyB
  exact tw_bind (tw_spCaller6Multi 14) fun o => tw_bind (tw_linkHalfB 13 10 SPB.contRowsB) fun lk =>
    tw_pure (spSBF_dec o lk)

end Lvm6.V
