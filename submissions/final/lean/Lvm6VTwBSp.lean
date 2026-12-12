-- New for H6 (shape B, helper L3): computable twins of the shape-B sponge body (`Lvm6PhBSp.spongeBodyB`): the
-- link's `M` weight (two stream slots) in the closed form of `Lvm6VTwC` (`cmTabF`), `b1-link`'s claim 28 (the
-- zero test at `(ρ, λ)`, `contShift` at the point), and the sponge output `spSB` as fast claims.
import Lvm6VTwC
import Lvm6PhBSp
import Lvm6KMultiTw

/-!
# Fast twins: the shape-B sponge body

* `cMB_weight` (the link `M` weight = `(Σ_t eq(ρ'_13, t)·eq(pt_{18..22}, 14 + t))·cmTab`), `cMBF`, `cMBF_dec`.
* `wYB_eq`, `cLinkBF`, **`cLinkBF_dec`** (`b1-link`); `spSBF`, **`spSBF_dec`**; **`fSpongeBodyB`**, **`tw_spongeBodyB : TwinF PhF.dec SPB.spongeBodyB fSpongeBodyB`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset

/-! ## The link's `M` weight in closed form -/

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

/-! ## Claim 2 (`b1-mid`) in closed form -/

/-- `eqPt` of a concatenation (any lengths). -/
theorem eqPt_appendB : ∀ (a b x : List E2),
    eqPt (a ++ b) x = eqPt a (x.take a.length) * eqPt b (x.drop a.length)
  | [], b, x => by simp [eqPt]
  | _ :: _, _, [] => by simp [eqPt]
  | a0 :: a, b, x0 :: x => by
    rw [List.cons_append, C44.eqPt_cons', eqPt_appendB a b x, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons, C44.eqPt_cons', mul_assoc]

/-- Claim 2's weight factors as `eq(r, pt_{<|r|})·midWt(r_seg, r_lane, pt_{|r|..|r|+9})`. -/
theorem cOutB_fst (o : K.SpOut) (pt : List E2) :
    (SPB.cOutB o).1 pt = eqPt o.1 (pt.take o.1.length) *
      KB.midWtB (o.2.2.1.sl.take 3) (o.2.2.1.sl.drop 3) ((pt.drop o.1.length).take 9) := by
  unfold SPB.cOutB KB.midWtB
  dsimp only
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eqPt_appendB, C44.eqPt_bitsF']
  ring

/-- **Claim 2 as a fast claim** (`r`, `r_seg ‖ r_lane`, value `c_st`). -/
def cOutBF (r sl : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => eqPtF r (x.take r.length) * midWtMultiF (sl.take 3) (sl.drop 3) ((x.drop r.length).take 9), v⟩

theorem cOutBF_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) :
    (cOutBF o.1 o.2.2.1.sl o.2.2.1.cout).dec = SPB.cOutB (spD o) := by
  refine Prod.ext (funext fun x => ?_) rfl
  rw [cOutB_fst]
  simp only [FClaim.dec, cOutBF, toE2_mul', toE2_eqPtF, toE2_midWtMultiF, List.map_take, List.map_drop,
    map_toE2_ofE2, List.length_map, spD, coreD, HeadOutF.dec]

/-! ## Claim 28 (`b1-link`) in closed form -/

/-- The shifted-`Y` weight factors as `contShift(ρ, pt_{<14})·Σ_ℓ ω_ℓ·eq(bits(200 + ℓ), pt_{≥14})`. -/
theorem wYB_eq (kc pt : List E2) : SPB.wYB kc pt =
    contShiftF SPB.contRowsB (kc.take 14) (pt.take 14) *
      ∑ l ∈ range 25, eqAtF (kc.drop 14) l * eqPt ([] ++ bitsF (200 + l) 9) (pt.drop 14) := by
  unfold SPB.wYB
  rw [contShiftF_eq 14 SPB.contRowsB_nodup SPB.contRowsB_bounds, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eqPt_appendB, bitsF_length, C44.eqPt_bitsF', List.take_take, min_self, List.nil_append]
  ring

/-- **Claim 28 as a fast claim** (the coordinates `kc = ρ ‖ λ`; value 0): `contShift` at the point's row bits
times the `Y` lanes, `in`, `M` (`cmTabF`), the selector times `X`. -/
def cLinkBF (kc : List FE2) : FClaim :=
  ⟨fun x => contShiftFast SPB.contRowsB (kc.take 14) (x.take 14) *
        (laneSF (kc.drop 14) [] 200 25 9 0).f (x.drop 14) +
      (laneSF (kc.drop 14) (kc.take 14) 0 25 9 0).f x + (cMBF (kc.take 14) (kc.drop 14) 0).f x +
      selXF 10 ((kc.take 14).take 13) *
        (laneSF (kc.drop 14) ((kc.take 14).take 10 ++ [(kc.take 14).getD 13 0]) 1824 17 12 0).f x, 0⟩

theorem lkD_lkOfB (kc : List FE2) : lkD (kc, (kc.take 14, 0), []) = SPB.lkOfB (kc.map FE2.toE2) := by
  simp [lkD, scD, SPB.lkOfB, List.map_take, toE2_zero']

theorem cLinkBF_dec (kc : List FE2) : (cLinkBF kc).dec = SPB.cLinkB (kc.map FE2.toE2) := by
  refine Prod.ext (funext fun x => ?_) toE2_zero'
  have h1 := congrFun (congrArg Prod.fst (laneSF_dec (kc.drop 14) [] 200 25 9 0)) (x.drop 14)
  have h2 := congrFun (congrArg Prod.fst (laneSF_dec (kc.drop 14) (kc.take 14) 0 25 9 0)) x
  have h3 := congrFun (congrArg Prod.fst (cMBF_dec (kc, (kc.take 14, 0), []))) x
  have h4 := congrFun (congrArg Prod.fst
    (laneSF_dec (kc.drop 14) ((kc.take 14).take 10 ++ [(kc.take 14).getD 13 0]) 1824 17 12 0)) x
  rw [lkD_lkOfB] at h3
  simp only [FClaim.dec] at h1 h2 h3 h4
  have hs : FE2.toE2 (selXF 10 ((kc.take 14).take 13)) = KsH.selXHF 13 10 ((kc.map FE2.toE2).take 14) := by
    simp only [KsH.selXHF, selXF, ← coe_tE, map_prodF, List.map_take, List.map_drop]
  have hc : FE2.toE2 (contShiftFast SPB.contRowsB (kc.take 14) ((x.map FE2.ofE2).take 14)) =
      contShiftF SPB.contRowsB ((kc.map FE2.toE2).take 14) (x.take 14) := by
    rw [contShiftFast_eq, ← coe_tE, map_contShiftF, coe_tE, List.map_take, List.map_take, map_toE2_ofE2]
  simp only [FClaim.dec, cLinkBF, SPB.cLinkB, toE2_add', toE2_mul', hs, hc]
  rw [wYB_eq]
  simp only [List.map_drop, List.map_take, List.getD_nil] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  simp only [SPB.cInB, SPB.cXB, SPB.lkOfB, List.map_nil, List.map_append, List.map_cons, Nat.zero_add,
    List.map_drop, List.map_take, toE2_getD, List.take_take]

/-! ## The sponge output -/

/-- **The shape-B sponge output** (`SPB.spSB`) in the word field. -/
def spSBF (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (kc : List FE2) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 0 1, o.2.2.2.s⟩,
    cOutBF o.1 o.2.2.1.sl o.2.2.1.cout ::
      ((List.range 25).map (fun l => pcF (o.1 ++ bitsF (200 + l) 9, o.2.1.getD l 0)) ++ [cLinkBF kc]))

theorem spSBF_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (kc : List FE2) :
    PhF.dec (spSBF o kc) = SPB.spSB (spD o) (kc.map FE2.toE2) := by
  rw [show SPB.spSB (spD o) (kc.map FE2.toE2) = ⟨⟨(spD o).2.2.2.pt ++ bitsF 0 1, fun z ↦ (spD o).2.2.2.s.getD z 0⟩,
    SPB.cOutB (spD o) :: ((List.range 25).map (SPB.cTiedB (spD o)) ++
      [SPB.cLinkB (kc.map FE2.toE2)])⟩ from rfl, ← cOutBF_dec, ← cLinkBF_dec]
  simp only [PhF.dec, spSBF, SliceF.dec, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.map_nil, pcF_dec, pcDec, SPB.cTiedB, spD, coreD, scD, HeadOutF.dec, EndOutF.dec,
    toE2_getD, List.map_drop, List.map_take, ← coe_tE, map_bitsF tE, map_getD, Nat.zero_add]
  all_goals rfl

/-! ## The sponge body -/

/-- **Fast `SPB.spongeBodyB`**: multi-segment caller at `h = 14`, the link's coordinates, the placement. -/
def fSpongeBodyB : VF PhF :=
  VF.bind (fSpCaller6Multi 14) fun o => VF.bind (fE2Samples gC1 (13 + 1 + 5)) fun kc => VF.pure (spSBF o kc)

theorem tw_spongeBodyB : TwinF PhF.dec SPB.spongeBodyB fSpongeBodyB := by
  unfold SPB.spongeBodyB fSpongeBodyB KsH.ksLinkProgB
  exact tw_bind (tw_spCaller6Multi 14) fun o => tw_bind (tw_e2Samples _ _) fun kc =>
    tw_pure (spSBF_dec o kc)

end Lvm6.V
