-- Fast computable twins of the shape-B sponge body (`Lvm6PhBSp.spongeBodyB`, `M = 22`, `h = 13`, `hh = 12`).
import Lvm6VTwC
import Lvm6PhBSp
import Lvm6KMultiTwB

/-!
# Fast twins: the shape-B sponge body (`M = 22`, `κ_s = 13`)

* `cMB_weight` (`(Σ_t eq(ρ_12, t)·eq(pt_{16..21}, 30 + t))·cmTab`), `cMBF`, `cMBF_dec`.
* `cOutB_fst`, `cOutBF`, `cOutBF_dec` (`b1-mid`).
* `wYB_eq`, `cLinkBF`, `cLinkBF_dec` (`b1-link`).
* `spSBF`, `spSBF_dec`; **`fSpongeBodyB`**, **`tw_spongeBodyB : TwinF PhF.dec SPB.spongeBodyB fSpongeBodyB`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.VBMulti
open Finset

/-! ## The link's `M` weight in closed form -/

theorem streamWeight (X : ℕ) (hX : 17 * X ≤ 2 ^ 16) (lam ρ pt : List E2) :
    ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range X), eqAtF lam i.1 *
      (eqAtF [ρ.getD 12 0] i.2.1 * eqAtF (ρ.take 12) i.2.2) *
      eqPt (bitsF (17 * i.2.2 + i.1 + 2 ^ 16 * SPB.streamSlotB i.2.1) 22) pt =
    (∑ t ∈ range 2, eqAtF [ρ.getD 12 0] t * eqAtF ((pt.take 22).drop 16) (SPB.streamSlotB t)) *
      C44.cmTab (ρ.take 12) lam ((pt.take 22).take 16) X 17 0 := by
  rw [Finset.sum_mul]
  have h : ∀ t ∈ range 2, eqAtF [ρ.getD 12 0] t * eqAtF ((pt.take 22).drop 16) (SPB.streamSlotB t) *
      C44.cmTab (ρ.take 12) lam ((pt.take 22).take 16) X 17 0 =
      eqAtF [ρ.getD 12 0] t * ∑ j ∈ range 17 ×ˢ range X, eqAtF lam j.1 * eqAtF (ρ.take 12) j.2 *
        eqPt (bitsF (17 * j.2 + j.1 + 2 ^ 16 * SPB.streamSlotB t) 22) pt := by
    intro t _
    rw [C44.cMW_eqW 22 16 (SPB.streamSlotB t) X hX, mul_assoc]
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_product, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem cMB_weight (lam ρ pt : List E2) :
    ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 3072), eqAtF lam i.1 *
      (eqAtF [ρ.getD 12 0] i.2.1 * eqAtF (ρ.take 12) i.2.2) *
      eqPt (bitsF (17 * i.2.2 + i.1 + 2 ^ 16 * SPB.streamSlotB i.2.1) 22) pt =
    (∑ t ∈ range 2, eqAtF [ρ.getD 12 0] t * eqAtF ((pt.take 22).drop 16) (SPB.streamSlotB t)) *
      C44.cmTab (ρ.take 12) lam ((pt.take 22).take 16) 3072 17 0 := by
  rw [Finset.sum_mul]
  have h : ∀ t ∈ range 2, eqAtF [ρ.getD 12 0] t * eqAtF ((pt.take 22).drop 16) (SPB.streamSlotB t) *
      C44.cmTab (ρ.take 12) lam ((pt.take 22).take 16) 3072 17 0 =
      eqAtF [ρ.getD 12 0] t * ∑ j ∈ range 17 ×ˢ range 3072, eqAtF lam j.1 * eqAtF (ρ.take 12) j.2 *
        eqPt (bitsF (17 * j.2 + j.1 + 2 ^ 16 * SPB.streamSlotB t) 22) pt := by
    intro t _
    rw [C44.cMW_eqW 22 16 (SPB.streamSlotB t) 3072 (by norm_num), mul_assoc]
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_product, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem cMB_fst (lk : SP.LinkOut) (pt : List E2) :
    (SPB.cMB lk).1 pt = (∑ t ∈ range 2, eqAtF [lk.2.1.1.getD 12 0] t * eqAtF ((pt.take 22).drop 16) (SPB.streamSlotB t)) *
      C44.cmTab (lk.2.1.1.take 12) (lk.1.drop 13) ((pt.take 22).take 16) 3072 17 0 := by
  rw [← cMB_weight]
  unfold SPB.cMB
  dsimp only

/-- **Link `M` as a fast claim** (`ρ`, `λ`, value). -/
def cMBF (ρ' lam : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => (∑ t ∈ range 2, eqAtF [ρ'.getD 12 0] t * eqAtF ((x.take 22).drop 16) (SPB.streamSlotB t)) *
      (cmTabF (ρ'.take 12) lam ((x.take 22).take 16) 3072 17).getD 0 0, v⟩

theorem cMBF_dec (lk : LkF) : (cMBF lk.2.1.1 (lk.1.drop 13) (lk.2.2.getD 2 0)).dec = SPB.cMB (lkD lk) := by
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
theorem midWeight (r sl : List E2) (pt : List E2) :
    SPB.wMidB r sl pt = eqPt r (pt.take r.length) *
      KBB.midWtB (sl.take 3) (sl.drop 3) ((pt.drop r.length).take 9) := by
  unfold SPB.wMidB SPB.lwB KBB.midWtB
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eqPt_appendB, C44.eqPt_bitsF', List.drop_drop]
  ring

/-! ## Y1 (virtual `Y` rows): closed forms in the word field -/

/-- The rows `x + 1` (13 bits, both halves) whose predecessor's `Y` is virtual (`x % 4096 < 3008`). -/
def yVirtRows : List ℕ := List.range' 1 3008 ++ List.range' 4097 3008

/-- The other continuation rows: their predecessor's `Y` is stored (`contRowsB` minus `yVirtRows`). -/
def yStoreRows : List ℕ :=
  List.range' 3009 34 ++ (List.range' 3472 31 ++ (List.range' 3937 31 ++
    (List.range' 7105 34 ++ (List.range' 7568 31 ++ List.range' 8033 31))))

/-- The `(x, y)` lane weight `eq(r_x, l % 5)·eq(r_y, l / 5)` (`rxy = r_x ‖ r_y`, three coordinates each). -/
def lwF (rxy : List FE2) (l : ℕ) : FE2 := eqAtF (rxy.take 3) (l % 5) * eqAtF (rxy.drop 3) (l / 5)

/-- `Σ_{l<n} lw(l)·eq(p ++ bits(base + l, w), x)`: a lane sum with the `(x, y)` weights. -/
def laneXYF (rxy p : List FE2) (base n w : ℕ) (x : List FE2) : FE2 :=
  ∑ l ∈ range n, lwF rxy l * eqPtF (p ++ bitsF (base + l) w) x

/-- The 13-coordinate point of the aligned block of `2^low` rows at prefix `pfx`: `a_{<low} ‖ bits(pfx, 13 - low)`.
Its claim is scaled by `eqAtF (a.drop low) pfx`. -/
def blkPtF (a : List FE2) (pfx low : ℕ) : List FE2 := a.take low ++ bitsF pfx (13 - low)

/-- `Σ_t eq(a_12, t)·eq(x_{16..21}, 30 + t)`: the half of the sponge row against the stream half-slot. -/
def halfSelF (a x : List FE2) : FE2 :=
  ∑ t ∈ range 2, eqAtF [a.getD 12 0] t * eqAtF ((x.take 22).drop 16) (SPB.streamSlotB t)

/-- **Claim 2 as a fast claim** (`r`, `r_seg ‖ r_x ‖ r_y`, value `c_tot`), `Y` virtual on the rows
`x % 4096 < 3008`: T1 is the old weight (all rows of `Y`), T2 removes `Y` and puts its stored rows back
(blocks `[3008, 3072)` and `[3072, 4096)` of each half), T3 is `S0` of the next row, T4 the next row's message. -/
def cOutBF (r sl : List FE2) (v : FE2) : FClaim :=
  ⟨fun x =>
    eqPtF r (x.take r.length) * VBMulti.midWtMultiF (sl.take 3) (sl.drop 3) ((x.drop r.length).take 9) +
    eqAtF (sl.take 3) 7 * (laneXYF (sl.drop 3) r 200 25 9 x +
      ∑ t ∈ range 2, (eqAtF (r.drop 6) (47 + 64 * t) * laneXYF (sl.drop 3) (blkPtF r (47 + 64 * t) 6) 200 25 9 x +
        eqAtF (r.drop 10) (3 + 4 * t) * laneXYF (sl.drop 3) (blkPtF r (3 + 4 * t) 10) 200 25 9 x)) +
    eqAtF (sl.take 3) 7 * (contShiftFast yVirtRows (x.take 13) r * laneXYF (sl.drop 3) [] 0 25 9 (x.drop 13)) +
    eqAtF (sl.take 3) 7 * (halfSelF r x * ∑ l ∈ range 17, lwF (sl.drop 3) l *
      (cmTabF (r.take 12) (bitsF (17 + l) 6) ((x.take 22).take 16) 3008 64).getD 0 0), v⟩

private theorem nextWeight (r sl x : List E2) :
    SPB.wNextB r sl x = contShiftF yVirtRows (x.take 13) r *
      (∑ l ∈ range 25, SPB.lwB (sl.drop 3) l * eqPt (bitsF l 9) (x.drop 13)) := by
  rw [show yVirtRows = SPB.yVirtRows from rfl, SPB.wNextB, contShiftF_eq 13 SPB.yVirtRows_nodup SPB.yVirtRows_bounds,
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eqPt_appendB, bitsF_length, C44.eqPt_bitsF', List.take_take, min_self]
  unfold scKF
  split_ifs <;> ring

private theorem fixedTable (r y : List E2) (l : ℕ) (hl : l < 17) :
    C44.cmTab r (bitsF (17 + l) 6) y 3008 64 0 =
      ∑ j ∈ range 3008, eqAtF r j * eqAtF y (17 * (j + 1) + l) := by
  unfold C44.cmTab C44.cmF
  simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have h := sum_eqAtF_bitsF (F := E2) (m := 6) (z := 17 + l) (by omega)
      (fun i ↦ eqAtF y (17 * j + i))
  rw [show (2 : ℕ)^6 = 64 from rfl] at h
  rw [h, show 17 * j + (17 + l) = 17 * (j + 1) + l by omega]

private theorem msgWeight (r sl x : List E2) :
    SPB.wMsgB r sl x =
      (∑ t ∈ range 2, eqAtF [r.getD 12 0] t * eqAtF ((x.take 22).drop 16) (SPB.streamSlotB t)) *
      ∑ l ∈ range 17, SPB.lwB (sl.drop 3) l *
        C44.cmTab (r.take 12) (bitsF (17 + l) 6) ((x.take 22).take 16) 3008 64 0 := by
  unfold SPB.wMsgB
  rw [Finset.sum_mul]
  simp only [Finset.sum_product, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l hl => ?_
  rw [fixedTable _ _ l (Finset.mem_range.mp hl), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hl' := Finset.mem_range.mp hl
  rw [C44.eqPt_bitsF', Nat.add_comm (17 * (j + 1) + l),
    C44.eqAtF_aligned' 16 _ _ (by omega)]
  ring

private theorem decFinSum {ι : Type} (s : Finset ι) (f : ι → FE2) :
    FE2.toE2 (∑ i ∈ s, f i) = ∑ i ∈ s, FE2.toE2 (f i) := map_sum tE f s

private theorem decBits (n k : ℕ) :
    (bitsF n k : List FE2).map FE2.toE2 = bitsF n k := map_bitsF tE n k

private theorem decShift (rows : List ℕ) (r s : List FE2) :
    FE2.toE2 (contShiftFast rows r s) = contShiftF rows (r.map FE2.toE2) (s.map FE2.toE2) := by
  rw [contShiftFast_eq]
  exact map_contShiftF tE _ _ _

private theorem decTable (r l x : List FE2) (n k : ℕ) :
    FE2.toE2 ((cmTabF r l x n k).getD 0 0) =
      C44.cmTab (r.map FE2.toE2) (l.map FE2.toE2) (x.map FE2.toE2) n k 0 :=
  cmTabF_spec _ _ _ _ _ _ (by decide)

theorem cOutBF_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) :
    (cOutBF o.1 o.2.2.1.sl o.2.2.1.cout).dec = SPB.cOutB (spD o) := by
  refine Prod.ext (funext fun x => ?_) rfl
  simp only [FClaim.dec, cOutBF, SPB.cOutB, midWeight, nextWeight, msgWeight, SPB.wLaneB,
    SPB.lwB, SPB.blkPt, spD, coreD, HeadOutF.dec, laneXYF, lwF, blkPtF, halfSelF,
    toE2_add', toE2_mul', decFinSum, toE2_eqAtF, toE2_eqPtF, VBMulti.toE2_midWtMultiF,
    decShift, decTable, List.map_take, List.map_drop, List.map_append, List.map_cons,
    List.map_nil, toE2_getD, decBits, map_toE2_ofE2, List.length_map, Nat.zero_add,
    List.nil_append]

/-! ## Claim 4 (`b1-link`) in closed form -/

/-- The shifted-`Y` weight factors as `contShift(ρ, pt_{<13})·Σ_l ω_l·eq(bits(200 + l), pt_{≥13})`. -/
theorem wYB_eq (kc pt : List E2) : SPB.wYB kc pt =
    contShiftF SPB.yStoreRows (kc.take 13) (pt.take 13) *
      ∑ l ∈ range 25, eqAtF (kc.drop 13) l * eqPt ([] ++ bitsF (200 + l) 9) (pt.drop 13) := by
  unfold SPB.wYB
  rw [contShiftF_eq 13 SPB.yStoreRows_nodup SPB.yStoreRows_bounds, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eqPt_appendB, bitsF_length, C44.eqPt_bitsF', List.take_take, min_self, List.nil_append]
  ring

/-- The eight aligned blocks `(pfx, low)` of the rows whose link is tested (`{0}`, `[3008, 3072)`, `{3008}`,
`[3072, 4096)` of each half; `{3008}` cancels the first row of `[3008, 3072)` in characteristic 2). -/
def linkBlocks : List (ℕ × ℕ) :=
  [(0, 0), (47, 6), (3008, 0), (3, 10), (4096, 0), (111, 6), (7104, 0), (7, 10)]

/-- **Claim 4 as a fast claim** (the coordinates `kc = ρ ‖ λ`; value 0): A' the stored `Y` shifted, B' `S0` on the
tested rows, C' the message on the rows `{0} ∪ [3009, 3072)`, D `X` as before. -/
def cLinkBF (kc : List FE2) : FClaim :=
  ⟨fun x =>
    contShiftFast yStoreRows (kc.take 13) (x.take 13) * (laneSF (kc.drop 13) [] 200 25 9 0).f (x.drop 13) +
    (linkBlocks.map fun b => eqAtF ((kc.take 13).drop b.2) b.1 *
      (laneSF (kc.drop 13) (blkPtF (kc.take 13) b.1 b.2) 0 25 9 0).f x).sum +
    halfSelF (kc.take 13) x *
      ((cmTabF ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 3072 17).getD 0 0 +
        (cmTabF ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 3009 17).getD 0 0 +
        (cmTabF ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 1 17).getD 0 0) +
    selXF 10 ((kc.take 13).take 12) *
      (laneSF (kc.drop 13) ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0]) 928 17 11 0).f x, 0⟩

theorem lkD_lkOfB (kc : List FE2) : lkD (kc, (kc.take 13, 0), []) = SPB.lkOfB (kc.map FE2.toE2) := by
  simp [lkD, scD, SPB.lkOfB, List.map_take, toE2_zero']

private theorem decListSum (xs : List FE2) :
    FE2.toE2 xs.sum = (xs.map FE2.toE2).sum := map_list_sum tE xs

private theorem decSel (a : List FE2) :
    FE2.toE2 (selXF 10 (a.take 12)) = KsH.selXHF 12 10 (a.map FE2.toE2) := by
  simp only [KsH.selXHF, selXF, ← coe_tE, map_prodF, List.map_take, List.map_drop]

theorem cLinkBF_dec (kc : List FE2) : (cLinkBF kc).dec = SPB.cLinkB (kc.map FE2.toE2) := by
  refine Prod.ext (funext fun x => ?_) toE2_zero'
  have hm (n : ℕ) (hn : 17 * n ≤ 2 ^ 16) :
      SPB.wMXB (kc.map FE2.toE2) n x = _ :=
    streamWeight n hn ((kc.map FE2.toE2).drop 13) ((kc.map FE2.toE2).take 13) x
  simp only [FClaim.dec, cLinkBF, SPB.cLinkB, wYB_eq, SPB.wInB, SPB.wLaneSB,
    SPB.cXB, SPB.lkOfB, SPB.blkPt, SPB.linkBlocks, linkBlocks, halfSelF, laneSF, blkPtF,
    hm 3072 (by decide), hm 3009 (by decide), hm 1 (by decide),
    decShift, decSel, decTable, decFinSum, decListSum, toE2_mul', toE2_add',
    toE2_eqAtF, toE2_eqPtF, List.map_take, List.map_drop, List.map_append, List.map_cons,
    List.map_nil, List.map_map, Function.comp_def, toE2_getD, decBits, map_toE2_ofE2,
    List.nil_append, Nat.zero_add, FE2.toE2_ofE2, List.map_id_fun', id_eq, show yStoreRows = SPB.yStoreRows from rfl]
  ring

/-! ## The sponge output -/

/-- **The shape-B sponge output** (`SPB.spSB`) in the word field (unified `c_tot`: 2 claims). -/
def spSBF (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (kc : List FE2) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 0 1, o.2.2.2.s⟩,
    cOutBF o.1 o.2.2.1.sl o.2.2.1.cout :: [cLinkBF kc])

theorem spSBF_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (kc : List FE2) :
    PhF.dec (spSBF o kc) = SPB.spSB (spD o) (kc.map FE2.toE2) := by
  rw [show SPB.spSB (spD o) (kc.map FE2.toE2) = ⟨⟨(spD o).2.2.2.pt ++ bitsF 0 1, fun z ↦ (spD o).2.2.2.s.getD z 0⟩,
    SPB.cOutB (spD o) :: [SPB.cLinkB (kc.map FE2.toE2)]⟩ from rfl, ← cOutBF_dec, ← cLinkBF_dec]
  simp only [PhF.dec, spSBF, SliceF.dec, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.map_nil, spD, coreD, scD, HeadOutF.dec, EndOutF.dec,
    toE2_getD, ← coe_tE, map_bitsF tE]
  all_goals rfl

/-! ## `d2`: the weights of the logical stack on the committed one, in the word field -/

/-- `Dup.set1` in the word field. -/
def set1F (x : List FE2) : List FE2 := (((x.set 9 1).set 10 1).set 11 1).set 12 1

/-- `Dup.pushW` in the word field. -/
def pushF (W : List FE2 → FE2) (x : List FE2) : FE2 :=
  W x + x.getD 9 0 * x.getD 10 0 * x.getD 11 0 * W (set1F x)

/-- `Dup.cutW` in the word field. -/
def cutF (W : List FE2 → FE2) (x : List FE2) : FE2 :=
  W x + x.getD 21 0 * W (x.set 21 1) +
    (1 + x.getD 21 0) *
      (x.getD 18 0 * x.getD 19 0 * x.getD 20 0 * W ((((x.set 18 1).set 19 1).set 20 1).set 21 0) +
        eqPtF (bitsF 224 8) ((x.drop 13).take 8) * W (x.take 13 ++ bitsF 224 8 ++ [0]))

/-- `Dup.pushR` in the word field. -/
def pushRF (W : List FE2 → FE2) (x : List FE2) : FE2 :=
  W x + x.getD 9 0 * x.getD 10 0 * x.getD 11 0 * cutF W (set1F x)

theorem ofE2_one' : FE2.ofE2 (1 : E2) = 1 := by rw [← toE2_one', FE2.ofE2_toE2]

theorem ofE2_zero' : FE2.ofE2 (0 : E2) = 0 := by rw [← toE2_zero', FE2.ofE2_toE2]

private theorem mapOfTo (x : List FE2) : (x.map FE2.toE2).map FE2.ofE2 = x := by
  rw [List.map_map]; exact List.map_id'' (fun y => FE2.ofE2_toE2 y) x

theorem set1F_map (x : List E2) : set1F (x.map FE2.ofE2) = (Dup.set1 x).map FE2.ofE2 := by
  simp only [set1F, Dup.set1, List.map_set, ofE2_one']

/-- **`pushF` decodes to `Dup.pushW`.** -/
theorem pushF_dec (W : List FE2 → FE2) (x : List E2) :
    FE2.toE2 (pushF W (x.map FE2.ofE2)) = Dup.pushW (fun y => FE2.toE2 (W (y.map FE2.ofE2))) x := by
  simp only [pushF, Dup.pushW, set1F_map, toE2_add', toE2_mul', toE2_getD, map_toE2_ofE2]

/-- **`cutF` decodes to `Dup.cutW`.** -/
theorem cutF_dec (W : List FE2 → FE2) (x : List E2) :
    FE2.toE2 (cutF W (x.map FE2.ofE2)) = Dup.cutW (fun y => FE2.toE2 (W (y.map FE2.ofE2))) x := by
  have hb : ((bitsF 224 8 : List E2).map FE2.ofE2) = bitsF 224 8 := by
    rw [← decBits 224 8, mapOfTo]
  simp only [cutF, Dup.cutW, toE2_add', toE2_mul', toE2_one', toE2_getD, map_toE2_ofE2, List.map_set, ofE2_one',
    ofE2_zero', toE2_eqPtF, decBits, List.map_take, List.map_drop, List.map_append, List.map_cons, List.map_nil, hb]

/-- **`pushRF` decodes to `Dup.pushR`.** -/
theorem pushRF_dec (W : List FE2 → FE2) (x : List E2) :
    FE2.toE2 (pushRF W (x.map FE2.ofE2)) = Dup.pushR (fun y => FE2.toE2 (W (y.map FE2.ofE2))) x := by
  simp only [pushRF, Dup.pushR, toE2_add', toE2_mul', toE2_getD, map_toE2_ofE2, set1F_map, cutF_dec]

/-! ### Claim 2 on the committed stack -/

/-- `SPB.cOutP` in the word field: `cOutBF`'s T1, T2, T3 (the `SP` and `Y` cells). -/
def cOutPF (r sl : List FE2) (x : List FE2) : FE2 :=
  eqPtF r (x.take r.length) * VBMulti.midWtMultiF (sl.take 3) (sl.drop 3) ((x.drop r.length).take 9) +
  eqAtF (sl.take 3) 7 * (laneXYF (sl.drop 3) r 200 25 9 x +
    ∑ t ∈ range 2, (eqAtF (r.drop 6) (47 + 64 * t) * laneXYF (sl.drop 3) (blkPtF r (47 + 64 * t) 6) 200 25 9 x +
      eqAtF (r.drop 10) (3 + 4 * t) * laneXYF (sl.drop 3) (blkPtF r (3 + 4 * t) 10) 200 25 9 x)) +
  eqAtF (sl.take 3) 7 * (contShiftFast yVirtRows (x.take 13) r * laneXYF (sl.drop 3) [] 0 25 9 (x.drop 13))

/-- `cOutBF`'s T4 (the next row's message words: stream cells, read as they are). -/
def cOutMF (r sl : List FE2) (x : List FE2) : FE2 :=
  eqAtF (sl.take 3) 7 * (halfSelF r x * ∑ l ∈ range 17, lwF (sl.drop 3) l *
    (cmTabF (r.take 12) (bitsF (17 + l) 6) ((x.take 22).take 16) 3008 64).getD 0 0)

/-- **Claim 2 on the committed stack as a fast claim** (`SPB.cOutD`). -/
def cOutDF (r sl : List FE2) (v : FE2) : FClaim :=
  ⟨fun x => pushF (cOutPF r sl) x + cOutMF r sl x, v⟩

theorem cOutPF_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (x : List E2) :
    FE2.toE2 (cOutPF o.1 o.2.2.1.sl (x.map FE2.ofE2)) = SPB.cOutP (spD o) x := by
  simp only [cOutPF, SPB.cOutP, midWeight, nextWeight, SPB.wLaneB,
    SPB.lwB, SPB.blkPt, spD, coreD, HeadOutF.dec, laneXYF, lwF, blkPtF,
    toE2_add', toE2_mul', decFinSum, toE2_eqAtF, toE2_eqPtF, VBMulti.toE2_midWtMultiF,
    decShift, List.map_take, List.map_drop, List.map_append, List.map_cons,
    List.map_nil, toE2_getD, decBits, map_toE2_ofE2, List.length_map, Nat.zero_add,
    List.nil_append]

theorem cOutMF_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (x : List E2) :
    FE2.toE2 (cOutMF o.1 o.2.2.1.sl (x.map FE2.ofE2)) =
      eqAtF ((spD o).2.2.1.sl.take 3) 7 * SPB.wMsgB (spD o).1 (spD o).2.2.1.sl x := by
  simp only [cOutMF, msgWeight,
    SPB.lwB, spD, coreD, HeadOutF.dec, lwF, halfSelF,
    toE2_add', toE2_mul', decFinSum, toE2_eqAtF, toE2_eqPtF,
    decTable, List.map_take, List.map_drop, List.map_append, List.map_cons,
    List.map_nil, toE2_getD, decBits, map_toE2_ofE2, List.length_map, Nat.zero_add,
    List.nil_append]

theorem cOutDF_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) :
    (cOutDF o.1 o.2.2.1.sl o.2.2.1.cout).dec = SPB.cOutD (spD o) := by
  refine Prod.ext (funext fun x => ?_) rfl
  show FE2.toE2 (pushF (cOutPF o.1 o.2.2.1.sl) (x.map FE2.ofE2) + cOutMF o.1 o.2.2.1.sl (x.map FE2.ofE2)) =
    Dup.pushW (SPB.cOutP (spD o)) x + eqAtF ((spD o).2.2.1.sl.take 3) 7 * SPB.wMsgB (spD o).1 (spD o).2.2.1.sl x
  rw [toE2_add', pushF_dec, cOutMF_dec,
    show (fun y : List E2 => FE2.toE2 (cOutPF o.1 o.2.2.1.sl (y.map FE2.ofE2))) = SPB.cOutP (spD o) from
      funext (cOutPF_dec o)]

/-! ### Claim 4 on the committed stack -/

/-- `SPB.cLinkP` in the word field: `cLinkBF`'s A' and B' (the `Y` and `SP` cells). -/
def cLinkPF (kc : List FE2) (x : List FE2) : FE2 :=
  contShiftFast yStoreRows (kc.take 13) (x.take 13) * (laneSF (kc.drop 13) [] 200 25 9 0).f (x.drop 13) +
  (linkBlocks.map fun b => eqAtF ((kc.take 13).drop b.2) b.1 *
    (laneSF (kc.drop 13) (blkPtF (kc.take 13) b.1 b.2) 0 25 9 0).f x).sum

/-- `cLinkBF`'s C' and D (stream and `X` cells, read as they are). -/
def cLinkMF (kc : List FE2) (x : List FE2) : FE2 :=
  halfSelF (kc.take 13) x *
    ((cmTabF ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 3072 17).getD 0 0 +
      (cmTabF ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 3009 17).getD 0 0 +
      (cmTabF ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 1 17).getD 0 0) +
  selXF 10 ((kc.take 13).take 12) *
    (laneSF (kc.drop 13) ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0]) 928 17 11 0).f x

/-- **Claim 4 on the committed stack as a fast claim** (`SPB.cLinkD`). -/
def cLinkDF (kc : List FE2) : FClaim :=
  ⟨fun x => pushF (cLinkPF kc) x + cLinkMF kc x, 0⟩

theorem cLinkPF_dec (kc : List FE2) (x : List E2) :
    FE2.toE2 (cLinkPF kc (x.map FE2.ofE2)) = SPB.cLinkP (kc.map FE2.toE2) x := by
  simp only [cLinkPF, SPB.cLinkP, wYB_eq, SPB.wInB, SPB.wLaneSB,
    SPB.blkPt, SPB.linkBlocks, linkBlocks, laneSF, blkPtF,
    decShift, decFinSum, decListSum, toE2_mul', toE2_add',
    toE2_eqAtF, toE2_eqPtF, List.map_take, List.map_drop, List.map_append, List.map_cons,
    List.map_nil, List.map_map, Function.comp_def, toE2_getD, decBits, map_toE2_ofE2,
    List.nil_append, Nat.zero_add, FE2.toE2_ofE2, List.map_id_fun', id_eq, show yStoreRows = SPB.yStoreRows from rfl]

theorem cLinkMF_dec (kc : List FE2) (x : List E2) :
    FE2.toE2 (cLinkMF kc (x.map FE2.ofE2)) =
      SPB.wMXB (kc.map FE2.toE2) 3072 x + SPB.wMXB (kc.map FE2.toE2) 3009 x + SPB.wMXB (kc.map FE2.toE2) 1 x +
        KsH.selXHF 12 10 ((kc.map FE2.toE2).take 13) * (SPB.cXB (SPB.lkOfB (kc.map FE2.toE2))).1 x := by
  have hm (n : ℕ) (hn : 17 * n ≤ 2 ^ 16) :
      SPB.wMXB (kc.map FE2.toE2) n x = _ :=
    streamWeight n hn ((kc.map FE2.toE2).drop 13) ((kc.map FE2.toE2).take 13) x
  simp only [cLinkMF, SPB.cXB, SPB.lkOfB, halfSelF, laneSF,
    hm 3072 (by decide), hm 3009 (by decide), hm 1 (by decide),
    decSel, decTable, decFinSum, decListSum, toE2_mul', toE2_add',
    toE2_eqAtF, toE2_eqPtF, List.map_take, List.map_drop, List.map_append, List.map_cons,
    List.map_nil, List.map_map, Function.comp_def, toE2_getD, decBits, map_toE2_ofE2,
    List.nil_append, Nat.zero_add, FE2.toE2_ofE2, List.map_id_fun', id_eq]
  ring

theorem cLinkDF_dec (kc : List FE2) : (cLinkDF kc).dec = SPB.cLinkD (kc.map FE2.toE2) := by
  refine Prod.ext (funext fun x => ?_) toE2_zero'
  show FE2.toE2 (pushF (cLinkPF kc) (x.map FE2.ofE2) + cLinkMF kc (x.map FE2.ofE2)) =
    Dup.pushW (SPB.cLinkP (kc.map FE2.toE2)) x +
      (SPB.wMXB (kc.map FE2.toE2) 3072 x + SPB.wMXB (kc.map FE2.toE2) 3009 x + SPB.wMXB (kc.map FE2.toE2) 1 x) +
      KsH.selXHF 12 10 ((kc.map FE2.toE2).take 13) * (SPB.cXB (SPB.lkOfB (kc.map FE2.toE2))).1 x
  rw [toE2_add', pushF_dec, cLinkMF_dec,
    show (fun y : List E2 => FE2.toE2 (cLinkPF kc (y.map FE2.ofE2))) = SPB.cLinkP (kc.map FE2.toE2) from
      funext (cLinkPF_dec kc)]
  ring

/-! ### The sponge output and body on the committed stack -/

/-- **The shape-B sponge output on the committed stack** (`SPB.spSD`) in the word field. -/
def spSDF (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (kc : List FE2) : PhF :=
  (⟨o.2.2.2.pt ++ bitsF 0 1, o.2.2.2.s⟩,
    cOutDF o.1 o.2.2.1.sl o.2.2.1.cout :: [cLinkDF kc])

theorem spSDF_dec (o : List FE2 × List FE2 × (HeadOutF × EndOutF)) (kc : List FE2) :
    PhF.dec (spSDF o kc) = SPB.spSD (spD o) (kc.map FE2.toE2) := by
  rw [show SPB.spSD (spD o) (kc.map FE2.toE2) = ⟨⟨(spD o).2.2.2.pt ++ bitsF 0 1, fun z ↦ (spD o).2.2.2.s.getD z 0⟩,
    SPB.cOutD (spD o) :: [SPB.cLinkD (kc.map FE2.toE2)]⟩ from rfl, ← cOutDF_dec, ← cLinkDF_dec]
  simp only [PhF.dec, spSDF, SliceF.dec, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.map_nil, spD, coreD, scD, HeadOutF.dec, EndOutF.dec,
    toE2_getD, ← coe_tE, map_bitsF tE]
  all_goals rfl

/-- **Fast `SPB.spongeBodyD`**: multi-segment caller at `h = 13`, the link's coordinates, the pushed claims. -/
def fSpongeBodyD : VF PhF :=
  VF.bind (VBMulti.fSpCaller6Multi 13) fun o => VF.bind (fE2Samples gC1 (12 + 1 + 5)) fun kc => VF.pure (spSDF o kc)

theorem tw_spongeBodyD : TwinF PhF.dec SPB.spongeBodyD fSpongeBodyD := by
  unfold SPB.spongeBodyD fSpongeBodyD KsH.ksLinkProgB
  exact tw_bind (VBMulti.tw_spCaller6Multi 13) fun o => tw_bind (tw_e2Samples _ _) fun kc =>
    tw_pure (spSDF_dec o kc)

/-! ## The sponge body -/

/-- **Fast `SPB.spongeBodyB`**: multi-segment caller at `h = 13`, the link's coordinates, the placement. -/
def fSpongeBodyB : VF PhF :=
  VF.bind (VBMulti.fSpCaller6Multi 13) fun o => VF.bind (fE2Samples gC1 (12 + 1 + 5)) fun kc => VF.pure (spSBF o kc)

theorem tw_spongeBodyB : TwinF PhF.dec SPB.spongeBodyB fSpongeBodyB := by
  unfold SPB.spongeBodyB fSpongeBodyB KsH.ksLinkProgB
  exact tw_bind (VBMulti.tw_spCaller6Multi 13) fun o => tw_bind (tw_e2Samples _ _) fun kc =>
    tw_pure (spSBF_dec o kc)

end Lvm6.V
