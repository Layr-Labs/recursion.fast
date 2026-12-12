import G3R24GuardParts
import Lvm6NodeAsmG

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Lvm6.Node.T24

open RecursionFast Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.BitsTab Lvm.Bits Lvm.QSig Lvm.QLink
open Lvm6.Q Lvm6.QD Lvm6.Node.Asm Lvm6.Node.Dep Lvm6.Node.Mb

def specsAt24 (lay : Lay) : List BSpec := bitsSpecsS24 (soOf24 lay)

theorem bitsAux24_sound {lay : Lay} (h : bitsAuxInB24 lay = true) :
    ∀ S ∈ specsAt24 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  have hm : (S, x) ∈ bitsRowsS24 (soOf24 lay) :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  rw [bitsAuxInB24, pairsBF_eq] at h
  obtain ⟨w, hb, ho⟩ := pairsB_sound h S x hm
  exact ⟨w, List.mem_of_mem_drop hb, List.mem_of_mem_drop ho⟩

section Bits

open Lvm6.Node.BitsS Lvm.BitsTab Lvm.QTyped Lvm.SigBits

attribute [local irreducible] P6T24 opens24 posOut24

variable {lay : Typed.Lay} {z : ℕ → FK}
  (hb : ∀ S ∈ specsAt24 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux)
  (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r)
include hb hrow

theorem bitsOuts24P :
    ∀ S ∈ specsAt24 lay, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf lay z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  intro S hS x hx
  obtain ⟨w, hbo, hou⟩ := hb S hS x hx
  exact rowBlk6_sound lay z S w x (hrow _ hbo) (hrow _ hou)

/-- `sigBits6` from the guard's Prop field. -/
theorem sigBits24P : SigBits sigI (qsig6 sigI sigIl sbC (pSF24 lay ⟨nK, 0⟩)).1.1 (memOf lay z).k :=
  sigBits_of_outs _ _ _ (fun _ ↦ noPl) (specsAt24 lay)
    (fun B hB ↦ by
      simp only [specsAt24, bitsSpecsS24, soOf24]
      exact List.mem_append_left _ (List.mem_append_left _ hB))
    ⟨by decide, by decide⟩ (bitsOuts24P hb hrow)

/-- `sigBitsC6` from the guard's Prop field. -/
theorem sigBitsC24P : SigBitsC sigIl (qsig6 sigI sigIl sbC (pSF24 lay ⟨nK, 0⟩)).1.2.pa (memOf lay z).k :=
  sigBitsC_of_outs _ sigIl _ (fun _ ↦ noPl) (specsAt24 lay)
    (fun B hB ↦ by
      simp only [specsAt24, bitsSpecsS24, soOf24]
      exact List.mem_append_left _ (List.mem_append_right _ hB))
    (bitsOuts24P hb hrow)

/-- `posOut6` from the guard's Prop field. -/
theorem posOut24P {k : ℕ} (hk : k < opens24.length) {l : ℕ} (hl : l < 2) {q : ℕ} (hq : q < nDraws24 k)
    {zz : ℕ} (hzz : zz < 64) :
    (memOf lay z).k (posOut24 k q (64 * l + zz)) =
      ⟨(BOut.bit zz).word ((memOf lay z).k (sbC + ansLane6 P6T24 ((opens24.getD k default).pd0 + q) + l)).val⟩ := by
  have hS : posSpec24 k l ∈ specsAt24 lay := by
    simp only [specsAt24, bitsSpecsS24, posSpecs24]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp
  obtain ⟨wv, h1, h2⟩ := bitsOuts24P hb hrow _ hS q hq
  have hout : (posSpec24 k l).out zz = .bit zz := getD_bit hzz
  have := h2 zz (by simp [posSpec24, hzz]) (by rw [hout]; exact hzz)
  rw [hout, show (posSpec24 k l).oc zz q = posOut24 k q (64 * l + zz) by simp only [posSpec24]] at this
  have e := h1 (by simp only [posSpec24])
  change (memOf lay z).k (sbC + ansLane6 P6T24 ((opens24.getD k default).pd0 + q) + l) = wv at e
  rw [e]
  exact this

end Bits

abbrev PosBits24 (ws : List RecursionFast.Word) (M : Lvm.Loop.Mem) : Prop :=
  ∀ k < opens24.length, ∀ j < (opens24.getD k default).t, ∀ z < (opens24.getD k default).h,
    M.k (bitBase6 opens24 lay6 k + (opens24.getD k default).h * j + z) =
      if ansBit6 P6T24 ws ((opens24.getD k default).pd0 + j / (opens24.getD k default).per)
        (j % (opens24.getD k default).per * (opens24.getD k default).h + z) then 1 else 0

theorem openingGeometry24 : ∀ o ∈ opens24,
    0 < o.per ∧ o.pd0 + o.t / o.per < P6T24.length ∧ o.per * o.h ≤ 128 := by
  have h : opens24.all (fun o => decide
      (0 < o.per ∧ o.pd0 + o.t / o.per < P6T24.length ∧ o.per * o.h ≤ 128)) = true := by
    decide +kernel
  exact fun o ho => of_decide_eq_true (List.all_eq_true.mp h o ho)

theorem draw_facts24 {k : ℕ} (hk : k < opens24.length) {j : ℕ} (hj : j < (opens24.getD k default).t) :
    let o := opens24.getD k default
    o.pd0 + j / o.per < P6T24.length ∧ j % o.per * o.h + o.h ≤ 128 := by
  let o := opens24.getD k default
  have ho : o ∈ opens24 := by
    rw [show o = opens24.getD k default from rfl, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  obtain ⟨hp, ht, hh⟩ := openingGeometry24 o ho
  refine ⟨lt_of_le_of_lt (Nat.add_le_add_left (Nat.div_le_div_right hj.le) _) ht, ?_⟩
  rw [← Nat.add_one_mul]
  exact (Nat.mul_le_mul_right _ (Nat.mod_lt _ hp)).trans hh

theorem posBits24_of {lay : Typed.Lay} {z : ℕ → FK}
    (hb : ∀ S ∈ specsAt24 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) :
    PosBits24 (wsOf (memOf lay z)) (memOf lay z) := by
  intro k hk j hj zb hzb
  obtain ⟨hdraw, hsh⟩ := draw_facts24 hk hj
  have hmem : opens24.getD k default ∈ opens24 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  have hper : 0 < (opens24.getD k default).per := by
    exact (openingGeometry24 _ hmem).1
  generalize hO : opens24.getD k default = o at hdraw hsh hper hj hzb ⊢
  have hh : 0 < o.h := by omega
  have hn128 : j % o.per * o.h + zb < 128 := by omega
  have hq : j / o.per < nDraws24 k := by
    have h1 : (j / o.per + 1) * o.per ≤ o.t + o.per - 1 := by
      have := Nat.div_mul_le_self j o.per
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 := (Nat.le_div_iff_mul_le hper).mpr h1
    unfold nDraws24; rw [hO]; omega
  have hl2 : (j % o.per * o.h + zb) / 64 < 2 := by omega
  have hz64 : (j % o.per * o.h + zb) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hP := posOut24P hb hrow hk hl2 hq hz64
  rw [show 64 * ((j % o.per * o.h + zb) / 64) + (j % o.per * o.h + zb) % 64 = j % o.per * o.h + zb by omega,
    hO] at hP
  have hpos : posOut24 k (j / o.per) (j % o.per * o.h + zb) = bitBase6 opens24 lay6 k + o.h * j + zb := by
    have hnu : j % o.per * o.h + zb < usedBits24 k := by
      unfold usedBits24; rw [hO]
      have h3 : (j % o.per + 1) * o.h ≤ o.per * o.h := Nat.mul_le_mul_right _ (Nat.mod_lt _ hper)
      rw [Nat.add_mul, Nat.one_mul] at h3; omega
    have hdiv : (j % o.per * o.h + zb) / o.h = j % o.per := by
      rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt hzb, Nat.add_zero]
    have hmod : (j % o.per * o.h + zb) % o.h = zb := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hzb]
    have hjq : j / o.per * o.per + j % o.per = j := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j o.per
    unfold posOut24; rw [hO, ite_eq_left hnu, hdiv, hmod, hjq]
  rw [← hpos, hP]
  have hidx : ansLane6 P6T24 (o.pd0 + j / o.per) + (j % o.per * o.h + zb) / 64 < 2 ^ 18 := by
    have hw : hashedLen6 P6T24 ≤ 8 * (wsOf (memOf lay z)).length := by
      rw [wsOf_length, plan24_eq, R8T24.blocks_P17T24.1]; norm_num
    have h4 : ansLane6 P6T24 (o.pd0 + j / o.per) + 4 ≤ 2 ^ 18 := by
      have hs : streamOkL6 P6T24 = true := plan24_eq.symm ▸ R8T24.streamOk_P17T24
      have := ansLane6_bound hs hw hdraw
      rw [wsOf_length] at this; exact this
    omega
  unfold ansBit6
  rw [lw, wsOf_getD _ hidx, ← Nat.add_assoc]
  exact Lvm.QSig.SigH.w64_bit _ hz64

#print axioms bitsAux24_sound
#print axioms sigBits24P
#print axioms sigBitsC24P
#print axioms posBits24_of

end Lvm6.Node.T24
