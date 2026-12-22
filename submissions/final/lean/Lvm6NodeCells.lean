import Lvm6NodeSlots
import Lvm6NodeFacts
import SmallCapsQInputs

section
-- Lvm6NodeCellsAux
-- New for lvm6 (WP N4-cells). The auxiliary rows under the `E2` relation: season 1's `lh_auxRow` (K-only,
-- `WiringRel`) lifted to the coordinate-split relation `WiringRelX`, hence (through `wiringRelT_iff` and
-- `wiringRelE_iff`) to `TGoodE`; then NODE3's `PowRowsHold` from `TGoodE` and the layout's PoW blocks.

/-!
# Auxiliary rows from `TGoodE` (WP N4-cells, target 1)

* **`lhx_ents_at_aux`**: at an auxiliary slot, the coordinate-split entries (`entsX`) are the row's own
  (`lh_ents_at_aux` with `instEntsX`; `lhx_instEntsX_slot` places every instance entry at a constraint slot).
* **`lhx_auxRow`**: `WiringRelX` gives `ARowHolds` of every auxiliary row at every iteration (coordinate `1` of
  the relation; matrices `4, 5` have no auxiliary entry, `auxRowEnts_o'`).
* **`auxRow_of_tgoodE`**: the same from `TGoodE` (with `Ti.Ok`, `NoE3`).
* **`PowAuxIn lay`** (layout fact; the exporter's `specOf` puts `powBlk a.2 (base k) a.1` for every
  `a ∈ powAns` into `lay.aux`): every PoW answer has a block in the layout.
* **`powRowsHold_of_tgoodE`**: `PowRowsHold Ti.lay (Ti.zOf …)` from `TGoodE` and `PowAuxIn Ti.lay`.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

/-- **At an auxiliary slot only its row has entries** (the eight matrices). -/
theorem lhx_ents_at_aux {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {k r j : ℕ} (hk : k < lay.aux.length)
    (hr : r < (lay.aux.getD k default).rows.length) (hj : j < 2 ^ (lay.aux.getD k default).l) (o : ℕ) :
    (entsX Q lay).filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) =
      (auxRowEnts lay k r j).filter (·.o == o) := by
  obtain ⟨c, hc, hcl⟩ := lh_aux_chunk hlay hk hr
  have hinst : (Q.insts.flatMap (instEntsX Q lay)).filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := lh_mem_insts hi
    have hcon := (lhx_instEntsX_slot Q lay _ he).2
    have hx : e.x = lay.slot b t jf := (lhx_instEntsX_slot Q lay _ he).1
    obtain ⟨c', hcr, hx1, hl⟩ := lh_con_chunk hlay hb ht hcon
    unfold Lay.slot at hx
    rw [hcr] at hx
    have := (lh_slotR_inj hlay hx1 hc (hl ▸ hjf) (hcl ▸ hj) (hx.symm.trans hp.2)).1
    have : b < lay.blocks.length := by rw [(lh_ok hlay).2.2.1]; exact hb
    (clear hb hc hcl hcon hcr he hi hj hjf hk hl hlay hp hr ht hx hx1; omega)
  have haux : ∀ k' < lay.aux.length, ∀ j' < 2 ^ (lay.aux.getD k' default).l,
      ∀ r' < (lay.aux.getD k' default).rows.length, ¬ (k' = k ∧ j' = j ∧ r' = r) →
        (auxRowEnts lay k' r' j').filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) = [] := by
    intro k' hk' j' hj' r' hr' hne
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    unfold auxRowEnts at he
    obtain ⟨op, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨-, h2, -⟩ := lh_mem_tagE he
    obtain ⟨c', hc', hcl'⟩ := lh_aux_chunk hlay hk' hr'
    have := lh_slotR_inj hlay hc' hc (hcl' ▸ hj') (hcl ▸ hj) (h2.symm.trans hp.2)
    exact hne ⟨by (clear * - this; omega), this.2.2, this.2.1⟩
  rw [entsX, List.filter_append, hinst, List.nil_append, auxEnts]
  simp only [List.filter_flatMap]
  rw [lh_flatMap_single _ k _ hk fun k' hk' hne ↦ ?_]
  · rw [lh_flatMap_single _ j _ hj fun j' hj' hne ↦ ?_]
    · rw [lh_flatMap_single _ r _ hr fun r' hr' hne ↦ haux k hk j hj r' hr' fun h ↦ hne h.2.2]
      refine List.filter_congr fun e he ↦ ?_
      unfold auxRowEnts at he
      obtain ⟨op, -, he⟩ := List.mem_flatMap.mp he
      have h2 : e.x = lay.auxSlot k r j := (lh_mem_tagE he).2.1
      simp only [h2, beq_self_eq_true, Bool.and_true]
    · rw [List.flatMap_eq_nil_iff]
      intro r' hr'
      exact haux k hk j' hj' r' (List.mem_range.mp hr') fun h ↦ hne h.2.1
  · rw [List.flatMap_eq_nil_iff]
    intro j' hj'
    rw [List.flatMap_eq_nil_iff]
    intro r' hr'
    exact haux k' hk' j' (List.mem_range.mp hj') r' (List.mem_range.mp hr') fun h ↦ hne h.1

/-- **An auxiliary row holds** at every iteration under the coordinate-split relation. -/
theorem lhx_auxRow (Q : Program) (lay : Lay) (z : ℕ → FK) (hlay : lay.Ok Q) (hone : z lay.one = 1)
    (h : WiringRelX Q lay z) {k r j : ℕ} (hk : k < lay.aux.length) (hj : j < 2 ^ (lay.aux.getD k default).l)
    (hr : r < (lay.aux.getD k default).rows.length) :
    ARowHolds lay z j ((lay.aux.getD k default).rows.getD r default) := by
  have h4 : ∀ o, 4 ≤ o → (auxRowEnts lay k r j).filter (·.o == o) = [] := fun o ho ↦
    List.filter_eq_nil_iff.mpr fun e he hp ↦ by
      have := auxRowEnts_o' hlay k r j e he
      simp only [beq_iff_eq] at hp
      omega
  have := (h (lay.auxSlot k r j)).1
  simp only [relX0, lhx_matZX_eq, lhx_ents_at_aux hlay hk hr hj, h4 4 (le_refl _), h4 5 (by omega)] at this
  simp only [lh_auxVal hone] at this
  have e0 : lh_val z [] = 0 := by simp [lh_val]
  rw [e0, zero_mul, add_zero] at this
  exact this

end Lvm.Typed

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.Q2 LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE NoE3 wiringRelE_iff)

/-- **The auxiliary rows hold on a good pair** (`TGoodE` at `E2`, the instance check, no `E3` row). -/
theorem auxRow_of_tgoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (hok : Ti.Ok) (hE3 : NoE3 Ti.Q Ti.lay) (hg : TGoodE Ti L pw p)
    {k r j : ℕ} (hk : k < Ti.lay.aux.length) (hj : j < 2 ^ (Ti.lay.aux.getD k default).l)
    (hr : r < (Ti.lay.aux.getD k default).rows.length) :
    ARowHolds Ti.lay (Ti.zOf L pw p.1 p.2) j ((Ti.lay.aux.getD k default).rows.getD r default) := by
  have hone : Ti.zOf L pw p.1 p.2 Ti.lay.one = 1 := by
    unfold TInst6.zOf
    rw [hok.2]
  have hT := (wiringRelE_iff hok.1 hE3).mp hg
  exact lhx_auxRow Ti.Q Ti.lay _ hok.1 hone ((wiringRelT_iff Ti.Q Ti.lay hok.1 _).mp hT) hk hj hr

/-- Every row of an auxiliary block of the layout holds at iteration `0`. -/
theorem blkRows_of_tgoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (hok : Ti.Ok) (hE3 : NoE3 Ti.Q Ti.lay) (hg : TGoodE Ti L pw p)
    {b : ABlk} (hb : b ∈ Ti.lay.aux) : ∀ r ∈ b.rows, ARowHolds Ti.lay (Ti.zOf L pw p.1 p.2) 0 r := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hgk : Ti.lay.aux.getD k default = Ti.lay.aux[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have h := auxRow_of_tgoodE Ti L pw p hok hE3 hg (k := k) (r := i) (j := 0) hk (by positivity)
    (by rw [hgk]; exact hi)
  rw [hgk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact h

/-- **The layout carries the PoW blocks** (the exporter's `specOf`: `powBlk a.2 (base k) a.1` for the `k`-th
answer of `powAns`). A static fact of the deployed layout. -/
def PowAuxIn (lay : Lay) : Prop := ∀ a ∈ powAns, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux

/-- **`PowRowsHold` from the relation** and the layout's PoW blocks. -/
theorem powRowsHold_of_tgoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (hok : Ti.Ok) (hE3 : NoE3 Ti.Q Ti.lay) (hg : TGoodE Ti L pw p)
    (hpow : PowAuxIn Ti.lay) : PowRowsHold Ti.lay (Ti.zOf L pw p.1 p.2) := by
  intro a ha
  obtain ⟨bw, hb⟩ := hpow a ha
  exact ⟨bw, blkRows_of_tgoodE Ti L pw p hok hE3 hg hb⟩

end Lvm6.Node.Dep

end

-- New for lvm6 (WP N4-cells). `NodeFacts6`'s input cells, sponge rows and readers on the deployed layout: what
-- follows from the memory read off a candidate pair (stream words, QLT constants, `PUB` lanes = header bytes,
-- `KS` aliases), and the reader definitions. What does not follow is named (module doc, `N4-cells.md`).

/-!
# Input cells, CB-4 sponge rows and readers of `node6V_Q` (WP N4-cells, targets 2–4)

Every fact here is about `memTi Ti L pw p` = `memOf Ti.lay (Ti.zOf …)`, whose `K` cell `n` is the constant
`Ti.lay.cst? n` if any, else the word `Ti.lay.wordK n` read through its source (`zOf`).

* **Stream** (`wsOf`): the stream words are *defined* as the cells `sbC + j`, `j < 2^18`; `QIn6.stream` and
  `ws.length = 2^18` hold by definition (`laneK_wsOf`, `wsOf_length`).
* **QLT** (`QltCst`, layout fact): the deployed `lay.cst` is the exporter's `[(zC, [0]), (qtC, qltData6 P6 lay6)]`;
  `qlt_of_cst` gives `QIn6.table`.
* **`PUB`** (`PubCells`, layout fact): cell `pbC + l` is `PUB` word `pubBase + l`. With CD's `pw = pwOf Ti (hdrBytes x)`
  (`TyRest6`), cell `pbC + l` is header lane `l` (`pub_lane`): **the flag** (lane 1 = `b`) is `1` in node mode
  (`flag_cell`), the key is at `pbC + 11` (`key_cells`), `c'` at `pbC + 7` (`cp_cells`). (NODE3 F1 moved the
  deployed `sigI.vk`, `sigI.cL` to these lanes; RV4 m3: the old `sigI_vk_cells`, `sigI_cL_cells` are removed.)
* **`KS` aliases** (`KSAlias`, layout fact on `ksW`): the alias cells hold the node's sponge rows `X`, `Yl`;
  with K1's `OutRel`/`SpongeLink` (relation facts of the node's own sponge table, `rest`), CB-4 gives `SigKSin`,
  `SigKSinC` (`sigKS_of_alias`) and `hmd` (`md_of_alias`); `B = 3390` (`blocks_P17`).
* **Readers** (`wsOf`, `trOfM`, `σOfM`, `σlOfM` of a memory map `mOf : Stack → Mem`): equal to the cells' values
  wherever `mOf q` agrees with the pair's memory on the stream and signature cells (`readers_of_agree`); `PUB`
  words do not matter there when those cells are not `PUB` (`memTi_pw`).
* **`nodeFacts6_of_cells`**: `NodeFacts6` from the guard, `TGoodE`, the layout facts, the `BITS` cells (not
  constrained by the deployed layout), the node's sponge relations, `hdec` and the readers.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-! ## Stream words -/

/-- **The stream words of a memory**: its `K` cells `sbC + j`, `j < 2^16`. -/
def wsOf (M : Mem) : List Word := (List.range (2 ^ 16)).map fun j ↦ (M.k (sbC + j)).val.toBitVec

theorem wsOf_length (M : Mem) : (wsOf M).length = 2 ^ 16 := by simp [wsOf]

theorem laneK_wsOf (M : Mem) {j : ℕ} (hj : j < 2 ^ 16) : laneK (wsOf M) j = M.k (sbC + j) := by
  simp only [laneK, wsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]

/-! ## The QLT constants -/

/-- **The deployed layout's constant cells** (the exporter's `specOf`): the zero cell, the QLT table. -/
def QltCst (lay : Lay) : Prop := lay.cst = [(zC, [0]), (qtC, qltData6 P6 lay6)]

/-- `qlt_of_cst` at any table `D` (KDN: the kernel checks it with `D` a variable, so it never evaluates
`qltData6 P6 lay6`). -/
theorem qlt_of_cst_aux {lay : Lay} {D : List FK} (h : lay.cst = [(zC, [0]), (qtC, D)]) (z : ℕ → FK) {x : ℕ}
    (hx : x < D.length) : (memOf lay z).k (qtC + x) = D.getD x 0 := by
  have h1 : ¬ (zC ≤ qtC + x ∧ qtC + x < zC + [(0 : FK)].length) := by
    simp only [zC, qtC, X0, List.length_singleton]; omega
  have h2 : qtC ≤ qtC + x ∧ qtC + x < qtC + D.length := ⟨by omega, by omega⟩
  show (lay.cst? (qtC + x)).getD _ = _
  rw [Lay.cst?, h, List.find?_cons_of_neg (by simpa only [decide_eq_true_eq] using h1),
    List.find?_cons_of_pos (by simpa only [decide_eq_true_eq] using h2)]
  simp

theorem qlt_of_cst {lay : Lay} (h : QltCst lay) (z : ℕ → FK) {x : ℕ} (hx : x < (qltData6 P6 lay6).length) :
    (memOf lay z).k (lay6.qt + x) = (qltData6 P6 lay6).getD x 0 := by
  have e : lay6.qt = qtC := rfl
  rw [e]
  exact qlt_of_cst_aux h z hx

/-! ## `PUB` cells and the header -/

/-- **The deployed layout's `PUB` cells**: `K` cell `pbC + l` (`l < 2^10`) is no constant and holds `PUB` word
`pubBase + l`. -/
def PubCells (Ti : TInst6) : Prop :=
  ∀ l < 2 ^ 10, Ti.lay.cst? (pbC + l) = none ∧ Ti.lay.wordK (pbC + l) = pubBase Ti + l ∧
    Ti.src? (pubBase Ti + l) = some .pub

theorem pub_cell {Ti : TInst6} (hP : PubCells Ti) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) {l : ℕ} (hl : l < 2 ^ 10) :
    (memTi Ti L pw p).k (pbC + l) = pw (pubBase Ti + l) := by
  obtain ⟨h1, h2, h3⟩ := hP l hl
  show (Ti.lay.cst? (pbC + l)).getD (Ti.zOf L pw p.1 p.2 (Ti.lay.wordK (pbC + l))) = _
  rw [h1, Option.getD_none, h2]
  unfold TInst6.zOf
  rw [h3]

/-- `PUB` lane `l` of a header's bytes. -/
theorem pwOf_lane (Ti : TInst6) (H : List UInt8) (l : ℕ) :
    pwOf Ti H (pubBase Ti + l) = w64 (le8 H (8 * l)).toUInt64 := by
  simp [pwOf]

/-- **`PUB` cell `pbC + l` is header lane `l`** (CD's public words). -/
theorem pub_lane {Ti : TInst6} (hP : PubCells Ti) (L : Lvm.M3.Lay) (H : List UInt8)
    (p : Column L.nuMain × Column L.nuRec) {l : ℕ} (hl : l < 2 ^ 10) :
    (memTi Ti L (pwOf Ti H) p).k (pbC + l) = w64 (le8 H (8 * l)).toUInt64 := by
  rw [pub_cell hP L _ p hl, pwOf_lane]

theorem le8_expand (H : List UInt8) (o : ℕ) : le8 H o =
    (H.getD (o + 0) 0).toNat + (H.getD (o + 1) 0).toNat * 2 ^ 8 + (H.getD (o + 2) 0).toNat * 2 ^ 16 +
      (H.getD (o + 3) 0).toNat * 2 ^ 24 + (H.getD (o + 4) 0).toNat * 2 ^ 32 + (H.getD (o + 5) 0).toNat * 2 ^ 40 +
      (H.getD (o + 6) 0).toNat * 2 ^ 48 + (H.getD (o + 7) 0).toNat * 2 ^ 56 := by
  unfold le8
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.map_append,
    List.sum_cons, List.sum_nil, List.sum_append]
  ring

theorem le8_lt (H : List UInt8) (o : ℕ) : le8 H o < 2 ^ 64 := by
  have hb : ∀ t, (H.getD (o + t) 0).toNat < 256 := fun t ↦ (H.getD (o + t) 0).toNat_lt
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  clear hb
  rw [le8_expand]
  generalize (H.getD (o + 0) 0).toNat = b0 at h0 ⊢
  generalize (H.getD (o + 1) 0).toNat = b1 at h1 ⊢
  generalize (H.getD (o + 2) 0).toNat = b2 at h2 ⊢
  generalize (H.getD (o + 3) 0).toNat = b3 at h3 ⊢
  generalize (H.getD (o + 4) 0).toNat = b4 at h4 ⊢
  generalize (H.getD (o + 5) 0).toNat = b5 at h5 ⊢
  generalize (H.getD (o + 6) 0).toNat = b6 at h6 ⊢
  generalize (H.getD (o + 7) 0).toNat = b7 at h7 ⊢
  norm_num
  omega

/-- **Byte `t` of a little-endian word is byte `o + t` of the list.** -/
theorem byteW_le8 (H : List UInt8) (o : ℕ) {t : ℕ} (ht : t < 8) :
    byteW (le8 H o).toUInt64 t = H.getD (o + t) 0 := by
  rw [byteW_toNat _ ht, show (le8 H o).toUInt64.toNat = le8 H o from by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (le8_lt H o)]
  apply UInt8.toNat_inj.mp
  have e : ∀ y : ℕ, y.toUInt8.toNat = y % 256 := fun y ↦ by simp [Nat.toUInt8]
  rw [e, le8_expand]
  have hb : ∀ t, (H.getD (o + t) 0).toNat < 256 := fun t ↦ (H.getD (o + t) 0).toNat_lt
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  clear hb
  interval_cases t <;>
  · generalize (H.getD (o + 0) 0).toNat = b0 at h0 ⊢
    generalize (H.getD (o + 1) 0).toNat = b1 at h1 ⊢
    generalize (H.getD (o + 2) 0).toNat = b2 at h2 ⊢
    generalize (H.getD (o + 3) 0).toNat = b3 at h3 ⊢
    generalize (H.getD (o + 4) 0).toNat = b4 at h4 ⊢
    generalize (H.getD (o + 5) 0).toNat = b5 at h5 ⊢
    generalize (H.getD (o + 6) 0).toNat = b6 at h6 ⊢
    generalize (H.getD (o + 7) 0).toNat = b7 at h7 ⊢
    norm_num
    omega

/-- **Four cells holding header lanes `k … k + 3` are the digest at bytes `8k`.** -/
theorem digAt_lanes {v : ℕ → FK} {a k : ℕ} {H : List UInt8}
    (hv : ∀ l < 4, v (a + l) = w64 (le8 H (8 * (k + l))).toUInt64) : digAt v a = dig32 H (8 * k) := by
  apply Vector.ext
  intro i hi
  simp only [digAt, dig32, Vector.getElem_ofFn]
  rw [digOfW_get _ hi, hv _ (by omega)]
  show byteW (le8 H (8 * (k + i / 8))).toUInt64 (i % 8) = _
  rw [byteW_le8 _ _ (Nat.mod_lt _ (by norm_num))]
  congr 1
  omega

/-- The header's byte layout: the 88 bytes before `vk` (magic, `b`, `n`, `h`, `c'`). -/
theorem hdrBytes_split (x : Hdr) :
    hdrBytes x = (V.magic6 ++ le64 x.b ++ le64 x.n ++ x.h.toList) ++ (x.c'.toList ++ (x.vk.toList ++
      (x.accIn.1.flatMap eBytes ++ eBytes x.accIn.2))) := by
  simp [hdrBytes, List.append_assoc]

theorem len56 (x : Hdr) : (V.magic6 ++ le64 x.b ++ le64 x.n ++ x.h.toList).length = 56 := by
  simp [V.magic6, le64]

theorem dig32_vk (x : Hdr) : dig32 (hdrBytes x) (8 * 11) = x.vk := by
  apply Vector.ext
  intro i hi
  simp only [dig32, Vector.getElem_ofFn]
  rw [hdrBytes_split, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len56]; omega), len56,
    List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
  simp only [Vector.length_toList, Vector.getElem?_toList]
  rw [show 8 * 11 + i - 56 - 32 = i by omega, Vector.getElem?_eq_getElem hi, Option.getD_some]

theorem dig32_cp (x : Hdr) : dig32 (hdrBytes x) (8 * 7) = x.c' := by
  apply Vector.ext
  intro i hi
  simp only [dig32, Vector.getElem_ofFn]
  rw [hdrBytes_split, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len56]; omega), len56,
    List.getElem?_append_left (by simp; omega)]
  simp only [Vector.getElem?_toList]
  rw [show 8 * 7 + i - 56 = i by omega, Vector.getElem?_eq_getElem hi, Option.getD_some]

section Pub

variable {Ti : TInst6} (hP : PubCells Ti) (L : Lvm.M3.Lay) (x : Hdr) (p : Column L.nuMain × Column L.nuRec)
include hP

/-- The digest at `PUB` cell `pbC + k` is the header's bytes `8k … 8k + 31`. -/
theorem pub_dig {k : ℕ} (hk : k + 4 ≤ 2 ^ 10) :
    digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + k) = dig32 (hdrBytes x) (8 * k) :=
  digAt_lanes fun l hl ↦ by rw [Nat.add_assoc, pub_lane hP L _ p (by omega)]

/-- **The key's cells**: header lanes 11–14 (FORMAT6 §2: `vk` at byte 88). -/
theorem key_cells : digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + 11) = x.vk := by
  rw [pub_dig hP L x p (by norm_num), dig32_vk]

/-- **`c'`'s cells**: header lanes 7–10 (FORMAT6 §2: `c'` at byte 56). -/
theorem cp_cells : digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + 7) = x.c' := by
  rw [pub_dig hP L x p (by norm_num), dig32_cp]

/-- **The flag** (header lane 1 = `b`) is `1` in node mode; `sigIl.flag = sigI.flag = lay6.fg`. -/
theorem flag_cell (hb : x.b = 1) : (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + 1) = 1 := by
  rw [pub_lane hP L _ p (by norm_num)]
  have e : le8 (hdrBytes x) (8 * 1) = 1 := by
    unfold le8
    have h : ∀ t ∈ List.range 8, ((hdrBytes x).getD (8 * 1 + t) 0).toNat * 2 ^ (8 * t) =
        ((le64 x.b).getD t 0).toNat * 2 ^ (8 * t) := by
      intro t ht
      have ht8 := List.mem_range.mp ht
      rw [hdrBytes_split, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [len56]; omega),
        List.getElem?_append_left (by simp [V.magic6, le64]; omega),
        List.getElem?_append_left (by simp [V.magic6, le64]; omega),
        List.getElem?_append_right (by simp [V.magic6]), List.getD_eq_getElem?_getD,
        show 8 * 1 + t - V.magic6.length = t by simp [V.magic6]]
    rw [List.map_congr_left h, hb]
    decide
  rw [e]
  rfl

omit hP in
/-- Cells whose word is not `PUB` do not depend on the public words. -/
theorem memTi_pw (pw pw' : ℕ → FK) {n : ℕ} (h : Ti.src? (Ti.lay.wordK n) ≠ some .pub) :
    (memTi Ti L pw p).k n = (memTi Ti L pw' p).k n := by
  show (Ti.lay.cst? n).getD (Ti.zOf L pw p.1 p.2 _) = (Ti.lay.cst? n).getD (Ti.zOf L pw' p.1 p.2 _)
  congr 1
  unfold TInst6.zOf
  rcases hs : Ti.src? (Ti.lay.wordK n) with _ | s
  · rfl
  · cases s <;> first | rfl | exact absurd hs h

end Pub

/-! ## CB-4: the `KS` alias cells -/

/-- **The `KS` alias cells** of the deployed layout hold the node's sponge rows: input lanes `X r l` (`r < 912`) at
`xsC + 17 r + l`; output lanes of rows `3072 + r` (`r < 449`) at `ysC + 4 r + l`, of rows `3584 + r` (`r < 400`) at
`ysC + 4·2^10 + 4 r + l`, of row `3034 = B − 1` at `mdC + l`. A layout fact on `Ti.ksW` once `X`, `Yl` are read
off the stack's sponge columns. -/
structure KSAlias (v : ℕ → FK) (X Yl : ℕ → ℕ → K) : Prop where
  xs : ∀ r < 912, ∀ l < 17, v (xsC + 17 * r + l) = FK.ofBF64 (X r l)
  ys : ∀ r < 449, ∀ l < 4, v (ysC + 4 * r + l) = FK.ofBF64 (Yl l (3072 + r))
  ysl : ∀ r < 400, ∀ l < 4, v (ysC + 4 * 2 ^ 10 + 4 * r + l) = FK.ofBF64 (Yl l (3584 + r))
  md : ∀ l < 4, v (mdC + l) = FK.ofBF64 (Yl l 3020)

section KS

variable {v : ℕ → FK} {ks : ℕ → K} {X Yl Mx : ℕ → ℕ → K}

/-- **`Q_sig`'s `KS` hypotheses** (both walks) from the node's sponge relations and the alias cells. -/
theorem sigKS_of_alias (hout : Lvm.KG.OutRel 12 25 ks Yl)
    (hlink : Lvm.KG.SpongeLink 12 (rowsBK2 3021 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X))
    (hA : KSAlias v X Yl) : SigKSin sigI v ∧ SigKSinC sigIl v := by
  have hn := W.nStepRowsC_eq
  refine ⟨W.sigKSin6 (by norm_num) hout hlink (fun r hr l hl ↦ hA.xs r (by omega) l hl)
    (fun r hr l hl ↦ hA.ys r (by omega) l hl) (fun t ht l hl ↦ ?_) (fun l hl ↦ hA.ys 447 (by norm_num) l hl)
    (fun l hl ↦ hA.ys 448 (by norm_num) l hl),
    W.sigKSinC6 (by norm_num) hout hlink (fun r hr l hl ↦ ?_) (fun r hr l hl ↦ hA.ysl r (by omega) l hl)
      (fun t ht l hl ↦ ?_)⟩
  · have := hA.ys (430 + t) (by omega) l hl
    rw [show ysC + 4 * (430 + t) + l = sigI.yc + 4 * t + l by simp only [sigI]; omega,
      show 3072 + (430 + t) = 3072 + 430 + t by omega] at this
    exact this
  · have := hA.xs (512 + r) (by omega) l hl
    rw [show xsC + 17 * (512 + r) + l = sigIl.xs + 17 * r + l by simp only [sigIl, sigI]; omega] at this
    exact this
  · have := hA.ysl (383 + t) (by omega) l hl
    rw [show ysC + 4 * 2 ^ 10 + 4 * (383 + t) + l = sigIl.yc + 4 * t + l by simp only [sigIl, sigI, hn]; omega,
      show 3584 + (383 + t) = 3584 + 383 + t by omega] at this
    exact this

/-- **CB-4's digest cells** (`hmd`) from the alias cells, at `B = 3021`. -/
theorem md_of_alias (hA : KSAlias v X Yl) : ∀ l < 4, v (sigI.md + l) = FK.ofBF64 (Yl l (3021 - 1)) :=
  fun l hl ↦ hA.md l hl

/-- `B = nBlk (hashedLen6 P6) = 3021` (CB-4's `blocks_P17`). -/
theorem nBlk_P6 : (3021 : ℕ) = Lvm.KSponge.nBlk (hashedLen6 P6) := W.blocks_P17.2.symm

end KS

/-! ## Readers -/

/-- **The child's trace read off a memory map** (the stream words, decoded). -/
def trOfM (mOf : Stack → Mem) (q : Stack) : Trace := decode6 physicalPlan (wsOf (mOf q))

/-- **`σ'` read off a memory map** (cells from `sigI.sg = sgC`). -/
def σOfM (mOf : Stack → Mem) (q : Stack) : Sig := sigAt' (mOf q).k sigI.sg

/-- **`σ_leaf` read off a memory map** (cells from `sigIl.sg = dstC`, chains in `permC` order). -/
def σlOfM (mOf : Stack → Mem) (q : Stack) : Sig := sigAtP (mOf q).k sigIl.sg

theorem digAt_congr {v v' : ℕ → FK} {a : ℕ} (h : ∀ l < 4, v (a + l) = v' (a + l)) : digAt v a = digAt v' a :=
  SigH.digOfW_congr fun l hl ↦ by show (v (a + l)).val = (v' (a + l)).val; rw [h l hl]

theorem sigAt'_congr {v v' : ℕ → FK} {a : ℕ} (h : ∀ i < 597, v (a + i) = v' (a + i)) :
    sigAt' v a = sigAt' v' a := by
  have e1 : v a = v' a := by simpa using h 0 (by norm_num)
  have e2 : (List.range wotsLen).map (fun i => digAt v (a + 1 + 4 * i)) =
      (List.range wotsLen).map (fun i => digAt v' (a + 1 + 4 * i)) :=
    List.map_congr_left fun i hi ↦ digAt_congr fun l hl ↦ by
      have hi' : i < 133 := List.mem_range.mp hi
      rw [show a + 1 + 4 * i + l = a + (1 + 4 * i + l) by omega, h _ (by omega)]
  have e3 : (List.range sigHeight).map (fun t => digAt v (a + 533 + 4 * t)) =
      (List.range sigHeight).map (fun t => digAt v' (a + 533 + 4 * t)) :=
    List.map_congr_left fun t ht ↦ digAt_congr fun l hl ↦ by
      have ht' : t < 16 := List.mem_range.mp ht
      rw [show a + 533 + 4 * t + l = a + (533 + 4 * t + l) by omega, h _ (by omega)]
  rw [sigAt', sigAt', e1, e2, e3]

theorem sigAtP_congr {v v' : ℕ → FK} {a : ℕ} (h : ∀ i < 597, v (a + i) = v' (a + i)) :
    sigAtP v a = sigAtP v' a := by
  have e1 : v a = v' a := by simpa using h 0 (by norm_num)
  have e2 : (List.range wotsLen).map (fun i => digAt v (a + 1 + 4 * posC i)) =
      (List.range wotsLen).map (fun i => digAt v' (a + 1 + 4 * posC i)) :=
    List.map_congr_left fun i hi ↦ digAt_congr fun l hl ↦ by
      have hi' : i < 133 := List.mem_range.mp hi
      have hp : posC i < 133 := by
        obtain ⟨hd, -, hlt, -⟩ := posC_spec hi'
        have hb : ∀ d ≤ 3, gOffC d + (grpC d).length ≤ 133 := by decide +kernel
        exact lt_of_lt_of_le hlt (hb _ hd)
      rw [show a + 1 + 4 * posC i + l = a + (1 + 4 * posC i + l) by omega, h _ (by omega)]
  have e3 : (List.range sigHeight).map (fun t => digAt v (a + 533 + 4 * t)) =
      (List.range sigHeight).map (fun t => digAt v' (a + 533 + 4 * t)) :=
    List.map_congr_left fun t ht ↦ digAt_congr fun l hl ↦ by
      have ht' : t < 16 := List.mem_range.mp ht
      rw [show a + 533 + 4 * t + l = a + (533 + 4 * t + l) by omega, h _ (by omega)]
  rw [sigAtP, sigAtP, e1, e2, e3]

/-- **The readers are the cells' values** wherever the memory map agrees with the pair's memory on the stream
cells and the two signatures' cells. -/
theorem readers_of_agree {M : Mem} {mOf : Stack → Mem} {q : Stack}
    (hs : ∀ j < 2 ^ 16, (mOf q).k (sbC + j) = M.k (sbC + j))
    (hσ : ∀ i < 597, (mOf q).k (sgC + i) = M.k (sgC + i))
    (hσl : ∀ i < 597, (mOf q).k (dstC + i) = M.k (dstC + i)) :
    trOfM mOf q = decode6 physicalPlan (wsOf M) ∧ σOfM mOf q = sigAt' M.k sigI.sg ∧ σlOfM mOf q = sigAtP M.k sigIl.sg := by
  refine ⟨?_, sigAt'_congr hσ, sigAtP_congr hσl⟩
  have e : (List.range (2 ^ 16)).map (fun j ↦ ((mOf q).k (sbC + j)).val.toBitVec) =
      (List.range (2 ^ 16)).map (fun j ↦ (M.k (sbC + j)).val.toBitVec) :=
    List.map_congr_left fun j hj ↦ by rw [hs j (List.mem_range.mp hj)]
  unfold trOfM wsOf
  rw [e]

/-! ## `NodeFacts6` from the cells -/

/-- **`Q_link`'s position bits** (`QIn6.bits` at the deployed layout): free committed cells of the deployed
layout (`bbC`, `.com`; no `BITS` row constrains them). -/
def PosBits6 (ws : List Word) (M : Mem) : Prop :=
  ∀ k < opensP17.length, ∀ j < (opensP17.getD k default).t, ∀ z < (opensP17.getD k default).h,
    M.k (bitBase6 opensP17 lay6 k + (opensP17.getD k default).h * j + z) =
      if ansBit6 P6 ws ((opensP17.getD k default).pd0 + j / (opensP17.getD k default).per)
        (j % (opensP17.getD k default).per * (opensP17.getD k default).h + z) then 1 else 0

/-- **`NodeFacts6` from the cells.** The guard and the relation as in `node6V_Q`; the layout facts `PowAuxIn`,
`QltCst`, `PubCells`, `KSAlias`; the `BITS` cells (`PosBits6`, `SigBits`, `SigBitsC`); the node's own sponge
relations (`OutRel`, `SpongeLink`) and its message rows on the stream (`hM`); the decision; the readers. The
stream words are `wsOf` of the memory, `B = 3035`, the public words CD's `pwOf Ti (hdrBytes x)`. -/
theorem nodeFacts6_of_cells (Φ : Phases) (trOf : Stack → Trace) (σOf σlOf : Stack → Sig) (x : Hdr) (q : Stack)
    (hb : x.b = 1) (Ti : TInst6) (L : Lvm.M3.Lay)
    (p : Column L.nuMain × Column L.nuRec) (N : ℕ) (ks : ℕ → K) (Yl Mx X : ℕ → ℕ → K)
    -- the guard and the relation
    (hQ : Ti.Q = progQ6 Ti.lay) (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true) (hE3 : NoE3 Ti.Q Ti.lay)
    (hok : Ti.Ok) (hrd : ReaddOk Ti.Q (memTi Ti L (pwOf Ti (hdrBytes x)) p))
    (hg : TGoodE Ti L (pwOf Ti (hdrBytes x)) p)
    (hinj : GInj N) (hN : (ctxOf Ti.Q).cells .K ≤ N) (hNs : sbC + 2 ^ 16 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    -- the layout facts
    (hpow : PowAuxIn Ti.lay) (hcst : QltCst Ti.lay) (hpub : PubCells Ti)
    (hA : KSAlias (memTi Ti L (pwOf Ti (hdrBytes x)) p).k X Yl)
    -- the `BITS` cells
    (hpb : PosBits6 (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)) (memTi Ti L (pwOf Ti (hdrBytes x)) p))
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pS Ti.lay ⟨nK, 0⟩)).1.1 (memTi Ti L (pwOf Ti (hdrBytes x)) p).k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pS Ti.lay ⟨nK, 0⟩)).1.2.pa
      (memTi Ti L (pwOf Ti (hdrBytes x)) p).k)
    (hProj : Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 (memTi Ti L (pwOf Ti (hdrBytes x)) p))
    -- the node's sponge table
    (hout : Lvm.KG.OutRel 12 25 ks Yl)
    (hlink : Lvm.KG.SpongeLink 12 (rowsBK2 3021 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X))
    (hM : ∀ i < 3072, ∀ l < 17,
      (Mx i l).toBitVec.toNat = lw (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)) (17 * i + l))
    -- the decision
    (hdec : F6 Φ P17 (digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.vk)
      (reassemble6 P6 (semanticTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p))))
      (accOf P17 (reassemble6 P6 (semanticTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p))))
        (semanticTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)))) = true)
    -- the readers
    (hvk : digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.vk = x.vk)
    (hcL : digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.cL = x.c')
    (htr : trOf q = physicalTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)))
    (hσ : σOf q = sigAt' (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.sg)
    (hσl : σlOf q = sigAtP (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigIl.sg) :
    NodeFacts6 Φ trOf σOf σlOf x q := by
  set M := memTi Ti L (pwOf Ti (hdrBytes x)) p with hMdef
  have hfl : M.k (pbC + 1) = 1 := flag_cell hpub L x p hb
  have hks := sigKS_of_alias hout hlink hA
  have hin : QIn6 physicalPlan opensP17 lay6 (wsOf M) M := by
    refine ⟨hfl, fun j hj ↦ (laneK_wsOf M hj).symm, ?_, ?_⟩
    · rw [table_kept]
      exact fun _ hx ↦ qlt_of_cst hcst _ hx
    · intro k hk j hj z hz
      rw [posBits_same hk hj]
      exact hpb k hk j hj z hz
  exact ⟨Ti, L, pwOf Ti (hdrBytes x), p, wsOf M, N, 3021, ks, Yl, Mx, X, hQ, hwf, htw, hE3, hok, hrd, hg,
    hin, wsOf_length M, hinj, hN, hNs, hinj', hfl, hks.1, hbits, hfl, hks.2, hbitsL, hProj,
    powRowsHold_of_tgoodE Ti L _ p hok hE3 hg hpow, by norm_num, hout, hlink, nBlk_P6, hM,
    md_of_alias hA, hdec, hvk, hcL, htr, hσ, hσl⟩

end Lvm6.Node.Dep
