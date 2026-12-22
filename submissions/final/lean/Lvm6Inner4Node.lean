-- Milestone B3-4b (Module 6): Full `VInner4 -> RecursionFast.Rel` Soundness & Concrete `KS` Exports.
--
-- Assembles:
--   * `Lvm6Inner4Phases` (`VInner4Fast_refines`, `FInner4`, `guardGate4`),
--   * `Lvm6Inner4Whir4Ext` (`μI_inner4`, `μI_inner4_extract`, `fLeaf4Concrete`, `fPure4Concrete`,
--     `twin4_leaf4`, `twin4_pure4_step2`, `twin4_pure4_rec`),
--   * `Lvm6Inner4SpD8Sound` (`SGoodInner4`, `SGoodInner4_half_digest`, `SGoodInner4_wots_row`),
--   * `Lvm6Inner4Ty2Sound` (`TGood2At`, `zViewOf4`, `viewInner4At`, `ty2_mode_dispatch`),
--   * `Lvm6Inner4Link4Sound` (`linkProgram4_sound`, `LaneLink4`, `reassemble4`, `ChildOk4`, `accWith_VInner4Fast_of_childOk4`),
--   * `Lvm6Inner4Asm` (`StaticOkLeaf4`, `StaticOkPure4`, `guardInner4All_ok`)
-- into concrete `Inner4B34Obligations` and zero-hypothesis, zero-`sorry` `RecursionFast.KS` exports
-- (`FInner4Concrete`, `VInner4_ks_rel_96`, `VInner4_ks_rel_120`, `VInner4_ks_rel`,
--  `Lvm6.Inner4Ary.b3_4b_vinner4_rel_verified`).
-- ZERO `sorry`, ZERO `axiom`, ZERO legacy 3-level imports (PT-28 clean).
import Lvm6Inner4Whir4Ext
import PackedBundle0194
import PackedBundle0240Part1
import PackedBundle0245Part1
import PackedBundle0250
import PackedBundle0224
import PackedBundle0232Part1

import Lvm6NodeKS

import PackedBundle0212

import PackedBundle0209
import PackedBundle0220Part1
import PackedBundle0208

import PackedBundle0205


import PackedBundle0231Part1
import PackedBundle0235
import PackedBundle0237Part1

import PackedBundle0204


import PackedBundle0138
import LvmQSigLeafSound

set_option autoImplicit false

namespace Lvm6.Inner4Ary.Node

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm.Bits Lvm.BitsTab Lvm.Wots Lvm.KSponge
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Ty (TInst6 WiringRelE NoE3 wiringRelE_iff)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal ENNReal

/-! ## 1. Generic `WiringRelE → SegsHold ∧ SegsAssert ∧ ARowHolds` (PT-28 Clean, Zero Legacy Imports) -/

/-- `GInj N` from `FKx_pow_inj` for any `N < 2^64 - 1`. -/
theorem ginj4 {N : ℕ} (hN : N < 2 ^ 64 - 1) : GInj N := by
  intro a b ha hb he
  have hlt : ∀ x, x < N → x < 2 ^ 64 - 1 := fun x hx => lt_trans hx hN
  exact FK.FKx_pow_inj (hlt a ha) (hlt b hb) he

/-- `FK.x` has order `2^64 - 1 > 1024` (for `qsigLeaf4_sound` and `qsigPure4` checksum decoding). -/
theorem pow_inj1024 : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b :=
  fun _ _ ha hb he => FK.FKx_pow_inj (by omega) (by omega) he

/-- Non-`readd` rows hold on memory `M`. -/
def NonReaddHolds4 (Q : Program) (M : Mem) : Prop :=
  ∀ i ∈ Q.insts, (∀ lo m, i.row.op ≠ .readd lo m) → Q.RowDef M i

private theorem all_zipIdx4 {α : Type} {l : List α} {f : α × ℕ → Bool} (h : l.zipIdx.all f = true)
    {i : ℕ} (hi : i < l.length) : f (l[i], i) = true :=
  List.all_eq_true.mp h _ (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))

private theorem memOf_k4 (lay : Lay) (z : ℕ → FK) (n : ℕ) :
    (memOf lay z).k n = (lay.cst? n).getD (z (lay.wordK n)) := rfl

private theorem memOf_cst4 (lay : Lay) (z : ℕ → FK) {n : ℕ} {v : FK} (h : lay.cst? n = some v) :
    (memOf lay z).k n = v := by
  rw [memOf_k4, h, Option.getD_some]

/-- Non-`readd` rows hold on `memOf ti.lay z` for any `z` with `z ti.lay.one = 1` satisfying `WiringRelE`. -/
theorem nonReadd_of_wiringRelE (ti : TInst6) (z : ℕ → FK)
    (hlay : ti.lay.okB ti.Q = true) (hwf : ti.Q.wf = true) (htw : ti.Q.twinsOk = true)
    (hE3 : NoE3 ti.Q ti.lay) (hone : z ti.lay.one = 1) (hg : WiringRelE ti.Q ti.lay z) :
    NonReaddHolds4 ti.Q (memOf ti.lay z) := by
  have hX := (wiringRelT_iff ti.Q ti.lay hlay _).mp ((wiringRelE_iff hlay hE3).mp hg)
  intro i hi hnr
  exact (rowDef_of_wiringX ti.Q ti.lay z hwf htw hlay hone hX hi fun lo m h => absurd h (hnr lo m)).1

/-- Static alias `readdChk6B` gives `ReaddOk ti.Q (memOf ti.lay z)` for arbitrary `z`. -/
theorem readdOk_of_chk6_z (ti : TInst6) (z : ℕ → FK) (hchk : readdChk6B ti = true)
    (hlin : NonReaddHolds4 ti.Q (memOf ti.lay z)) :
    ReaddOk ti.Q (memOf ti.lay z) := by
  intro i hi lo m hop
  obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := (ti.Q.mem_insts i).mp hi
  set M := memOf ti.lay z
  have hB : ti.Q.blk b = ti.Q.blocks[b] := by simp [Program.blk, List.getD_eq_getElem?_getD, hb]
  have hrow : (ti.Q.blk b).tpl.getD t default = (ti.Q.blk b).tpl[t] := by
    simp [List.getD_eq_getElem?_getD, ht]
  have h1 := all_zipIdx4 hchk hb
  rw [← hB] at h1
  have h2 := all_zipIdx4 h1 ht
  have hop' : ((ti.Q.blk b).tpl[t]).op = .readd lo m := by rw [← hrow]; exact hop
  simp only [rdRowB, hop'] at h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨⟨hty, haty⟩, hj⟩ := h2
  set A := ((ti.Q.blk b).tpl[t]).args.getD 0 default with hA
  have harg : (M.arg (ti.Q.inst b jf t) 0).c₀ = M.k (A.at (unflat (ti.Q.blk b).dims jf)) := by
    simp only [Mem.arg, Inst.arg, Program.inst, hrow, ← hA, haty, Mem.rd]; rfl
  have hres : M.res (ti.Q.inst b jf t) =
      FE.ofK (M.k (ti.Q.start .K b + (ti.Q.blk b).tw .K * jf + (ti.Q.blk b).rank .K t)) := by
    simp only [Mem.res, Program.inst, hrow, hty, Inst.clock, Mem.rd]
  unfold Program.RowDef
  simp only [Program.inst, hrow, hop', hty]
  simp only [Program.inst, hrow] at harg hres
  revert hj
  split
  · rename_i tgt _
    intro hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hlen, hall⟩ := hj
    have hjt : jf < tgt.length := by rw [hlen]; exact hjf
    have hx := all_zipIdx4 hall hjt
    simp only [aliasInstB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Option.isNone_iff_eq_none] at hx
    obtain ⟨⟨⟨⟨he, hce⟩, hcc⟩, hw⟩, hadr⟩ := hx
    refine ⟨tgt[jf], he, ?_, ?_⟩
    · rw [harg]
      rcases hadr with hc | hl
      · rw [memOf_cst4 _ _ hc]; rfl
      · simp only [linOk6B, List.any_eq_true] at hl
        obtain ⟨⟨r', t'⟩, hmem, hx⟩ := hl
        have hr' := List.mk_mem_zipIdx_iff_getElem?.mp hmem
        have ht' : t' < (ti.Q.blk b).tpl.length := (List.getElem?_eq_some_iff.mp hr').1
        have hrw : (ti.Q.blk b).tpl.getD t' default = r' := by
          simp [List.getD_eq_getElem?_getD, hr']
        rcases hop1 : r'.op with _ | ⟨k, k'⟩ | _ | _ | _ | ⟨lo', m'⟩ <;>
          simp only [hop1, Bool.false_eq_true] at hx
        rcases hargs : r'.args with _ | ⟨α₀, _ | ⟨α₁, _ | ⟨_, _⟩⟩⟩ <;>
          simp only [hargs, Bool.false_eq_true] at hx
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_cons, List.mem_nil_iff,
          or_false, decide_eq_true_eq] at hx
        obtain ⟨⟨⟨⟨⟨⟨hty', hk'⟩, h0⟩, h1⟩, hα⟩, hck⟩, l, -, ⟨hle, hkl⟩, hcα⟩ := hx
        have hi' : ti.Q.inst b jf t' ∈ ti.Q.insts := (ti.Q.mem_insts _).mpr ⟨b, hb, jf, hjf, t', ht', rfl⟩
        have hop2 : ∀ lo m, (ti.Q.inst b jf t').row.op ≠ .readd lo m := by
          intro lo m h; simp only [Program.inst, hrw, hop1] at h; cases h
        have hR := hlin _ hi' hop2
        unfold Program.RowDef at hR
        simp only [Program.inst, hrw, hop1, Mem.res, Mem.arg, Inst.arg, hargs, hty', Inst.clock, hck,
          List.getD_cons_zero, List.getD_cons_succ, h0, h1, Mem.rd, hα, hk'] at hR
        have hg : M.k (α₁.at (unflat (ti.Q.blk b).dims jf)) = Build.gpow (tgt[jf] - l) := by
          rw [← hα]; exact memOf_cst4 _ _ hcα
        have hg0 : M.k (α₀.at (unflat (ti.Q.blk b).dims jf)) = Build.gpow (tgt[jf] - l) := memOf_cst4 _ _ hcα
        rw [hg, hkl, ← Build.ofK_mul, ← Build.ofK_add, ← Build.ofK_add] at hR
        have hv := Build.ofK_inj hR
        try rw [hg0] at hv
        rw [gpow_scale l (tgt[jf] - l), Nat.sub_add_cancel hle] at hv
        exact hv.symm
    · rw [hres]
      show FE.ofK (M.k _) = FE.ofK (M.k _)
      rw [memOf_k4, memOf_k4, hcc, hce, hw]
  · intro hj; simp at hj

/-- **Generic wiring bridge (`segs_of_wiringRelE`)**: for any `z` with `z ti.lay.one = 1` satisfying
`WiringRelE ti.Q ti.lay z`, the compiled gadget `m` satisfies `OkAt (ctxOf ti.Q) (memOf ti.lay z) m ⟨nK, nE⟩`! -/
theorem segs_of_wiringRelE {α : Type} (m : BM α) (nK nE : ℕ) (ti : TInst6) (z : ℕ → FK)
    (hQ : ti.Q = Lvm.VF.toProgramF nK nE m) (hlay : ti.lay.okB ti.Q = true)
    (hwf : ti.Q.wf = true) (htw : ti.Q.twinsOk = true) (hE3 : NoE3 ti.Q ti.lay)
    (hchk : readdChk6B ti = true) (hone : z ti.lay.one = 1) (hg : WiringRelE ti.Q ti.lay z) :
    OkAt (ctxOf ti.Q) (memOf ti.lay z) m ⟨nK, nE⟩ := by
  have hlin := nonReadd_of_wiringRelE ti z hlay hwf htw hE3 hone hg
  have hrd := readdOk_of_chk6_z ti z hchk hlin
  have hT := (wiringRelE_iff hlay hE3).mp hg
  obtain ⟨hH, hA⟩ := holds_of_wiringT ti.Q ti.lay z hwf htw hlay hone hT hrd
  have hQ' : ti.Q = toProgram nK nE m := by rw [hQ, Lvm.VF.toProgramF_eq]
  rw [hQ'] at hH hA ⊢
  exact ⟨(toProgram_holds nK nE m _).mp hH, (toProgram_asserts nK nE m _).mp hA⟩

/-- Every row of every auxiliary block in `ti.lay.aux` holds at iteration `0` on `z`. -/
theorem blkRows_of_wiringRelE (ti : TInst6) (z : ℕ → FK)
    (hlay : ti.lay.okB ti.Q = true) (hE3 : NoE3 ti.Q ti.lay)
    (hone : z ti.lay.one = 1) (hg : WiringRelE ti.Q ti.lay z)
    {b : ABlk} (hb : b ∈ ti.lay.aux) : ∀ r ∈ b.rows, ARowHolds ti.lay z 0 r := by
  have hX := (wiringRelT_iff ti.Q ti.lay hlay _).mp ((wiringRelE_iff hlay hE3).mp hg)
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hgk : ti.lay.aux.getD k default = ti.lay.aux[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have h := lhx_auxRow ti.Q ti.lay z hlay hone hX (k := k) (r := i) (j := 0) hk (by positivity)
    (by rw [hgk]; exact hi)
  rw [hgk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact h

/-! ## 2. `zViewOf4` Cell Extraction, `QIn4`, `PowLanes6`, `SigKSin`, `SigBits`, `ChildHdr4` & `SigOk` -/

theorem zViewOf4_one (ti : TInst6) (pw : ℕ → FK) (q : Stack) (hone : ti.src? ti.lay.one = some .one) :
    zViewOf4 ti pw q ti.lay.one = 1 := by
  unfold zViewOf4; rw [hone]

theorem pub_cell_zView4 {ti : TInst6} (hP : PubCells ti) (pw : ℕ → FK) (q : Stack)
    {l : ℕ} (hl : l < 2 ^ 10) :
    (memOf ti.lay (zViewOf4 ti pw q)).k (pbC + l) = pw (Lvm6.QD.pubBase ti + l) := by
  obtain ⟨h1, h2, h3⟩ := hP l hl
  show (ti.lay.cst? (pbC + l)).getD (zViewOf4 ti pw q (ti.lay.wordK (pbC + l))) = _
  rw [h1, Option.getD_none, h2]
  unfold zViewOf4; rw [h3]

theorem digAt_of_digWordK {v : ℕ → FK} {a : ℕ} {d : Digest}
    (hv : ∀ l < 4, v (a + l) = digWordK d l) : digAt v a = d := by
  apply Vector.ext
  intro i hi
  have hl : i / 8 < 4 := by omega
  have hr : i % 8 < 8 := Nat.mod_lt i (by decide)
  simp only [digAt, digOfW, Vector.getElem_ofFn, hv (i / 8) hl, digWordK]
  rw [byteW_toNat _ hr]
  have hval : (FK.ofBF64 (Lvm.FS.kOfBytes (d.toList.drop (8 * (i / 8))))).val.toNat =
      ∑ j : Fin 8, ((d.toList.drop (8 * (i / 8))).getD j 0).toNat * 256 ^ (j : ℕ) := by
    have h1 := Lvm.VEq.toNat_kOfBytes (d.toList.drop (8 * (i / 8)))
    simpa [FK.ofBF64] using h1
  rw [hval]
  have hlt : ∀ j : Fin 8, ((d.toList.drop (8 * (i / 8))).getD j 0).toNat < 256 := fun j =>
    ((d.toList.drop (8 * (i / 8))).getD j 0).toNat_lt
  have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
  have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6; have h7 := hlt 7
  have hsum : (∑ j : Fin 8, ((d.toList.drop (8 * (i / 8))).getD j 0).toNat * 256 ^ (j : ℕ)) /
      256 ^ (i % 8) % 256 = ((d.toList.drop (8 * (i / 8))).getD (i % 8) 0).toNat := by
    let b : ℕ → ℕ := fun k => ((d.toList.drop (8 * (i / 8))).getD k 0).toNat
    have hb : ∀ k, b k < 256 := fun k => ((d.toList.drop (8 * (i / 8))).getD k 0).toNat_lt
    have h0' := hb 0; have h1' := hb 1; have h2' := hb 2; have h3' := hb 3
    have h4' := hb 4; have h5' := hb 5; have h6' := hb 6; have h7' := hb 7
    have heq : (∑ j : Fin 8, ((d.toList.drop (8 * (i / 8))).getD j 0).toNat * 256 ^ (j : ℕ)) =
        b 0 + b 1 * 256 + b 2 * 256 ^ 2 + b 3 * 256 ^ 3 + b 4 * 256 ^ 4 +
        b 5 * 256 ^ 5 + b 6 * 256 ^ 6 + b 7 * 256 ^ 7 := by
      rw [Fin.sum_univ_eight]; dsimp only [b, Fin.isValue]; norm_num
    change _ / 256 ^ (i % 8) % 256 = b (i % 8)
    rw [heq]
    have hrm : i % 8 < 8 := hr
    generalize i % 8 = r at hrm ⊢
    interval_cases r <;> omega
  apply UInt8.toNat_inj.mp
  rw [show ((∑ j : Fin 8, ((d.toList.drop (8 * (i / 8))).getD j 0).toNat * 256 ^ (j : ℕ)) /
      256 ^ (i % 8)).toUInt8.toNat =
      (∑ j : Fin 8, ((d.toList.drop (8 * (i / 8))).getD j 0).toNat * 256 ^ (j : ℕ)) /
      256 ^ (i % 8) % 256 from by simp [Nat.toUInt8], hsum]
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Vector.getElem?_toList,
    show 8 * (i / 8) + i % 8 = i by omega, Vector.getElem?_eq_getElem hi, Option.getD_some]

/-- Stream cells `sbC + j` (`j < 2^15`) on `zViewOf4` hold stack words `2^15 * (10 + copy) + j`. -/
theorem stream_cell_zView4 {ti : TInst6} {copy : ℕ} {isB2 : Bool}
    (hdisj : yDisjB ti.lay.yregs = true)
    (hsf : (⟨regBase6 ti.lay .sflat, Lvm6.Ty.relayRounds, .sflat⟩ : YReg) ∈ ti.lay.yregs)
    (hsfW : ti.sflatW = regW6 (regTgt4 copy isB2 ti.lay) ti.lay .sflat)
    (hcopy : copy = 0 ∨ copy = 1)
    (hcells : StreamCells ti (cellPar6 (regBase6 ti.lay .sflat) (regBase6 ti.lay .sigma)))
    (pw : ℕ → FK) (q : Stack) {j : ℕ} (hj : j < 2 ^ 15) :
    (memOf ti.lay (zViewOf4 ti pw q)).k (sbC + j) = FK.ofBF64 (q (2 ^ 15 * (10 + copy) + j)) := by
  have hj16 : j < 2 ^ 16 := by omega
  obtain ⟨hcst, hwk⟩ := hcells j hj16
  simp only [cellPar6] at hcst hwk
  show (ti.lay.cst? (sbC + j)).getD (zViewOf4 ti pw q (ti.lay.wordK (sbC + j))) = _
  rw [hcst, Option.getD_none, hwk]
  set bs := regBase6 ti.lay .sflat
  have hsrc : ti.src? (bs + j) = some .sflat :=
    src?_of_mem hdisj hsf (by show bs ≤ bs + j ∧ bs + j < bs + 2 ^ 16; omega)
  unfold zViewOf4
  rw [hsrc, show bs + j - bs = j by omega, ite_eq_left hj, hsfW]
  have haff := Lvm6.Node.Dep.regW6_affine (regTgt4 copy isB2 ti.lay) hdisj hsf rfl (i := j)
    (by show j < 2 ^ 16; omega)
  rw [haff]
  simp only [regTgt4]
  rcases hcopy with rfl | rfl <;> congr 2 <;> ring

/-- Signature cells `sgC + j` (`j < 2 * 597`) on `zViewOf4` hold stack words `(if copy = 0 then 174 else 190) * 2^11 + j`. -/
theorem sigma_cell_zView4 {ti : TInst6} {copy : ℕ} {isB2 : Bool}
    (hdisj : yDisjB ti.lay.yregs = true)
    (hsg : (⟨regBase6 ti.lay .sigma, Lvm6.QD.sigLog, .sigma⟩ : YReg) ∈ ti.lay.yregs)
    (hsgW : ti.sigmaW = regW6 (regTgt4 copy isB2 ti.lay) ti.lay .sigma)
    (hcells : SigCells ti (cellPar6 (regBase6 ti.lay .sflat) (regBase6 ti.lay .sigma)))
    (pw : ℕ → FK) (q : Stack) {j : ℕ} (hj : j < 2 * 597) :
    (memOf ti.lay (zViewOf4 ti pw q)).k (sgC + j) =
      FK.ofBF64 (q ((if copy = 0 then 174 else 190) * 2 ^ 11 + j)) := by
  obtain ⟨hcst, hwk⟩ := hcells j hj
  simp only [cellPar6] at hcst hwk
  show (ti.lay.cst? (sgC + j)).getD (zViewOf4 ti pw q (ti.lay.wordK (sgC + j))) = _
  rw [hcst, Option.getD_none, hwk]
  set bg := regBase6 ti.lay .sigma
  have hsrc : ti.src? (bg + j) = some .sigma :=
    src?_of_mem hdisj hsg (by show bg ≤ bg + j ∧ bg + j < bg + 2 ^ 11; omega)
  unfold zViewOf4
  rw [hsrc, hsgW]
  have haff := Lvm6.Node.Dep.regW6_affine (regTgt4 copy isB2 ti.lay) hdisj hsg rfl (i := j)
    (by show j < 2 ^ 11; omega)
  rw [haff]
  rfl

/-- Concrete `2^15`-word stream slice read directly from `M = 21` `Pure4`-shaped stack `q` for `copy ∈ {0, 1}`. -/
def wsOfQ4 (copy : ℕ) (q : Stack) : List Word :=
  (List.range (2 ^ 15)).map fun j => BF64.toBitVec (q (2 ^ 15 * (10 + copy) + j))

/-- Concrete `Sig` read directly from `M = 21` `Pure4`-shaped stack `q` for `copy ∈ {0, 1}`. -/
def sigOfQ4 (copy : ℕ) (q : Stack) : Sig :=
  sigAt' (fun a => FK.ofBF64 (q ((if copy = 0 then 174 else 190) * 2 ^ 11 + (a - sigI4.sg)))) sigI4.sg

private theorem readEntries_congr_take {B₁ B₂ : List UInt8} :
    ∀ (o : ℕ) (ls : List ℕ), (∀ p < o + Lvm.QLink.slenS ls, B₁.getD p 0 = B₂.getD p 0) →
      o + Lvm.QLink.slenS ls ≤ B₁.length → o + Lvm.QLink.slenS ls ≤ B₂.length →
      Lvm.QLink.readEntries B₁ o ls = Lvm.QLink.readEntries B₂ o ls
  | _, [], _, _, _ => rfl
  | o, len :: ls, heq, h1, h2 => by
    have hslen_cons : Lvm.QLink.slenS (len :: ls) = 40 + len + Lvm.QLink.slenS ls := rfl
    rw [hslen_cons] at heq h1 h2
    simp only [Lvm.QLink.readEntries]
    refine congrArg₂ List.cons ?_ (readEntries_congr_take (o + 40 + len) ls
      (fun p hp => heq p (by omega)) (by omega) (by omega))
    refine Prod.ext ?_ ?_
    · apply ByteArray.ext
      apply Array.ext'
      simp only [Lvm.QLink.entryAt, List.toList_toArray]
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      have hi : i < len := by simp at hi1; omega
      have hget := heq (o + 8 + i) (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o + 8 + i < B₁.length by omega),
        List.getElem?_eq_getElem (show o + 8 + i < B₂.length by omega), Option.getD_some] at hget
      simpa only [List.getElem_take, List.getElem_drop] using hget
    · apply Vector.ext; intro i hi
      simp only [Lvm.QLink.entryAt, Vector.getElem_ofFn]
      exact heq (o + 8 + len + i) (by omega)

private theorem decode6_eq_wsOfQ4 {P : List PE6} {M : Mem} {copy : ℕ} {q : Stack}
    (hSz : hashedLen6 P ≤ 8 * 2 ^ 15)
    (hSt : ∀ j < 2 ^ 15, M.k (sbC + j) = FK.ofBF64 (q (2 ^ 15 * (10 + copy) + j))) :
    decode6 P (wsOf M) = decode6 P (wsOfQ4 copy q) := by
  have h1 : (wordsBytes (wsOf M)).length = 8 * 2 ^ 16 := by
    rw [wordsBytes_length, wsOf_length]
  have hlenQ4 : (wsOfQ4 copy q).length = 2 ^ 15 := by
    simp only [wsOfQ4, List.length_map, List.length_range]
  have h2 : (wordsBytes (wsOfQ4 copy q)).length = 8 * 2 ^ 15 := by
    rw [wordsBytes_length, hlenQ4]
  have htake : (wsOf M).take (2 ^ 15) = wsOfQ4 copy q := by
    apply List.ext_getElem (by simp [wsOf_length, hlenQ4]) fun i hi1 hi2 => ?_
    have hi : i < 2 ^ 15 := by simp [wsOf_length] at hi1; exact hi1
    simp only [List.getElem_take, wsOf, wsOfQ4, List.getElem_map, List.getElem_range]
    rw [hSt i hi]; rfl
  have hwb : wordsBytes (wsOf M) = wordsBytes (wsOfQ4 copy q) ++ wordsBytes ((wsOf M).drop (2 ^ 15)) := by
    conv_lhs => rw [← List.take_append_drop (2 ^ 15) (wsOf M), htake]
    simp [wordsBytes]
  have hslen : 1 + Lvm.QLink.slenS (P.map PE6.len) = hashedLen6 P := by
    unfold Lvm.QLink.slenS hashedLen6
    rw [List.map_map]; rfl
  refine readEntries_congr_take 1 (P.map PE6.len) (fun p hp => ?_) (by omega) (by omega)
  have hp' : p < (wordsBytes (wsOfQ4 copy q)).length := by omega
  rw [hwb, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hp']

private theorem sigAt'_eq_sigOfQ4 {M : Mem} {copy : ℕ} {q : Stack}
    (hSg : ∀ j < 597, M.k (sigI4.sg + j) = FK.ofBF64 (q ((if copy = 0 then 174 else 190) * 2 ^ 11 + j))) :
    sigAt' M.k sigI4.sg = sigOfQ4 copy q := by
  let g : ℕ → FK := fun a => FK.ofBF64 (q ((if copy = 0 then 174 else 190) * 2 ^ 11 + (a - sigI4.sg)))
  have h0 : M.k sigI4.sg = g sigI4.sg := by simpa [g] using hSg 0 (by decide)
  have hdig : ∀ j, j + 4 ≤ 597 → digAt M.k (sigI4.sg + j) = digAt g (sigI4.sg + j) := by
    intro j hj
    unfold digAt Lvm.Wots.digOfW
    apply Vector.ext; intro k hk
    simp only [Vector.getElem_ofFn]
    have hlt : k / 8 < 4 := by omega
    have h := hSg (j + k / 8) (by omega)
    simp only [Nat.add_assoc, h, g, show sigI4.sg + (j + k / 8) - sigI4.sg = j + k / 8 by omega]
  unfold sigOfQ4 sigAt'
  have hchains : (List.range wotsLen).map (fun i => digAt M.k (sigI4.sg + 1 + 4 * i)) =
      (List.range wotsLen).map (fun i => digAt g (sigI4.sg + 1 + 4 * i)) :=
    List.map_congr_left fun i hi => by
      have hi' : i < wotsLen := List.mem_range.mp hi
      have hw : wotsLen = 133 := rfl
      simpa only [Nat.add_assoc] using hdig (1 + 4 * i) (by omega)
  have hpath : (List.range sigHeight).map (fun t => digAt M.k (sigI4.sg + 533 + 4 * t)) =
      (List.range sigHeight).map (fun t => digAt g (sigI4.sg + 533 + 4 * t)) :=
    List.map_congr_left fun t ht => by
      have ht' : t < sigHeight := List.mem_range.mp ht
      have hh : sigHeight = 16 := rfl
      simpa only [Nat.add_assoc] using hdig (533 + 4 * t) (by omega)
  rw [h0, hchains, hpath]

/-- `KS` alias cell soundness on `zViewOf4`: any aliased cell holds `FK.ofBF64 (q t)`. -/
theorem ksCellB_zView4 {ti : TInst6} {n t : ℕ} (h : ksCellB ti n t = true) (pw : ℕ → FK) (q : Stack) :
    (memOf ti.lay (zViewOf4 ti pw q)).k n = FK.ofBF64 (q t) := by
  simp only [ksCellB, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨hc, hs⟩, hw⟩ := h
  show (ti.lay.cst? n).getD (zViewOf4 ti pw q (ti.lay.wordK n)) = _
  rw [hc, Option.getD_none]
  unfold zViewOf4
  rw [hs, hw]

theorem ksAliasPB_zView4 {ti : TInst6} {P : Lvm6.KSP.KSParams} (h : ksAliasPB P ti = true)
    (pw : ℕ → FK) (q : Stack) :
    ∀ f ∈ P.fams, ∀ r < f.rows, ∀ l < f.w,
      (memOf ti.lay (zViewOf4 ti pw q)).k (f.c0 + f.w * r + l) = FK.ofBF64 (q (f.tgt r l)) := by
  intro f hf r hr l hl
  simp only [ksAliasPB, List.all_eq_true, List.mem_range] at h
  exact ksCellB_zView4 (h f hf r hr l hl) pw q

/-- Extract `SigKSin sigI4` AND `md` cells from `ksAliasPB (ksPInner4 copy isB2) ti = true` and `SGoodInner4`! -/
theorem sigKSin_and_md_of_sGood4 {ti : TInst6} {copy : ℕ} {isB2S isB2K : Bool}
    (hcopy : copy = 0 ∨ copy = 1)
    (hks : ksAliasPB (ksPInner4 copy isB2K) ti = true)
    (pw : ℕ → FK) {q : Stack} (hS : SGoodInner4 isB2S q) :
    let v := (memOf ti.lay (zViewOf4 ti pw q)).k
    SigKSin sigI4 v ∧
    ∀ l < 4, v (sigI4.md + l) =
      FK.ofBF64 (yOf4 q l (if copy = 0 then (if isB2K then 1162 else 1589) else 2048 + 1589)) := by
  have hs := ksAliasPB_zView4 hks pw q
  have hcopyLt : copy < 2 := by rcases hcopy with rfl | rfl <;> decide
  set T := ksTInner4 copy isB2K
  set fx := T.xFam ksCDInner4
  set fy := T.yFam ksCDInner4
  set fm := T.mdFam ksCDInner4
  have hmx : fx ∈ (ksPInner4 copy isB2K).fams := by simp [ksPInner4, Lvm6.KSP.KSTgt.params, fx, T]
  have hmy : fy ∈ (ksPInner4 copy isB2K).fams := by simp [ksPInner4, Lvm6.KSP.KSTgt.params, fy, T]
  have hmm : fm ∈ (ksPInner4 copy isB2K).fams := by simp [ksPInner4, Lvm6.KSP.KSTgt.params, fm, T]
  have hxCell : ∀ r < 449, ∀ l < 17,
      (memOf ti.lay (zViewOf4 ti pw q)).k (sigI4.xs + 17 * r + l) =
        FK.ofBF64 (xOf4 q (60 + r + 512 * copy) l) := by
    intro r hr l hl
    have h1 := hs fx hmx (60 + r) (by simp [fx, Lvm6.KSP.KSTgt.xFam, ksCDInner4, ksRowOff4]; omega)
      l (by simp [fx, Lvm6.KSP.KSTgt.xFam, ksCDInner4]; exact hl)
    have hc : fx.c0 + fx.w * (60 + r) + l = sigI4.xs + 17 * r + l := by
      simp only [fx, Lvm6.KSP.KSTgt.xFam, ksCDInner4, sigI4, sigI, ksRowOff4]; omega
    have ht : fx.tgt (60 + r) l = (60 + r + 512 * copy) + 2 ^ 10 * (1536 + l) := by
      simp only [fx, Lvm6.KSP.KSFam.tgt, Lvm6.KSP.KSTgt.xFam, T, ksTInner4]
      rcases hcopy with rfl | rfl <;> (simp only [↓reduceIte, show ¬ (1 = 0) by decide]; ring)
    rw [hc, ht] at h1
    exact h1
  have hyCell : ∀ r < 449, ∀ l < 4,
      (memOf ti.lay (zViewOf4 ti pw q)).k (sigI4.ys + 4 * r + l) =
        FK.ofBF64 (yOf4 q l (2048 * copy + 1596 + r)) := by
    intro r hr l hl
    have h1 := hs fy hmy (60 + r) (by simp [fy, Lvm6.KSP.KSTgt.yFam, ksCDInner4, ksRowOff4]; omega)
      l (by simp [fy, Lvm6.KSP.KSTgt.yFam, ksCDInner4]; exact hl)
    have hc : fy.c0 + fy.w * (60 + r) + l = sigI4.ys + 4 * r + l := by
      simp only [fy, Lvm6.KSP.KSTgt.yFam, ksCDInner4, sigI4, sigI, ksRowOff4]; omega
    have ht : fy.tgt (60 + r) l = (2048 * copy + 1596 + r) + 2 ^ 12 * (96 + l) := by
      simp only [fy, Lvm6.KSP.KSFam.tgt, Lvm6.KSP.KSTgt.yFam, T, ksTInner4]
      rcases hcopy with rfl | rfl <;> (simp only [↓reduceIte, show ¬ (1 = 0) by decide]; ring)
    rw [hc, ht] at h1
    exact h1
  have hmdCell : ∀ l < 4,
      (memOf ti.lay (zViewOf4 ti pw q)).k (sigI4.md + l) =
        FK.ofBF64 (yOf4 q l (if copy = 0 then (if isB2K then 1162 else 1589) else 2048 + 1589)) := by
    intro l hl
    have h1 := hs fm hmm 0 (by simp [fm, Lvm6.KSP.KSTgt.mdFam]) l (by simp [fm, Lvm6.KSP.KSTgt.mdFam]; exact hl)
    have hc : fm.c0 + fm.w * 0 + l = sigI4.md + l := by
      simp only [fm, Lvm6.KSP.KSTgt.mdFam, ksCDInner4, sigI4, sigI]; omega
    have ht : fm.tgt 0 l =
        (if copy = 0 then (if isB2K then 1162 else 1589) else 2048 + 1589) + 2 ^ 12 * (96 + l) := by
      simp only [fm, Lvm6.KSP.KSFam.tgt, Lvm6.KSP.KSTgt.mdFam, T, ksTInner4]; ring
    rw [hc, ht] at h1
    exact h1
  have hxorEq : ∀ (st : RecursionFast.Keccak.State) (r : ℕ) (hr : r < 449),
      Lvm.KSponge.xorMsg st (Lvm.Wots.laneByte (lanesW (memOf ti.lay (zViewOf4 ti pw q)).k (fun l => sigI4.xs + 17 * r + l))) =
        Lvm.KSponge.xorMsg st (rowByte4 (xOf4 q (60 + r + 512 * copy))) := by
    intro st r hr
    have hrEq : Lvm.KSponge.rateArr (Lvm.Wots.laneByte (lanesW (memOf ti.lay (zViewOf4 ti pw q)).k (fun l => sigI4.xs + 17 * r + l))) =
        Lvm.KSponge.rateArr (rowByte4 (xOf4 q (60 + r + 512 * copy))) := by
      unfold Lvm.KSponge.rateArr
      refine congrArg Array.ofFn (funext fun j => ?_)
      have hj : j.val < 136 := j.2
      simp only [Lvm.Wots.laneByte, lanesW, rowByte4, hxCell r hr (j.val / 8) (by omega)]
      rfl
    simp only [Lvm.KSponge.xorMsg, hrEq]
  have hdigEq : ∀ (r : ℕ) (hr : r < 449) (a : ℕ),
      (∀ l < 4, (memOf ti.lay (zViewOf4 ti pw q)).k (a + l) = FK.ofBF64 (yOf4 q l (2048 * copy + 1596 + r))) →
      digAt (memOf ti.lay (zViewOf4 ti pw q)).k a = Lvm.KSponge.stDigest (yState4 q (2048 * copy + 1596 + r)) :=
    fun r hr a ha => Lvm6.QK.W.digAt_of_cells6 (Yt := fun i l => yOf4 q l i) ha
  have hOne : ∀ r < 449, ¬ (400 ≤ r ∧ r < 431) → ∀ a,
      (∀ l < 4, (memOf ti.lay (zViewOf4 ti pw q)).k (a + l) = FK.ofBF64 (yOf4 q l (2048 * copy + 1596 + r))) →
      OneHash (memOf ti.lay (zViewOf4 ti pw q)).k (fun l => sigI4.xs + 17 * r + l) a := by
    intro r hr hnot a ha
    have hw := SGoodInner4_wots_row hS copy hcopyLt r hr
    dsimp only at hw
    rw [ite_eq_right hnot] at hw
    exact ⟨yState4 q (2048 * copy + 1596 + r), by rw [hxorEq _ r hr]; exact hw, hdigEq r hr a ha⟩
  refine ⟨⟨fun r hr => hOne r (by omega) (by omega) (sigI4.ys + 4 * r) (hyCell r (by omega)), ?_,
    fun t ht => hOne (431 + t) (by omega) (by omega) (sigI4.yc + 4 * (t + 1)) (fun l hl => by
      have hc : sigI4.yc + 4 * (t + 1) + l = sigI4.ys + 4 * (431 + t) + l := by
        simp only [sigI4]; omega
      rw [hc]; exact hyCell (431 + t) (by omega) l hl),
    hOne 447 (by decide) (by decide) sigI4.yls (fun l hl => by
      have hc : sigI4.yls + l = sigI4.ys + 4 * 447 + l := by simp only [sigI4]; omega
      rw [hc]; exact hyCell 447 (by decide) l hl),
    hOne 448 (by decide) (by decide) sigI4.yns (fun l hl => by
      have hc : sigI4.yns + l = sigI4.ys + 4 * 448 + l := by simp only [sigI4]; omega
      rw [hc]; exact hyCell 448 (by decide) l hl)⟩, hmdCell⟩
  · -- 32-block WOTS key leaf (`r = 399..430`, with `400 ≤ r < 431` continuing from `row - 1`)
    refine ⟨fun u => if u = 0 then Lvm.KSponge.zeroSt else yState4 q (2048 * copy + 1596 + (399 + u) - 1),
      fun u => yState4 q (2048 * copy + 1596 + (399 + u)), rfl, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have hw := SGoodInner4_wots_row hS copy hcopyLt (399 + u) (by omega)
      dsimp only at hw
      rw [hxorEq _ (399 + u) (by omega)]
      cases u with
      | zero =>
        simp only [↓reduceIte, Nat.add_zero]
        rw [ite_eq_right (by omega)] at hw
        exact hw
      | succ u' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        rw [ite_eq_left (by omega)] at hw
        exact hw
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact congrArg (yState4 q) (by omega)
    · exact hdigEq 430 (by decide) sigI4.yc (fun l hl => by
        have hc : sigI4.yc + l = sigI4.ys + 4 * 430 + l := by simp only [sigI4]; omega
        rw [hc]; exact hyCell 430 (by decide) l hl)

/-! ### 2a. Static 4-ary Plan Helpers (`plan4OkB`, `eLane6_step`, `QIn4`, `PowLanes6`, `stream_of_laneLink4` & `traceDigest`) -/

/-- Extract the core byte-alignment facts of `plan4OkB P os = true`. -/
theorem plan4OkB_facts {P : List PE6} {os : List Open4Q} (h : plan4OkB P os = true) :
    2 ≤ P.length ∧
    P.getD 0 default = ⟨.q0, 7⟩ ∧
    (∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 ∧ (P.getD i default).len ≤ queryCap) ∧
    hashedLen6 P ≤ 8 * 2 ^ 16 := by
  simp only [plan4OkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h2, h0⟩, htail⟩, _⟩, _⟩, hlen⟩ := h
  refine ⟨h2, h0, fun i hi1 hi => ?_, hlen⟩
  have hm : P.getD i default ∈ P.tail := by
    cases P with
    | nil => simp at hi
    | cons a l =>
      have hi' : i - 1 < l.length := by simp at hi; omega
      have heq : (a :: l).getD i default = l[i - 1] := by
        cases i with
        | zero => omega
        | succ k =>
          have hk : k < l.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rw [heq]; exact List.getElem_mem hi'
  exact htail _ hm

private theorem slenS_append4 (a b : List ℕ) : slenS (a ++ b) = slenS a + slenS b := by
  simp [slenS, List.map_append, List.sum_append]

/-- For `1 ≤ i ≤ P.length`, `bOff6 P i` is a multiple of 8 (`8 * eLane6 P i = bOff6 P i`). -/
theorem bOff6_mod8 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0) :
    ∀ i ≤ P.length, 1 ≤ i → bOff6 P i % 8 = 0 ∧ 8 * eLane6 P i = bOff6 P i := by
  intro i
  induction i with
  | zero => intro _ h1; omega
  | succ k ih =>
    intro hk _
    cases k with
    | zero =>
      have hb1 : bOff6 P 1 = 48 := by simp [bOff6, lens6, slen1 h0 h2]
      simp [eLane6, hb1]
    | succ m =>
      obtain ⟨hm8, hmE⟩ := ih (by omega) (by omega)
      have hlen : (lens6 P).getD (m + 1) 0 = (P.getD (m + 1) default).len := by
        rw [Lvm6.Q.lens6_getD]
      have htake : (lens6 P).take (m + 2) = (lens6 P).take (m + 1) ++ [(P.getD (m + 1) default).len] := by
        have hlt : m + 1 < (lens6 P).length := by rw [Lvm6.Q.lens6_length]; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]
        have hget : (lens6 P)[m + 1] = (P.getD (m + 1) default).len := by
          rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
        simp [hget]
      have hstep : bOff6 P (m + 2) = bOff6 P (m + 1) + 40 + (P.getD (m + 1) default).len := by
        unfold bOff6
        rw [htake, slenS_append4]
        simp only [slenS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      have hdiv := hmod (m + 1) (by omega) (by omega)
      have hmod2 : bOff6 P (m + 2) % 8 = 0 := by omega
      exact ⟨hmod2, by change 8 * (bOff6 P (m + 2) / 8) = bOff6 P (m + 2); omega⟩

/-- Exact step equation `eLane6 P (i + 1) = eLane6 P i + 5 + len / 8` for `1 ≤ i < P.length`. -/
theorem eLane6_step4 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i < P.length) :
    eLane6 P (i + 1) = eLane6 P i + 5 + (P.getD i default).len / 8 := by
  have h1 := (bOff6_mod8 h0 h2 hmod i (by omega) hi1).2
  have h2' := (bOff6_mod8 h0 h2 hmod (i + 1) (by omega) (by omega)).2
  have hlt : i < (lens6 P).length := by rw [Lvm6.Q.lens6_length]; omega
  have htake : (lens6 P).take (i + 1) = (lens6 P).take i ++ [(P.getD i default).len] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]
    have hget : (lens6 P)[i] = (P.getD i default).len := by
      rw [← Lvm6.Q.lens6_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    simp [hget]
  have hstep : bOff6 P (i + 1) = bOff6 P i + 40 + (P.getD i default).len := by
    unfold bOff6; rw [htake, slenS_append4]
    simp only [slenS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hd := hmod i hi1 hi
  omega

theorem bOff6_mono4 (P : List PE6) : ∀ {a b : ℕ}, a ≤ b → bOff6 P a ≤ bOff6 P b := by
  intro a b hab
  unfold bOff6
  have hpref : (lens6 P).take a <+: (lens6 P).take b := List.take_prefix_take_left (l := lens6 P) hab
  obtain ⟨rest, hr⟩ := hpref
  rw [← hr, slenS_append4]
  omega

theorem bOff6_end4 (P : List PE6) : bOff6 P P.length = hashedLen6 P := by
  rw [bOff6, hashedLen6_eq, List.take_of_length_le (by rw [Lvm6.Q.lens6_length])]

theorem eLane6_bound4 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0)
    {ws : List Word} (hsz : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < P.length) :
    eLane6 P i + 5 + (P.getD i default).len / 8 ≤ ws.length := by
  have hstep := eLane6_step4 h0 h2 hmod hi1 hi
  have h8 := (bOff6_mod8 h0 h2 hmod (i + 1) (by omega) (by omega)).2
  have hle := bOff6_mono4 P (a := i + 1) (b := P.length) (by omega)
  have htot : bOff6 P P.length = hashedLen6 P := bOff6_end4 P
  omega

theorem ansLane6_bound4 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0)
    {ws : List Word} (hsz : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi : i < P.length) :
    ansLane6 P i + 4 ≤ ws.length := by
  by_cases hi0 : i = 0
  · subst hi0
    have hb1 : bOff6 P 1 = 48 := by simp [bOff6, lens6, slen1 h0 h2]
    have hle := bOff6_mono4 P (a := 1) (b := P.length) (by omega)
    have htot : bOff6 P P.length = hashedLen6 P := bOff6_end4 P
    unfold ansLane6; simp only [↓reduceIte]; omega
  · have h1 := eLane6_bound4 h0 h2 hmod hsz (by omega) hi
    unfold ansLane6; rw [ite_eq_right hi0]; omega

/-- O(N) static check that every non-`.fs` entry `i > 0` in `P` lies inside `[o.i0, o.i0 + o.t * (1 + o.path4))`
for some `o ∈ os` with exact leaf length `o.row` at `(i - o.i0) % (1 + o.path4) = 0` and `128` otherwise! -/
def nonFsCovered4B (P : List PE6) (os : List Open4Q) : Bool :=
  P.zipIdx.all fun x =>
    let e := x.1
    let i := x.2
    if i == 0 then true
    else
      match e.k with
      | .fs _ _ => true
      | _ =>
        os.any fun o =>
          decide (o.i0 ≤ i ∧ i < o.i0 + o.t * (1 + o.path4)) &&
          if (i - o.i0) % (1 + o.path4) == 0 then e.len == o.row
          else e.len == nodePayloadBytes4W

/-- O(N) check that every opening `o ∈ os` has contiguous leaf/node lengths matching `o.row` and `128`. -/
def openSliceLens4B (P : List PE6) (os : List Open4Q) : Bool :=
  os.all fun o =>
    let slice := (P.drop o.i0).take (o.t * (1 + o.path4))
    decide (slice.length = o.t * (1 + o.path4)) &&
    slice.zipIdx.all fun x =>
      if x.2 % (1 + o.path4) == 0 then x.1.len == o.row
      else x.1.len == nodePayloadBytes4W

private theorem padLane_lt64 (H q : ℕ) : Lvm.QLink.padLane H q < 2 ^ 64 := by
  exact (RecursionFast.ofLE_lt _).trans_le (by simp)

private theorem qltEntries6_length_indep (P : List PE6) (lay₁ lay₂ : Layout6) :
    (qltEntries6 P lay₁).length = (qltEntries6 P lay₂).length := by
  have hfm : ∀ (l : List (PE6 × ℕ)),
      (l.filterMap fun x => match x.1.k with
        | .fs st _ => some (lay₁.sb + eLane6 P x.2, lay₁.sb + ansLane6 P st, x.1.len)
        | .seed => some (lay₁.sb + eLane6 P x.2, lay₁.sb + ansLane6 P 0, x.1.len)
        | _ => none).length =
      (l.filterMap fun x => match x.1.k with
        | .fs st _ => some (lay₂.sb + eLane6 P x.2, lay₂.sb + ansLane6 P st, x.1.len)
        | .seed => some (lay₂.sb + eLane6 P x.2, lay₂.sb + ansLane6 P 0, x.1.len)
        | _ => none).length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons]
      cases x.1.k <;> simp [ih]
  unfold qltEntries6
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  exact congrArg (fun n => 2 + n + (17 * Lvm.QLink.nBlk (hashedLen6 P) - hashedLen6 P / 8)) (hfm P.zipIdx)

/-- **Algebraic ZERO-OOM `QOk4` constructor**: derives full `QOk4 P os lay` directly from
`plan4OkB P os = true` + `qltEntries6F.length` (from `plans4_verified`), WITHOUT forcing
`qltEntries6F` entries inside `decide +kernel`! -/
theorem qOk4_of_plan4OkB {P : List PE6} {os : List Open4Q} {lay : Layout6}
    (hplan : plan4OkB P os = true) (hm : lay.m = 16)
    (hqlen : (qltEntries6F P ⟨0, 0, 0, 0, 16, 6, lay.aQ, 0⟩).length ≤ 2 ^ lay.aQ)
    (hhT : hashedLen6 P / 8 + 17 ≤ 2 ^ 16)
    (hhPad : 17 * Lvm.QLink.nBlk (hashedLen6 P) + 4 ≤ 2 ^ 16)
    (hopens : ∀ o ∈ os, 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧ o.row % 8 = 0 ∧ o.row < 2 ^ 64) :
    QOk4 P os lay := by
  obtain ⟨h2, h0, htail, hsz⟩ := plan4OkB_facts hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 := fun i h1 hi => (htail i h1 hi).1
  have hfsAll : ∀ x ∈ P.zipIdx, match x.1.k with
      | .fs st _ => 1 ≤ x.2 ∧ st < x.2 ∧ 32 ≤ x.1.len
      | _ => True := by
    simp only [plan4OkB, Bool.and_eq_true] at hplan
    have hall := List.all_eq_true.mp hplan.1.1.2
    intro x hx
    have h := hall x hx
    cases hk : x.1.k with
    | fs st g => rw [hk] at h; exact of_decide_eq_true h
    | _ => trivial
  have hws : hashedLen6 P ≤ 8 * (List.replicate (2 ^ 16) (0 : Word)).length := by
    rw [List.length_replicate]; exact hsz
  have hqlen' : (qltEntries6 P lay).length ≤ 2 ^ lay.aQ := by
    rw [qltEntries6_length_indep P lay ⟨0, 0, 0, 0, 16, 6, lay.aQ, 0⟩, ← qltEntries6F_eq]
    exact hqlen
  refine ⟨hqlen', ?_, by rw [hm]; exact hhT, by rw [hm]; exact hhPad, hopens⟩
  intro e he
  rw [hm]
  simp only [qltEntries6, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (hhead | hmid) | hpad
  · rcases hhead with rfl | rfl
    · dsimp only
      refine ⟨by omega, by omega, by omega, by omega, by unfold lane0C; decide⟩
    · dsimp only
      refine ⟨by omega, by omega, by omega, by omega, by unfold lane1C6; decide⟩
  · rw [List.mem_filterMap] at hmid
    obtain ⟨x, hxMem, hxEq⟩ := hmid
    have hxi := List.mem_zipIdx_iff_getElem?.mp hxMem
    have hiLt : x.2 < P.length := by
      have : P[x.2]? = some x.1 := by simpa using hxi
      exact (List.getElem?_eq_some_iff.mp this).1
    have hget : P.getD x.2 default = x.1 := by
      rw [List.getD_eq_getElem?_getD, show P[x.2]? = some x.1 by simpa using hxi]; rfl
    have hfs := hfsAll x hxMem
    cases hk : x.1.k with
    | fs st g =>
      rw [hk] at hxEq hfs
      simp only [Option.some.injEq] at hxEq
      subst hxEq
      have heB := eLane6_bound4 h0len h2 hmod hws hfs.1 hiLt
      have haB := ansLane6_bound4 h0len h2 hmod hws (by omega : st < P.length)
      have hcap := (htail x.2 hfs.1 hiLt).2
      rw [hget] at hcap
      simp only [List.length_replicate] at heB haB
      have hqc : queryCap < 2 ^ 64 := by unfold queryCap; decide
      dsimp only; omega
    | seed =>
      rw [hk] at hxEq
      simp only [Option.some.injEq] at hxEq
      subst hxEq
      have hi1 : 1 ≤ x.2 := by
        by_contra h0'
        have hx0 : x.2 = 0 := by omega
        rw [hx0, h0] at hget
        rw [← hget] at hk
        simp at hk
      have heB := eLane6_bound4 h0len h2 hmod hws hi1 hiLt
      have haB := ansLane6_bound4 h0len h2 hmod hws (by omega : 0 < P.length)
      have hcap := (htail x.2 hi1 hiLt).2
      rw [hget] at hcap
      simp only [List.length_replicate] at heB haB
      have hqc : queryCap < 2 ^ 64 := by unfold queryCap; decide
      dsimp only; omega
    | q0 | leaf | node _ _ _ _ _ => rw [hk] at hxEq; cases hxEq
  · rw [List.mem_map] at hpad
    obtain ⟨k, hk, rfl⟩ := hpad
    have hkLt := List.mem_range.mp hk
    have hpl := padLane_lt64 (hashedLen6 P) (hashedLen6 P / 8 + k)
    dsimp only; omega

/-- Fast O(N) static plan/opening checks for BOTH `Leaf4` (`planLeaf4_t8`) and `Pure4` (`planPure4_t7`)
(ZERO `qltEntries6F` forcing and ZERO `eLane6` calls inside `decide +kernel`!). -/
theorem plans4_static_facts :
    nonFsCovered4B planLeaf4_t8 opensLeaf4_t8 = true ∧
    nonFsCovered4B planPure4_t7 opensPure4_t7 = true ∧
    openSliceLens4B planLeaf4_t8 opensLeaf4_t8 = true ∧
    openSliceLens4B planPure4_t7 opensPure4_t7 = true ∧
    opensLeaf4_t8.all (fun o => decide (1 ≤ o.i0 ∧ 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧
      o.row % 8 = 0 ∧ o.row < 2 ^ 64 ∧ o.per * o.h ≤ 128 ∧ 0 < o.per ∧
      o.i0 + o.t * (1 + o.path4) ≤ planLeaf4_t8.length ∧ o.ce ≤ planLeaf4_t8.length)) = true ∧
    opensPure4_t7.all (fun o => decide (1 ≤ o.i0 ∧ 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧
      o.row % 8 = 0 ∧ o.row < 2 ^ 64 ∧ o.per * o.h ≤ 128 ∧ 0 < o.per ∧
      o.i0 + o.t * (1 + o.path4) ≤ planPure4_t7.length ∧ o.ce ≤ planPure4_t7.length)) = true ∧
    (List.range opensLeaf4_t8.length).all (fun k =>
      let o := opensLeaf4_t8.getD k default
      decide (o.pd0 + nDraws4 opensLeaf4_t8 k ≤ planLeaf4_t8.length)) = true ∧
    (List.range opensPure4_t7.length).all (fun k =>
      let o := opensPure4_t7.getD k default
      decide (o.pd0 + nDraws4 opensPure4_t7 k ≤ planPure4_t7.length)) = true ∧
    planLeaf4_t8.all (fun e => match e.k with | .fs _ g => decide (g ≤ 64) | _ => true) = true ∧
    planPure4_t7.all (fun e => match e.k with | .fs _ g => decide (g ≤ 64) | _ => true) = true ∧
    nBlkLeaf4_t8 = 1590 ∧
    nBlkPure4_t7 = 1163 := by
  decide +kernel

private theorem nBlk_eq4 (n : ℕ) : Lvm.QLink.nBlk n = Lvm.KSponge.nBlk n := rfl

theorem qOk4_leaf4 : QOk4 planLeaf4_t8 opensLeaf4_t8 lay6Leaf4 := by
  obtain ⟨_, hH, hN, hQ, hP, _, _, _, _, _⟩ := plans4_verified
  refine qOk4_of_plan4OkB hP rfl hQ (by rw [hH]; norm_num)
    (by rw [nBlk_eq4, hN]; norm_num) fun o ho => ?_
  have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.1 o ho
  simp only [decide_eq_true_eq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem qOk4_pure4 : QOk4 planPure4_t7 opensPure4_t7 lay6Pure4 := by
  obtain ⟨_, _, _, _, _, _, hH, hN, hQ, hP⟩ := plans4_verified
  refine qOk4_of_plan4OkB hP rfl hQ (by rw [hH]; norm_num)
    (by rw [nBlk_eq4, hN]; norm_num) fun o ho => ?_
  have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.2.1 o ho
  simp only [decide_eq_true_eq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Algebraic `eLane6` formula inside any opening `o ∈ os` verified by `openSliceLens4B`. -/
theorem eLane6_open_pos {P : List PE6} {os : List Open4Q}
    (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0)
    (hslice : openSliceLens4B P os = true) {o : Open4Q} (ho : o ∈ os) (hi0 : 1 ≤ o.i0)
    (hoBound : o.i0 + o.t * (1 + o.path4) ≤ P.length) :
    (∀ j ≤ o.t, eLane6 P (o.i0 + j * (1 + o.path4)) = eLane6 P o.i0 + posStride4 o * j) ∧
    (∀ j < o.t, ∀ lvl ≤ o.path4,
      eLane6 P (o.i0 + j * (1 + o.path4) + 1 + lvl) =
        eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * lvl) := by
  have hso := List.all_eq_true.mp hslice o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hso
  obtain ⟨hlenS, hallS⟩ := hso
  have hlenAt : ∀ d < o.t * (1 + o.path4),
      (P.getD (o.i0 + d) default).len = if d % (1 + o.path4) = 0 then o.row else nodePayloadBytes4W := by
    intro d hd
    have hmem : (((P.drop o.i0).take (o.t * (1 + o.path4)))[d]'(by rw [hlenS]; exact hd), d) ∈
        ((P.drop o.i0).take (o.t * (1 + o.path4))).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem (by rw [hlenS]; exact hd))
    have hc := hallS _ hmem
    have hget : ((P.drop o.i0).take (o.t * (1 + o.path4)))[d]'(by rw [hlenS]; exact hd) =
        P.getD (o.i0 + d) default := by
      rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]; rfl
    rw [hget] at hc
    by_cases hm0 : d % (1 + o.path4) = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hc ⊢; exact hc
    · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
      rw [ite_eq_right hm0]; exact hc
  have hstepNode : ∀ j < o.t, ∀ lvl ≤ o.path4,
      eLane6 P (o.i0 + j * (1 + o.path4) + 1 + lvl) =
        eLane6 P (o.i0 + j * (1 + o.path4)) + (5 + o.row / 8) + nodeStride4 * lvl := by
    intro j hj lvl
    induction lvl with
    | zero =>
      intro _
      have hd : j * (1 + o.path4) < o.t * (1 + o.path4) := Nat.mul_lt_mul_of_pos_right hj (by omega)
      have hst := eLane6_step4 h0 h2 hmod (i := o.i0 + j * (1 + o.path4)) (by omega) (by omega)
      have hlen0 := hlenAt (j * (1 + o.path4)) hd
      rw [Nat.mul_mod_left, ite_eq_left rfl] at hlen0
      rw [Nat.add_zero, hst, hlen0]; unfold nodeStride4; omega
    | succ lvl ih =>
      intro hlvl
      have hih := ih (by omega)
      have hd : j * (1 + o.path4) + 1 + lvl < o.t * (1 + o.path4) := by
        have : j * (1 + o.path4) + (1 + o.path4) ≤ o.t * (1 + o.path4) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        omega
      have hst := eLane6_step4 h0 h2 hmod (i := o.i0 + j * (1 + o.path4) + 1 + lvl) (by omega) (by omega)
      have hlenL := hlenAt (j * (1 + o.path4) + 1 + lvl) hd
      have hne : (j * (1 + o.path4) + 1 + lvl) % (1 + o.path4) ≠ 0 := by
        rw [Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hne] at hlenL
      rw [show o.i0 + j * (1 + o.path4) + 1 + (lvl + 1) = (o.i0 + j * (1 + o.path4) + 1 + lvl) + 1 by omega,
        hst, show o.i0 + j * (1 + o.path4) + 1 + lvl = o.i0 + (j * (1 + o.path4) + 1 + lvl) by omega,
        hlenL, show o.i0 + (j * (1 + o.path4) + 1 + lvl) = o.i0 + j * (1 + o.path4) + 1 + lvl by omega, hih]
      unfold nodeStride4 nodePayloadBytes4W; omega
  have hpos : ∀ j ≤ o.t, eLane6 P (o.i0 + j * (1 + o.path4)) = eLane6 P o.i0 + posStride4 o * j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hih := ih (by omega)
      have hn := hstepNode j (by omega) o.path4 le_rfl
      rw [show o.i0 + (j + 1) * (1 + o.path4) = o.i0 + j * (1 + o.path4) + 1 + o.path4 by ring, hn, hih]
      unfold posStride4; ring
  exact ⟨hpos, fun j hj lvl hlvl => by rw [hstepNode j hj lvl hlvl, hpos j (by omega)]⟩

/-- Every entry `0 < i < P.length` of a covered 4-ary plan has `lw ws (eLane6 P i) = (P.getD i default).len`. -/
theorem lane_len_of_laneLink4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (h0 : (P.getD 0 default).len = 7) (h2 : 2 ≤ P.length)
    (hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0)
    (hcov : nonFsCovered4B P os = true) (hslice : openSliceLens4B P os = true)
    (hi0 : ∀ o ∈ os, 1 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ P.length)
    (hL : LaneLink4 P os ws) {i : ℕ} (hi : 0 < i) (hiLt : i < P.length) :
    Lvm.QLink.lw ws (eLane6 P i) = (P.getD i default).len := by
  have hmem : (P[i], i) ∈ P.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hiLt)
  have hc := List.all_eq_true.mp hcov _ hmem
  have hget : P[i] = P.getD i default := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]; rfl
  rw [hget] at hc
  simp only [beq_false_of_ne (Nat.ne_of_gt hi), Bool.false_eq_true, ↓reduceIte] at hc
  cases hk : (P.getD i default).k with
  | fs st g => exact (hL.fsLen i hiLt st g hk).1
  | q0 | seed | leaf | node _ _ _ _ _ =>
    rw [hk] at hc
    obtain ⟨o, ho, hoc⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hoc
    obtain ⟨⟨hle1, hlt2⟩, hlenC⟩ := hoc
    obtain ⟨hPos, hNode⟩ := eLane6_open_pos h0 h2 hmod hslice ho (hi0 o ho).1 (hi0 o ho).2
    set d := i - o.i0
    set j := d / (1 + o.path4)
    set r := d % (1 + o.path4)
    have hjLt : j < o.t := by
      have : d < o.t * (1 + o.path4) := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this
    have hiEq : i = o.i0 + j * (1 + o.path4) + r := by
      have hdm : (1 + o.path4) * j + r = d := Nat.div_add_mod d (1 + o.path4)
      have hmc : j * (1 + o.path4) = (1 + o.path4) * j := Nat.mul_comm _ _
      omega
    have hlenC' : (if r == 0 then (P.getD i default).len == o.row else (P.getD i default).len == nodePayloadBytes4W) = true := hlenC
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hlenC'
      rw [hlenC', hiEq, hr0, Nat.add_zero, hPos j (by omega)]
      exact hL.openLeafLen o ho j hjLt
    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hlenC'
      have hlvl : r - 1 < o.path4 := by have : r < 1 + o.path4 := Nat.mod_lt d (by omega); omega
      rw [hlenC', show i = o.i0 + j * (1 + o.path4) + 1 + (r - 1) by omega, hNode j hjLt (r - 1) (by omega)]
      exact (hL.openNode4 o ho j hjLt (r - 1) hlvl).1

/-- **Stream-to-trace identity for 4-ary plans**: `(wordsBytes ws).take (hashedLen6 P) = tagTrace :: traceBytes (decode6 P ws)`. -/
theorem stream_of_laneLink4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hcov : nonFsCovered4B P os = true)
    (hslice : openSliceLens4B P os = true) (hi0 : ∀ o ∈ os, 1 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ P.length)
    (hL : LaneLink4 P os ws) :
    (wordsBytes ws).take (hashedLen6 P) = tagTrace :: traceBytes (decode6 P ws) := by
  obtain ⟨h2, h0, htail, _⟩ := plan4OkB_facts hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 := fun i h1 hi => (htail i h1 hi).1
  have hlen : hashedLen6 P ≤ (wordsBytes ws).length := by rw [wordsBytes_length]; exact hL.size
  have hge48 : 48 ≤ hashedLen6 P := by
    have hb1 : bOff6 P 1 = 48 := by simp [bOff6, lens6, slen1 h0len h2]
    have hle := bOff6_mono4 P (a := 1) (b := P.length) (by omega)
    have htot : bOff6 P P.length = hashedLen6 P := bOff6_end4 P
    omega
  have htake16 : (wordsBytes ws).take 16 = enc64 lane0C ++ enc64 lane1C6 := by
    have h2w : 2 ≤ ws.length := by have := hL.size; omega
    have e : ws.take 2 = [ws.getD 0 0, ws.getD 1 0] := by
      rcases ws with _ | ⟨a, _ | ⟨b, ws⟩⟩ <;> simp_all
    rw [show (16 : ℕ) = 8 * 2 from rfl, wordsBytes_take, e, ← hL.c0, ← hL.c1]; rfl
  have hbyte0 : (wordsBytes ws).head? = some tagTrace := by
    have h := congrArg List.head? htake16
    rw [first16_6, List.head?_take] at h
    simpa [tagTrace] using h
  have hw : WfAt (wordsBytes ws) 1 (lens6 P) := by
    refine wfAt_of _ _ _ fun i hi => ?_
    rw [lens6_length] at hi
    rw [lens6_getD]
    by_cases hi0' : i = 0
    · subst hi0'
      rw [h0len]
      simp only [slenS, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      rw [drop_take_of_take (m := 16) (by omega), htake16, first16_6]; decide
    · have e := (bOff6_mod8 h0len h2 hmod i (by omega) (by omega)).2
      simp only [bOff6] at e
      rw [← e, show (8 : ℕ) = 8 * 1 from rfl, wordsBytes_slice]
      have hb := lane_len_of_laneLink4 h0len h2 hmod hcov hslice hi0 hL (by omega) hi
      have hle : eLane6 P i < ws.length := by
        have := eLane6_bound4 h0len h2 hmod hL.size (by omega) hi; omega
      rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hle, Option.toList_some]
      show wordBytes _ ++ [] = _
      rw [List.append_nil, wordBytes, ← hb, Lvm.QLink.lw, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hle, Option.getD_some]
  have ht := take_readEntries (wordsBytes ws) (lens6 P) 1 hw (by rw [← hashedLen6_eq]; exact hlen)
  rw [hashedLen6_eq, List.take_add, List.take_one, hbyte0, Option.toList_some, ht]
  rfl

/-- **Trace-digest extraction for BOTH children (`copy ∈ {0, 1}`)** from `SGoodInner4_half_digest` + `LaneLink4` + `PadOkB`! -/
theorem traceDigest_of_sGood4 {P : List PE6} {os : List Open4Q} {M : Mem}
    {q : Stack} {copy : ℕ} {isB2S isB2K : Bool}
    (hcopy : copy = 0 ∨ copy = 1)
    (hS : SGoodInner4 isB2S q)
    (hplan : plan4OkB P os = true) (hcov : nonFsCovered4B P os = true)
    (hslice : openSliceLens4B P os = true) (hi0 : ∀ o ∈ os, 1 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ P.length)
    (hL : LaneLink4 P os (wsOf M)) (hPad : PadOkB (wordsBytes (wsOf M)) (hashedLen6 P))
    (hB : Lvm.KSponge.nBlk (hashedLen6 P) = if copy = 0 then B0Of isB2S else 1590)
    (hBK : Lvm.KSponge.nBlk (hashedLen6 P) = if copy = 0 then (if isB2K then 1163 else 1590) else 1590)
    (hstream : ∀ j < 2 ^ 15, M.k (sbC + j) = FK.ofBF64 (q (2 ^ 15 * (10 + copy) + j)))
    (hmd : ∀ l < 4, M.k (sigI4.md + l) =
      FK.ofBF64 (yOf4 q l (if copy = 0 then (if isB2K then 1162 else 1589) else 2048 + 1589))) :
    digAt M.k sigI4.md = traceDigest (decode6 P (wsOf M)) := by
  have hcopyLt : copy < 2 := by rcases hcopy with rfl | rfl <;> decide
  have hBle : Lvm.KSponge.nBlk (hashedLen6 P) ≤ 1590 := by
    rw [hB]; split_ifs
    · cases isB2S <;> decide
    · exact le_rfl
  have hrowByte : ∀ x < 1590, ∀ b < 136,
      rowByte4 (mOf4 q copy x) b = (wordsBytes (wsOf M)).getD (136 * x + b) 0 := by
    intro x hx b hb
    have hj : 17 * x + b / 8 < 2 ^ 15 := by omega
    have hbyte := byte_of_lane (wsOf M) (17 * x + b / 8) (b % 8) (Nat.mod_lt b (by decide))
    rw [show 8 * (17 * x + b / 8) + b % 8 = 136 * x + b by omega] at hbyte
    rw [hbyte]
    have hlane : lw (wsOf M) (17 * x + b / 8) = (K.lane (mOf4 q copy x (b / 8))).toNat := by
      have h1 : laneK (wsOf M) (17 * x + b / 8) = M.k (sbC + (17 * x + b / 8)) := laneK_wsOf M (by omega)
      have h2 := hstream (17 * x + b / 8) hj
      rw [h2] at h1
      have h3 := congrArg (fun u : FK => u.val.toNat) h1
      simpa only [laneK_val, mOf4, FK.ofBF64, K.lane, Nat.add_comm] using h3
    rw [hlane, rowByte4]
    have hsh : (K.lane (mOf4 q copy x (b / 8)) >>> (8 * (b % 8)).toUInt64).toUInt8.toNat =
        (K.lane (mOf4 q copy x (b / 8))).toNat / 256 ^ (b % 8) % 256 := by
      rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hmod : (8 * (b % 8)).toUInt64.toNat % 64 = 8 * (b % 8) := by
        have : b % 8 < 8 := Nat.mod_lt b (by decide)
        interval_cases (b % 8) <;> decide
      rw [hmod, show (2 : ℕ) ^ (8 * (b % 8)) = 256 ^ (b % 8) by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]]
    apply UInt8.toNat_inj.mp
    rw [hsh]; simp [Nat.toUInt8]
  have hpadK : Lvm.KSponge.PadOk (fun i => rowByte4 (mOf4 q copy i)) (hashedLen6 P) := by
    intro p hp1 hp2
    have hr : RecursionFast.Keccak.rate = 136 := rfl
    rw [hr] at hp2
    have hpi : p / 136 < 1590 := by omega
    have hpm : p % 136 < 136 := Nat.mod_lt p (by decide)
    dsimp only
    rw [hr, hrowByte (p / 136) hpi (p % 136) hpm, show 136 * (p / 136) + p % 136 = p by omega]
    exact hPad p hp1 (by rw [show 136 = RecursionFast.Keccak.rate from rfl] at hp2; exact hp2)
  have hdig := SGoodInner4_half_digest hS copy hcopyLt (hashedLen6 P) hB hpadK
  have hrowIdx : 2048 * copy + (Lvm.KSponge.nBlk (hashedLen6 P) - 1) =
      if copy = 0 then (if isB2K then 1162 else 1589) else 2048 + 1589 := by
    rw [hBK]; rcases hcopy with rfl | rfl <;> (try cases isB2K) <;> decide
  have hmdDig : digAt M.k sigI4.md = Lvm.KSponge.stDigest (yState4 q (2048 * copy + (Lvm.KSponge.nBlk (hashedLen6 P) - 1))) := by
    rw [hrowIdx]
    exact Lvm6.QK.W.digAt_of_cells6 (Yt := fun i l => yOf4 q l i) hmd
  have hstreamEq : Lvm.KSponge.streamOf (fun i => rowByte4 (mOf4 q copy i)) (hashedLen6 P) =
      (wordsBytes (wsOf M)).take (hashedLen6 P) := by
    have hlenWs : hashedLen6 P ≤ (wordsBytes (wsOf M)).length := by rw [wordsBytes_length]; exact hL.size
    apply List.ext_getElem (by simp [Lvm.KSponge.streamOf, hlenWs])
    intro p hp1 _
    have hpL : p < hashedLen6 P := by simpa [Lvm.KSponge.streamOf] using hp1
    have hpi : p / 136 < 1590 := by
      have : p / 136 < Lvm.KSponge.nBlk (hashedLen6 P) := by
        unfold Lvm.KSponge.nBlk; have : RecursionFast.Keccak.rate = 136 := rfl; rw [this]; omega
      omega
    simp only [Lvm.KSponge.streamOf, List.getElem_ofFn, List.getElem_take]
    change rowByte4 (mOf4 q copy (p / 136)) (p % 136) = _
    rw [hrowByte (p / 136) hpi (p % 136) (Nat.mod_lt p (by decide)),
      show 136 * (p / 136) + p % 136 = p by omega, List.getD_eq_getElem _ _ (by omega)]
  rw [hmdDig, hdig, hstreamEq, stream_of_laneLink4 hplan hcov hslice hi0 hL]
  rfl

/-- Build `QIn4 P os lay (wsOf M) M` from static layout facts + `BITS` rows + flag = 1. -/
theorem qIn4_of_bits4 {P : List PE6} {os : List Open4Q} {lay : Layout6} {ly : Lay} {z : ℕ → FK}
    (hsb : lay.sb = sbC) (hfg : lay.fg = pbC + 1) (hqt : lay.qt = qtC) (hm : lay.m = 16)
    (hflag : (memOf ly z).k (pbC + 1) = 1)
    (hcst : ly.cst = [(zC, [0]), (qtC, qltData6 P lay)])
    (hper : ∀ o ∈ os, o.per * o.h ≤ 128 ∧ 0 < o.per)
    (hpdBound : ∀ k < os.length, ∀ qIdx < nDraws4 os k,
      ansLane6 P ((os.getD k default).pd0 + qIdx) + 2 ≤ 2 ^ 16)
    (hposBits : ∀ k < os.length, ∀ l < 2, ∀ qIdx < nDraws4 os k,
      ∃ wv : FK, (memOf ly z).k ((posSpec4 P os lay k l).wc qIdx) = wv ∧
        ∀ zz < 64, (memOf ly z).k ((posSpec4 P os lay k l).oc zz qIdx) = ⟨(BOut.bit zz).word wv.val⟩) :
    QIn4 P os lay (wsOf (memOf ly z)) (memOf ly z) := by
  set M := memOf ly z
  refine ⟨by rw [hfg]; exact hflag,
    fun x hx => by rw [hsb, laneK_wsOf M (hm ▸ hx)],
    fun j hj => by rw [hqt]; exact qlt_of_cst_aux hcst z hj,
    fun k hk j hj zz hzz => ?_⟩
  set o := os.getD k default
  have hoMem : o ∈ os := by
    have hoEq : o = os[k] := by
      simp only [o, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [hoEq]; exact List.getElem_mem hk
  obtain ⟨hph128, hperPos⟩ := hper o hoMem
  set qIdx := j / o.per
  set n := j % o.per * o.h + zz
  have hnLt : n < usedBits4 os k := by
    change n < o.per * o.h
    have hrem : j % o.per < o.per := Nat.mod_lt j hperPos
    have hmul : j % o.per * o.h + o.h ≤ o.per * o.h := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right o.h hrem
    omega
  have hn128 : n < 128 := lt_of_lt_of_le hnLt hph128
  have hqLt : qIdx < nDraws4 os k := by
    change qIdx < (o.t + o.per - 1) / o.per
    have hmd : o.per * qIdx ≤ j := Nat.mul_div_le j o.per
    have hj1 : j + 1 ≤ o.t := hj
    have hmul : o.per * (qIdx + 1) ≤ o.t + o.per - 1 := by
      have : o.per * (qIdx + 1) = o.per * qIdx + o.per := Nat.mul_succ _ _
      omega
    have h1 := Nat.div_le_div_right (c := o.per) hmul
    rwa [Nat.mul_div_right _ hperPos] at h1
  have hl2 : n / 64 < 2 := by omega
  have hzz64 : n % 64 < 64 := Nat.mod_lt n (by decide)
  obtain ⟨wv, hwc, hoc⟩ := hposBits k hk (n / 64) hl2 qIdx hqLt
  have hbitCell := hoc (n % 64) hzz64
  have hposEq : (posSpec4 P os lay k (n / 64)).oc (n % 64) qIdx = bitBase4 os lay k + o.h * j + zz := by
    simp only [posSpec4, posOut4, show 64 * (n / 64) + n % 64 = n by omega]
    have hdivN : n / o.h = j % o.per := by
      have hhPos : 0 < o.h := by omega
      rw [show n = zz + o.h * (j % o.per) by ring, Nat.add_mul_div_left _ _ hhPos, Nat.div_eq_of_lt hzz, zero_add]
    have hmodN : n % o.h = zz := by
      rw [show n = zz + o.h * (j % o.per) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzz]
    have hjRec : qIdx * o.per + j % o.per = j := by
      have hdm : o.per * qIdx + j % o.per = j := Nat.div_add_mod j o.per
      have hmc : qIdx * o.per = o.per * qIdx := Nat.mul_comm _ _
      omega
    rw [hdivN, hmodN, hjRec, ite_eq_left ⟨hnLt, hj⟩]
  rw [hposEq] at hbitCell
  change M.k (bitBase4 os lay k + o.h * j + zz) = _
  rw [hbitCell]
  have hbound : ansLane6 P (o.pd0 + qIdx) + n / 64 < 2 ^ 16 := by
    have hpd := hpdBound k hk qIdx hqLt
    change ansLane6 P (o.pd0 + qIdx) + 2 ≤ 2 ^ 16 at hpd
    omega
  have hwcEq : M.k (sbC + (ansLane6 P (o.pd0 + qIdx) + n / 64)) = wv := by
    change M.k (sbC + ansLane6 P (o.pd0 + qIdx) + n / 64) = wv at hwc
    rwa [← Nat.add_assoc]
  have hlw : Lvm.QLink.lw (wsOf M) (ansLane6 P (o.pd0 + qIdx) + n / 64) = wv.val.toNat := by
    rw [← laneK_val, laneK_wsOf M hbound, hwcEq]
  unfold ansBit6
  rw [hlw]
  change FK.mk ((BOut.bit (n % 64)).word wv.val) = if wv.val.toNat.testBit (n % 64) then 1 else 0
  have hwb := Lvm.QSig.SigH.w64_bit wv.val hzz64
  change w64 ((BOut.bit (n % 64)).word wv.val) = _
  rw [hwb, Lvm.QSig.SigH.ubit_testBit]

/-- Extract `PowLanes6 P (wsOf (memOf ly z))` from `powAnsOf P` auxiliary blocks + `ARowHolds`. -/
theorem powLanes4_of_rows {P : List PE6} {os : List Open4Q} {ly : Lay} {z : ℕ → FK}
    (hplan : plan4OkB P os = true)
    (hg64 : P.all (fun e => match e.k with | .fs _ g => decide (g ≤ 64) | _ => true) = true)
    (hpow : ∀ a ∈ powAnsOf P, ∃ bw, powBlk a.2 bw a.1 ∈ ly.aux)
    (hrow : ∀ b ∈ ly.aux, ∀ r ∈ b.rows, ARowHolds ly z 0 r)
    (hsz : hashedLen6 P ≤ 8 * (wsOf (memOf ly z)).length) :
    PowLanes6 P (wsOf (memOf ly z)) := by
  obtain ⟨h2, h0, htail, _⟩ := plan4OkB_facts hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 := fun i h1 hi => (htail i h1 hi).1
  intro i hi st g hk
  by_cases hg0 : g = 0
  · subst hg0; exact ((wsOf (memOf ly z)).getD _ 0).isLt
  have hgLe : g ≤ 64 := by
    have hm : P.getD i default ∈ P := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have h1 := List.all_eq_true.mp hg64 _ hm
    rw [hk] at h1; exact of_decide_eq_true h1
  have hmem : (sbC + ansLane6 P i, g) ∈ powAnsOf P := by
    unfold powAnsOf
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    have hpa : P.toArray.getD i default = P.getD i default := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
    rw [hpa, hk]
    simp only [if_pos (Nat.one_le_iff_ne_zero.mpr hg0), Lvm6.Q.ansLaneF_eq]
  obtain ⟨bw, hb⟩ := hpow _ hmem
  have h1 := powRange_sem ly z 0 g hgLe (fun j => .word (bw + j) 0)
    (.cell ⟨.K, sbC + ansLane6 P i + 2, []⟩) (fun j => ⟨bw + j, 0, rfl⟩) rfl (hrow _ hb)
  have hk2 : Lvm.kToNat ((memOf ly z).k (sbC + (ansLane6 P i + 2))) < 2 ^ (64 - g) := by
    have h1' : Lvm.kToNat ((memOf ly z).k (sbC + ansLane6 P i + 2)) < 2 ^ (64 - g) := h1
    rwa [← Nat.add_assoc]
  set M := memOf ly z
  have hb4 : ansLane6 P i + 4 ≤ (wsOf M).length := ansLane6_bound4 h0len h2 hmod hsz hi
  have hlen : (wsOf M).length = 2 ^ 16 := wsOf_length M
  have hlk : laneK (wsOf M) (ansLane6 P i + 2) = M.k (sbC + (ansLane6 P i + 2)) :=
    laneK_wsOf M (by omega)
  have heq : Lvm.QLink.lw (wsOf M) (ansLane6 P i + 2) = Lvm.kToNat (laneK (wsOf M) (ansLane6 P i + 2)) := by
    simp [Lvm.QLink.lw, laneK, Lvm.kToNat]
  rw [heq, hlk]
  exact hk2

/-- Generic `BITS` output extraction from `StaticOk*.bits` + `blkRows_of_wiringRelE`. -/
theorem bitsOuts4 {ly : Lay} {z : ℕ → FK} {specs : List BSpec}
    (hbits : ∀ S ∈ specs, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ ly.aux ∧ outBlk6 S w x ∈ ly.aux)
    (hrow : ∀ b ∈ ly.aux, ∀ r ∈ b.rows, ARowHolds ly z 0 r) :
    ∀ S ∈ specs, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf ly z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf ly z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  intro S hS x hx
  obtain ⟨w, hb, ho⟩ := hbits S hS x hx
  exact rowBlk6_sound ly z S w x (hrow _ hb) (hrow _ ho)

/-- Extract `posSpecs4` bit outputs from `bitsOuts4`. -/
theorem posBits_of_outs4 {P : List PE6} {os : List Open4Q} {lay : Layout6} {ly : Lay} {z : ℕ → FK}
    {specs : List BSpec} (hsub : ∀ S ∈ posSpecs4 P os lay, S ∈ specs)
    (houts : ∀ S ∈ specs, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf ly z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf ly z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩) :
    ∀ k < os.length, ∀ l < 2, ∀ qIdx < nDraws4 os k,
      ∃ wv : FK, (memOf ly z).k ((posSpec4 P os lay k l).wc qIdx) = wv ∧
        ∀ zz < 64, (memOf ly z).k ((posSpec4 P os lay k l).oc zz qIdx) = ⟨(BOut.bit zz).word wv.val⟩ := by
  intro k hk l hl qIdx hqIdx
  have hmem : posSpec4 P os lay k l ∈ specs := hsub _ (by
    unfold posSpecs4
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp)
  obtain ⟨wv, h1, h2⟩ := houts _ hmem qIdx hqIdx
  refine ⟨wv, h1 rfl, fun zz hzz => ?_⟩
  have hout : (posSpec4 P os lay k l).out zz = .bit zz := Lvm.SigBits.getD_bit hzz
  have h3 := h2 zz (by simp [posSpec4, hzz]) (by rw [hout]; exact hzz)
  rwa [hout] at h3

/-! ### 2b. `qsigPure4` Full Soundness (`SigOk` + `nodeStmt` + `ChildHdr4`) & `childHdr4_leaf4` -/

private theorem gXeqW_spec {c : Ctx} {M : Mem} {q : Ptr} {I : SigIn} {x0 : ℕ}
    (h : Ok c M (gXeqW I x0) q) (hg : M.k I.flag = 1) :
    ∀ j < 7599, M.k (x0 + j) = M.k (I.xs + j) := by
  obtain ⟨h, hA⟩ := h
  simp only [gXeqW, hold_bind, assert_bind] at h hA
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := hA
  have e0 := Lvm.QSig.xeq_loop h0 a0 hg
  have e1 := Lvm.QSig.xeq_loop h1 a1 hg
  have e2 := Lvm.QSig.xeq_loop h2 a2 hg
  have e3 := Lvm.QSig.xeq_loop h3 a3 hg
  have e4 := Lvm.QSig.xeq_loop h4 a4 hg
  have e5 := Lvm.QSig.xeq_loop h5 a5 hg
  have e6 := Lvm.QSig.xeq_loop h6 a6 hg
  have e7 := Lvm.QSig.xeq_loop h7 a7 hg
  have e8 := Lvm.QSig.xeq_loop h8 a8 hg
  have e9 := Lvm.QSig.xeq_loop h9 a9 hg
  intro j hj
  have key : ∀ off d, (∀ i < 2 ^ d, M.k (x0 + off + i) = M.k (I.xs + off + i)) →
      off ≤ j → j < off + 2 ^ d → M.k (x0 + j) = M.k (I.xs + j) := fun off d e h1 h2 => by
    have := e (j - off) (by omega)
    rwa [show x0 + off + (j - off) = x0 + j by omega,
      show I.xs + off + (j - off) = I.xs + j by omega] at this
  by_cases k0 : j < 4096
  · exact key 0 12 e0 (by omega) (by norm_num; omega)
  by_cases k1 : j < 6144
  · exact key 4096 11 e1 (by omega) (by norm_num; omega)
  by_cases k2 : j < 7168
  · exact key 6144 10 e2 (by omega) (by norm_num; omega)
  by_cases k3 : j < 7424
  · exact key 7168 8 e3 (by omega) (by norm_num; omega)
  by_cases k4 : j < 7552
  · exact key 7424 7 e4 (by omega) (by norm_num; omega)
  by_cases k5 : j < 7584
  · exact key 7552 5 e5 (by omega) (by norm_num; omega)
  by_cases k6 : j < 7592
  · exact key 7584 3 e6 (by omega) (by norm_num; omega)
  by_cases k7 : j < 7596
  · exact key 7592 2 e7 (by omega) (by norm_num; omega)
  by_cases k8 : j < 7598
  · exact key 7596 1 e8 (by omega) (by norm_num; omega)
  · exact key 7598 0 e9 (by omega) (by norm_num; omega)

private theorem gMsgW_parts {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} {Zn Tb : ℕ}
    (h : Ok c M (gMsgW I Zn Tb) p) :
    let m := (gMsgW I Zn Tb p).1
    (∃ q, Ok c M (loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24)) q ∧
      (loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) q).1 = m.xm) ∧
    (∀ u < 5, ∃ q, Ok c M (loop [] (stepsTpl I Zn (oA Zn)
      (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
      (I.bx + 24 * (128 + u)) 0)) q ∧
      (loop [] (stepsTpl I Zn (oA Zn)
        (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
        (I.bx + 24 * (128 + u)) 0) q).1 = m.xc.getD u dLoop) ∧
    (∃ q, Ok c M (loop [] (leafA I)) q ∧ (loop [] (leafA I) q).1 = m.la) ∧
    (∃ q, Ok c M (loop [9] (leafB I)) q ∧ (loop [9] (leafB I) q).1 = m.lb) ∧
    (∃ q, Ok c M (loop [] (leafC I Zn)) q ∧ (loop [] (leafC I Zn) q).1 = m.lc) ∧
    (∃ q, Ok c M (loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)) q ∧
      (loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16) q).1 = m.xp) := by
  unfold gMsgW at h ⊢
  intro m
  obtain ⟨o1, h, e1⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨o2, h, e2⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨o3, h, e3⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨o4, h, e4⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨o5, h, e5⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨o6, -, e6⟩ := Lvm.QSig.ok_bind' h
  have hE := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))
  refine ⟨⟨_, o1, (congrArg MsgOut.xm hE).symm⟩, fun u hu => ?_,
    ⟨_, o3, (congrArg MsgOut.la hE).symm⟩, ⟨_, o4, (congrArg MsgOut.lb hE).symm⟩,
    ⟨_, o5, (congrArg MsgOut.lc hE).symm⟩, ⟨_, o6, (congrArg MsgOut.xp hE).symm⟩⟩
  obtain ⟨q, hq, eq⟩ := Lvm.QSig.ok_forN_get o2 u hu
  exact ⟨q, hq, eq.symm.trans (congrArg (fun x => x.xc.getD u dLoop) hE).symm⟩

private theorem gMsgW_xcell {I : SigIn} {Zn Tb : ℕ} {q : Ptr} {o : SigOut}
    (ho : o.msg = (gMsgW I Zn Tb q).1) {r l : ℕ} (hr : r < 447) (hl : l < 17) :
    xcell o r l = q.k + 17 * r + l := by
  have hm := Lvm.QSig.gMsg_xcell (I := I) (Zn := Zn) (Tb := Tb) (q := q)
    (o := { o with msg := (gMsg I Zn Tb q).1 }) rfl (by omega : r < 449) hl
  have hSame : ∀ x : ℕ, x < 447 → xcell o x l = xcell { o with msg := (gMsg I Zn Tb q).1 } x l := by
    intro x hx
    have hxm : o.msg.xm = (gMsg I Zn Tb q).1.xm := by rw [ho]; simp [gMsgW, gMsg, out_bind_eq, pure_apply_eq]
    have hxc : o.msg.xc = (gMsg I Zn Tb q).1.xc := by rw [ho]; simp [gMsgW, gMsg, out_bind_eq, pure_apply_eq]
    have hla : o.msg.la = (gMsg I Zn Tb q).1.la := by rw [ho]; simp [gMsgW, gMsg, out_bind_eq, pure_apply_eq]
    have hlb : o.msg.lb = (gMsg I Zn Tb q).1.lb := by rw [ho]; simp [gMsgW, gMsg, out_bind_eq, pure_apply_eq]
    have hlc : o.msg.lc = (gMsg I Zn Tb q).1.lc := by rw [ho]; simp [gMsgW, gMsg, out_bind_eq, pure_apply_eq]
    have hxp : o.msg.xp = (gMsg I Zn Tb q).1.xp := by rw [ho]; simp [gMsgW, gMsg, out_bind_eq, pure_apply_eq]
    unfold xcell leafLane
    split_ifs <;> first
      | (rw [hxm]) | (rw [hxc]) | (rw [hla]) | (rw [hlb]) | (rw [hlc]) | (rw [hxp])
  rw [hSame r hr]
  exact hm

private theorem ok_bind_step {α β : Type} {c : Ctx} {M : Mem} {m : BM α} {f : α → BM β} {p : Ptr}
    (h : Ok c M (m >>= f) p) :
    ∃ (a : α) (q : Ptr), Ok c M m p ∧ (m p).1 = a ∧ Ok c M (f a) q ∧ ((m >>= f) p).1 = (f a q).1 := by
  obtain ⟨h1, h2, e⟩ := Lvm.QSig.ok_bind' h
  exact ⟨(m p).1, p.adv (m p).2, h1, rfl, h2, e⟩

private theorem ok_getPtr_step {β : Type} {c : Ctx} {M : Mem} {f : Ptr → BM β} {p : Ptr}
    (h : Ok c M (getPtr >>= f) p) :
    Ok c M (f p) p ∧ ((getPtr >>= f) p).1 = (f p p).1 := by
  obtain ⟨-, h2, e⟩ := Lvm.QSig.ok_bind' h
  simpa only [getPtr_apply_eq, Ptr.adv_nil] using And.intro h2 e

private theorem ok_forN_mem {α : Type} {c : Ctx} {M : Mem} {n : ℕ} {f : ℕ → BM α} {p : Ptr}
    (h : Ok c M (forN n f) p) : ∀ u < n, ∃ q, Ok c M (f u) q := by
  have go : ∀ (xs : List (BM α)) (p : Ptr), Ok c M (seqAll xs) p → ∀ m ∈ xs, ∃ q, Ok c M m q := by
    intro xs
    induction xs with
    | nil => intro _ _ _ hm; cases hm
    | cons x xs ih =>
      intro p h m hm
      obtain ⟨_, p1, hx, _, hxs, _⟩ := ok_bind_step h
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨p, hx⟩
      · obtain ⟨_, _, hxs', _, _, _⟩ := ok_bind_step hxs
        exact ih p1 hxs' m hm'
  intro u hu
  exact go ((List.range n).map f) p h (f u) (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)

/-- Unpack `qsigW` into independent existential `Ptr` witnesses so downstream proofs avoid nested `Ptr.adv` WHNF. -/
theorem qsigW_parts {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn}
    {pre : Cell × Cell × List LoopOut}
    (h : Ok c M (qsigW I pre) p) :
    let o := (qsigW I pre p).1
    (∃ q, Ok c M (loop [7] (chainM I pre.1.n pre.2.1.n)) q ∧ (loop [7] (chainM I pre.1.n pre.2.1.n) q).1 = o.cm) ∧
    (∀ u < 5, ∃ q, Ok c M (loop [] (chainC I pre.1.n pre.2.1.n u)) q ∧
      (loop [] (chainC I pre.1.n pre.2.1.n u) q).1 = o.cc.getD u dLoop) ∧
    (∃ q, Ok c M (gCheck I pre.1 pre.2.1) q) ∧
    (∃ q, Ok c M (loop [4] (pathTpl I)) q ∧ (loop [4] (pathTpl I) q).1 = o.pa) ∧
    (∀ l < 4, ∃ q, Ok c M (assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) (kc I.flag)) q) ∧
    (∃ q, Ok c M (assert0 (kc (I.bi + 17)) (kc I.flag)) q) ∧
    (∃ q, Ok c M (gMsgW I pre.1.n (Tbase pre)) q ∧ (gMsgW I pre.1.n (Tbase pre) q).1 = o.msg ∧ q.k = o.x0) ∧
    (∃ q, Ok c M (gXeqW I o.x0) q) := by
  unfold qsigW at h ⊢
  obtain ⟨cm, p1, hcm, ecm, h, o1⟩ := ok_bind_step h
  obtain ⟨cc, p2, hcc, ecc, h, o2⟩ := ok_bind_step h
  obtain ⟨ck, p3, hck, _, h, o3⟩ := ok_bind_step h
  obtain ⟨pa, p4, hpa, epa, h, o4⟩ := ok_bind_step h
  obtain ⟨_, p5, hvk, _, h, o5⟩ := ok_bind_step h
  obtain ⟨_, p6, has, _, h, o6⟩ := ok_bind_step h
  obtain ⟨h, o7⟩ := ok_getPtr_step h
  obtain ⟨msg, p8, hmsg, emsg, h, o8⟩ := ok_bind_step h
  obtain ⟨_, _, hxeq, _, -, o9⟩ := ok_bind_step h
  have hEO : _ = SigOut.mk pre cm cc ck pa msg p6.k :=
    o1.trans (o2.trans (o3.trans (o4.trans (o5.trans (o6.trans (o7.trans (o8.trans (o9.trans rfl))))))))
  refine ⟨⟨p, hcm, ecm.trans (congrArg SigOut.cm hEO).symm⟩,
    fun u hu => ?_,
    ⟨p2, hck⟩,
    ⟨p3, hpa, epa.trans (congrArg SigOut.pa hEO).symm⟩,
    fun l hl => ok_forN_mem hvk l hl,
    ⟨p5, has⟩,
    ⟨p6, hmsg, emsg.trans (congrArg SigOut.msg hEO).symm, (congrArg SigOut.x0 hEO).symm⟩,
    ⟨p8, ?_⟩⟩
  · obtain ⟨q, hq, eq⟩ := Lvm.QSig.ok_forN_get hcc u hu
    exact ⟨q, hq, eq.symm.trans ((congrArg (fun x => x.getD u dLoop) ecc).trans
      (congrArg (fun x => x.cc.getD u dLoop) hEO).symm)⟩
  · have hx := congrArg SigOut.x0 hEO
    rw [hx]
    exact hxeq

/-- **WOTS walk soundness of `qsigW`** using `sigSpecsW` (5 classes) + `SigKSin` (`r < 447`),
without needing `sN` or `header`! -/
theorem qsigW_sigOk {c : Ctx} {M : Mem} {p qPre : Ptr} {I : SigIn}
    (hpre : Ok c M (gPre I) qPre)
    (h : Ok c M (qsigW I (gPre I qPre).1) p)
    (hg : M.k I.flag = 1) (hks : SigKSin I M.k)
    (hbitsW : ∀ S ∈ sigSpecsW I (qsigW I (gPre I qPre).1 p).1 (fun _ => noPl), ∀ x < S.n,
      ∃ wv : FK, (S.rd = true → M.k (S.wc x) = wv) ∧
        ∀ i < S.outs.length, (S.out i).Valid → M.k (S.oc i x) = ⟨(S.out i).word wv.val⟩)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true := by
  have hparts := qsigW_parts h
  have hpreSpec := Lvm.QSig.gPre_spec hpre.1
  clear h hpre
  generalize (gPre I qPre).1 = pre at hparts hpreSpec hbitsW
  generalize (qsigW I pre p).1 = o at hparts hbitsW
  obtain ⟨⟨qcm, hcm, hcmEq⟩, hccEq, ⟨qck, hck⟩, ⟨qpa, hpa, hpaEq⟩, hvkParts, ⟨qas, has⟩,
    ⟨qmsg, hmsg, hmsgEq, hpxVal⟩, ⟨qxeq, hxeq⟩⟩ := hparts
  -- Extract the 5 WOTS `BITS` properties (identical to `sigBits_of_outs` for `idx`, `md`, `cs`, `s24`, `s8W`)
  have o1 : ∀ (B : BSpec), B ∈ sigSpecsW I o (fun _ => noPl) → B.rd = true → ∀ (y j : ℕ),
      y < B.n → j < B.outs.length → ∀ {A Bc : ℕ} {b : BOut},
      B.wc y = A → B.oc j y = Bc → B.out j = b → b.Valid → Out1 M.k A b Bc := by
    intro B hB hrd y j hy hj A Bc b hA hBc hb hv
    obtain ⟨w, h1, h2⟩ := hbitsW B hB y hy
    have := h2 j hj (hb ▸ hv)
    unfold Out1; rw [← hA, ← hBc, this, h1 hrd, hb]
  have tI : SigBits.sIdx I noPl ∈ sigSpecsW I o (fun _ => noPl) := by simp [sigSpecsW]
  have tM : SigBits.sMd I noPl ∈ sigSpecsW I o (fun _ => noPl) := by simp [sigSpecsW]
  have tC : SigBits.sCs I noPl ∈ sigSpecsW I o (fun _ => noPl) := by simp [sigSpecsW]
  have t24 : SigBits.s24 I o noPl ∈ sigSpecsW I o (fun _ => noPl) := by simp [sigSpecsW]
  have t8W : s8W I o noPl ∈ sigSpecsW I o (fun _ => noPl) := by simp [sigSpecsW]
  have hbi0 : Out1 M.k I.sg (.shl 8) I.bi :=
    o1 _ tI rfl 0 0 (by simp [SigBits.sIdx]) (by simp [SigBits.sIdx]) rfl (by simp [SigBits.sIdx]) rfl (by simp [BOut.Valid])
  have hbiBit : ∀ z < 16, Out1 M.k I.sg (.bit z) (I.bi + 1 + z) := fun z hz =>
    o1 _ tI rfl 0 (1 + z) (by simp [SigBits.sIdx]) (by simp [SigBits.sIdx]; omega) rfl
      (by simp [SigBits.sIdx]; omega) (Lvm.SigBits.getD_idx hz) (by show z < 64; omega)
  have hbiTop : Out1 M.k I.sg (.shr 16) (I.bi + 17) :=
    o1 _ tI rfl 0 17 (by simp [SigBits.sIdx]) (by simp [SigBits.sIdx]) rfl (by simp [SigBits.sIdx]) rfl (by simp [BOut.Valid])
  have hmdBit : ∀ r < 256, Out1 M.k (I.md + r / 64) (.bit (r % 64)) (I.bd + r) := fun r hr =>
    o1 _ tM rfl (r / 64) (r % 64) (by simp [SigBits.sMd]; omega) (by simp [SigBits.sMd]; omega) rfl
      (by simp only [SigBits.sMd]; omega) (Lvm.SigBits.getD_bit (Nat.mod_lt _ (by decide))) (Nat.mod_lt _ (by decide))
  have hcsBit : ∃ w : UInt64, ∀ k < 10, M.k (I.bc + k) = ⟨(BOut.bit k).word w⟩ := by
    obtain ⟨w, -, h2⟩ := hbitsW _ tC 0 (by simp [SigBits.sCs])
    exact ⟨w.val, fun k hk => by
      have hb : (SigBits.sCs I noPl).out k = .bit k := Lvm.SigBits.getD_bit hk
      have := h2 k (by simp [SigBits.sCs, hk]) (by rw [hb]; show k < 64; omega)
      rwa [hb] at this⟩
  have hs24 : ∀ i < wotsLen, ∀ s < 3, ∀ l < 4,
      Out1 M.k (xin I o i s l) (.shl 24) (I.bx + 24 * i + 8 * s + 2 * l) ∧
      Out1 M.k (xin I o i s l) (.shr 40) (I.bx + 24 * i + 8 * s + 2 * l + 1) := fun i hi s hs l hl =>
    ⟨o1 _ t24 rfl (4 * (3 * i + s) + l) 0 (by simp only [SigBits.s24]; unfold wotsLen at hi; omega) (by simp [SigBits.s24])
      (by simp only [SigBits.s24]; rw [show (4 * (3 * i + s) + l) / 12 = i by omega,
        show (4 * (3 * i + s) + l) / 4 % 3 = s by omega, show (4 * (3 * i + s) + l) % 4 = l by omega])
      (by simp only [SigBits.s24]; omega) rfl (by simp [BOut.Valid]),
     o1 _ t24 rfl (4 * (3 * i + s) + l) 1 (by simp only [SigBits.s24]; unfold wotsLen at hi; omega) (by simp [SigBits.s24])
      (by simp only [SigBits.s24]; rw [show (4 * (3 * i + s) + l) / 12 = i by omega,
        show (4 * (3 * i + s) + l) / 4 % 3 = s by omega, show (4 * (3 * i + s) + l) % 4 = l by omega])
      (by simp only [SigBits.s24]; omega) rfl (by simp [BOut.Valid])⟩
  have hbe : ∀ i < wotsLen, ∀ l < 4,
      Out1 M.k (endc o i l) (.shl 8) (I.be + 8 * i + 2 * l) ∧
      Out1 M.k (endc o i l) (.shr 56) (I.be + 8 * i + 2 * l + 1) := fun i hi l hl =>
    ⟨o1 _ t8W rfl (4 * i + l) 0 (by simp only [s8W]; unfold wotsLen at hi; omega) (by simp [s8W])
      (by simp only [s8W]; rw [ite_eq_left (by unfold wotsLen at hi; omega),
        show (4 * i + l) / 4 = i by omega, show (4 * i + l) % 4 = l by omega])
      (by simp only [s8W]; rw [ite_eq_left (by unfold wotsLen at hi; omega)]; omega) rfl (by simp [BOut.Valid]),
     o1 _ t8W rfl (4 * i + l) 1 (by simp only [s8W]; unfold wotsLen at hi; omega) (by simp [s8W])
      (by simp only [s8W]; rw [ite_eq_left (by unfold wotsLen at hi; omega),
        show (4 * i + l) / 4 = i by omega, show (4 * i + l) % 4 = l by omega])
      (by simp only [s8W]; rw [ite_eq_left (by unfold wotsLen at hi; omega)]; omega) rfl (by simp [BOut.Valid])⟩
  have hbp : ∀ t < 16, ∀ u < 2, ∀ l < 4,
      Out1 M.k (o.pa.cell (4 + 4 * u + l) t).n (.shl 8) (I.bp + 16 * t + 8 * u + 2 * l) ∧
      Out1 M.k (o.pa.cell (4 + 4 * u + l) t).n (.shr 56) (I.bp + 16 * t + 8 * u + 2 * l + 1) := fun t ht u hu l hl =>
    ⟨o1 _ t8W rfl (532 + (8 * t + 4 * u + l)) 0 (by simp only [s8W]; omega) (by simp [s8W])
      (by simp only [s8W]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left,
        show (8 * t + 4 * u + l) / 4 % 2 = u by omega, show (8 * t + 4 * u + l) % 4 = l by omega,
        show (8 * t + 4 * u + l) / 8 = t by omega])
      (by simp only [s8W]; rw [ite_eq_right (by omega)]; omega) rfl (by simp [BOut.Valid]),
     o1 _ t8W rfl (532 + (8 * t + 4 * u + l)) 1 (by simp only [s8W]; omega) (by simp [s8W])
      (by simp only [s8W]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left,
        show (8 * t + 4 * u + l) / 4 % 2 = u by omega, show (8 * t + 4 * u + l) % 4 = l by omega,
        show (8 * t + 4 * u + l) / 8 = t by omega])
      (by simp only [s8W]; rw [ite_eq_right (by omega)]; omega) rfl (by simp [BOut.Valid])⟩
  have hvkEq : ∀ l < 4, M.k (I.yc + 64 + l) = M.k (I.vk + l) := fun l hl => by
    obtain ⟨q, hq⟩ := hvkParts l hl
    exact assertEqKK_spec hq.1 hq.2 hg
  have hxeqSpec : ∀ j < 7599, M.k (o.x0 + j) = M.k (I.xs + j) := gXeqW_spec hxeq hg
  have hxEq : ∀ r < 447, ∀ l < 17, M.k (xcell o r l) = M.k (I.xs + 17 * r + l) := fun r hr l hl => by
    have hc := gMsgW_xcell hmsgEq.symm hr hl
    rw [hc, hpxVal]
    have h1 := hxeqSpec (17 * r + l) (by omega)
    simpa only [Nat.add_assoc] using h1
  have hbi : Lvm.QSig.V M I.bi = (M.k I.sg).val <<< (8 : Nat).toUInt64 := by
    show (M.k I.bi).val = _; rw [hbi0]; rfl
  obtain ⟨hZt, hOt, hZ, hO, hT⟩ := hpreSpec
  have hmsgParts := gMsgW_parts hmsg
  rw [hmsgEq] at hmsgParts
  obtain ⟨⟨r1, hxm, exm⟩, hxc, ⟨r3, hla, ela⟩, ⟨r4, hlb, elb⟩, ⟨r5, hlc, elc⟩, ⟨r6, hxp, exp⟩⟩ := hmsgParts
  -- Index bound `idx < 2^16`
  have hj : (M.k I.sg).val.toNat < 2 ^ 16 := by
    have a := ok_assert0 (a := kc (I.bi + 17)) rfl has
    rw [hg, one_mul] at a
    have hb := hbiTop
    unfold Out1 at hb
    rw [a] at hb
    have hw : (M.k I.sg).val >>> (16 : Nat).toUInt64 = 0 := (congrArg FK.val hb).symm
    have h1 := congrArg UInt64.toNat hw
    simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.toNat_zero] at h1
    have h16 : (16 : Nat).toUInt64.toNat % 64 = 16 := by decide
    rw [h16] at h1
    exact Nat.lt_of_div_eq_zero (by norm_num) h1
  -- Bit booleans and checksum
  have hbd : ∀ q < 256, M.k (I.bd + q) = 0 ∨ M.k (I.bd + q) = 1 := fun q hq => by
    rw [hmdBit q hq]; exact Lvm.QSig.SigH.bit_bool _ (Nat.mod_lt _ (by norm_num))
  have hbc : ∀ k < 10, M.k (I.bc + k) = 0 ∨ M.k (I.bc + k) = 1 := by
    obtain ⟨w, hw⟩ := hcsBit
    exact fun k hk => by rw [hw k hk]; exact Lvm.QSig.SigH.bit_bool w (by omega)
  have hmdigEq : ∀ i (hi : i < 128),
      Lvm.QSig.mdig M I i = (msgDigits (digAt M.k I.md))[i]'(by rw [msgDigits_length]; exact hi) := fun i hi => by
    rw [msgDigit_bits (digAt M.k I.md) (fun l => (M.k (I.md + l)).val) (fun k hk => digOfW_get _ hk) hi]
    unfold Lvm.QSig.mdig
    have h0 := hmdBit (2 * i) (by omega)
    have h1 := hmdBit (2 * i + 1) (by omega)
    unfold Out1 at h0 h1
    rw [Nat.add_assoc, h0, h1, Lvm.QSig.SigH.bnat_bit _ (Nat.mod_lt _ (by norm_num)),
      Lvm.QSig.SigH.bnat_bit _ (Nat.mod_lt _ (by norm_num)),
      show 2 * i / 64 = i / 32 by omega, show (2 * i + 1) / 64 = i / 32 by omega,
      show (2 * i + 1) % 64 = 2 * i % 64 + 1 by omega]
  have hrangeMdig : (List.range 128).map (fun i => 3 - Lvm.QSig.mdig M I i) =
      (msgDigits (digAt M.k I.md)).map (3 - ·) := by
    apply List.ext_getElem (by simp [msgDigits_length])
    intro n h1 _
    have hn : n < 128 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [hmdigEq n hn]
  have hx := Lvm.QSig.gCheck_spec hZt hOt hck.1 hck.2 hg hZ hO hbd hbc
  rw [hrangeMdig] at hx
  have hC := Lvm.Wots.checksum_of_pow _ _ hinj hx
  -- `OneHash` and 32-block leaf on `xcell o` (`r < 447`)
  have hstepKS : ∀ r < 399, OneHash M.k (xcell o r) (I.ys + 4 * r) := fun r hr =>
    Lvm.QSig.oneHash_lanes (hxEq r (by omega)) (hks.step r hr)
  have hpathKS : ∀ t < 16, OneHash M.k (xcell o (431 + t)) (I.yc + 4 * (t + 1)) := fun t ht =>
    Lvm.QSig.oneHash_lanes (hxEq (431 + t) (by omega)) (hks.path t ht)
  obtain ⟨sIn, sOut, hs0, hs1, hs2, hs3⟩ := hks.leaf
  -- Assemble `wots_sound`
  refine wots_sound (σ := sigAt' M.k I.sg) hj (by simp [sigAt']) (by simp [sigAt'])
    (ends := (List.range wotsLen).map fun i => digOfW (lanesW M.k (endc o i))) (by simp)
    (fun i hi => ?_) (cur := fun t => digAt M.k (I.yc + 4 * t)) ?_ (fun t ht => ?_) ?_
  · -- One WOTS chain (`i < 128` message or `128 + u` checksum)
    simp only [sigAt', List.getElem_map, List.getElem_range]
    by_cases hi' : i < 128
    · rw [Lvm.QSig.SigH.wdig_lt _ hi', ← hmdigEq i hi']
      obtain ⟨hm, he⟩ := Lvm.QSig.SigH.sel_m hcm.1 hcmEq hZ hO hbd hi'
      have hle : Lvm.QSig.mdig M I i ≤ 3 := by
        unfold Lvm.QSig.mdig
        have := Lvm.QSig.bnat_le (M.k (I.bd + 2 * i))
        have := Lvm.QSig.bnat_le (M.k (I.bd + 2 * i + 1)); omega
      refine Lvm.QSig.SigH.chain_end hle (fun s hs => ?_) hm he
      obtain ⟨st, hp, hd⟩ := hstepKS (3 * i + s) (by omega)
      rw [hd]
      have hjf : i < 2 ^ ([7] : List Nat).sum := by simpa using hi'
      have hi7 : i < 2 ^ 7 := by simpa using hi'
      have hd7 : (loop [7] (stepsTpl I pre.1.n (oS (Tbase pre) 1)
          (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) r1).1.dims = [7] := rfl
      obtain ⟨L0, L1, Lk, L5, Lz, L16⟩ := Lvm.QSig.steps_spec hxm.1 hjf rfl hZ hs
      beta_reduce at L0 L1 Lk L5 Lz L16
      have hlane : ∀ l, lanesW M.k (xcell o (3 * i + s)) l = Lvm.QSig.V M ((loop [7] (stepsTpl I pre.1.n (oS (Tbase pre) 1)
          (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) r1).1.cell (17 * s + l) i).n := by
        intro l; rw [exm]; simp only [lanesW, Lvm.QSig.SigH.xcell_m hi' hs]
      refine Lvm.QSig.SigH.step_of_lanes (lane := lanesW M.k (xcell o (3 * i + s)))
        (X := fun k => Lvm.QSig.OV M (loop [7] (stepsTpl I pre.1.n (oS (Tbase pre) 1)
          (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24) r1).1 i (oS (I.bx + 8 * s + k) 24))
        hj (by omega) (by omega) ?_ (fun l hl => ⟨?_, ?_⟩)
        (by rw [hlane, L0, hbi]) (by rw [hlane]; exact L1)
        (fun k h1 h2 => by rw [hlane]; exact Lk k h1 h2) (by rw [hlane]; exact L5)
        (fun l h1 h2 => by rw [hlane]; exact Lz l h1 h2) (by rw [hlane]; exact L16) hp
      · rw [Lvm.QSig.ovS_V hd7 hi7 (show Tbase pre + 1 * i = Tbase pre + i by ring)]
        show (M.k (Tbase pre + i)).val ^^^ _ = _; rw [hT i hi']
      · rw [Lvm.QSig.ovS_V hd7 hi7 (show I.bx + 8 * s + 2 * l + 24 * i = I.bx + 24 * i + 8 * s + 2 * l by ring)]
        dsimp only [Lvm.QSig.V]
        rw [Lvm.QSig.SigH.sOut1_val (hs24 i (by unfold wotsLen; omega) s hs l hl).1]; rfl
      · rw [Lvm.QSig.ovS_V hd7 hi7 (show I.bx + 8 * s + (2 * l + 1) + 24 * i = I.bx + 24 * i + 8 * s + 2 * l + 1 by ring)]
        dsimp only [Lvm.QSig.V]
        rw [Lvm.QSig.SigH.sOut1_val (hs24 i (by unfold wotsLen; omega) s hs l hl).2]; rfl
    · obtain ⟨u, rfl⟩ : ∃ u, i = 128 + u := ⟨i - 128, by omega⟩
      have hu : u < 5 := by simp [wotsLen] at hi; omega
      rw [← Lvm.QSig.SigH.cdig_eq _ hC hu]
      obtain ⟨q, hq, eq⟩ := hccEq u hu
      obtain ⟨r, hr, er⟩ := hxc u hu
      obtain ⟨hm, he⟩ := Lvm.QSig.SigH.sel_c hq.1 eq hZ hO hbc hu
      have hle : Lvm.QSig.SigH.cdig M I u ≤ 3 := by
        unfold Lvm.QSig.SigH.cdig
        have := Lvm.QSig.bnat_le (M.k (I.bc + 2 * u))
        have := Lvm.QSig.bnat_le (M.k (I.bc + 2 * u + 1)); omega
      refine Lvm.QSig.SigH.chain_end hle (fun s hs => ?_) hm he
      obtain ⟨st, hp, hd⟩ := hstepKS (3 * (128 + u) + s) (by omega)
      rw [hd]
      have hjf : 0 < 2 ^ ([] : List Nat).sum := by simp
      have hd0 : (loop [] (stepsTpl I pre.1.n (oA pre.1.n)
          (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
          (I.bx + 24 * (128 + u)) 0) r).1.dims = [] := rfl
      obtain ⟨L0, L1, Lk, L5, Lz, L16⟩ := Lvm.QSig.steps_spec hr.1 hjf rfl hZ hs
      beta_reduce at L0 L1 Lk L5 Lz L16
      have hlane : ∀ l, lanesW M.k (xcell o (3 * (128 + u) + s)) l = Lvm.QSig.V M ((loop [] (stepsTpl I pre.1.n (oA pre.1.n)
          (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
          (I.bx + 24 * (128 + u)) 0) r).1.cell (17 * s + l) 0).n := by
        intro l; rw [er]; simp only [lanesW, Lvm.QSig.SigH.xcell_c hu hs]
      refine Lvm.QSig.SigH.step_of_lanes (lane := lanesW M.k (xcell o (3 * (128 + u) + s)))
        (X := fun k => Lvm.QSig.OV M (loop [] (stepsTpl I pre.1.n (oA pre.1.n)
          (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
          (I.bx + 24 * (128 + u)) 0) r).1 0 (oS (I.bx + 24 * (128 + u) + 8 * s + k) 0))
        hj (by omega) (by omega) ?_ (fun l hl => ⟨?_, ?_⟩)
        (by rw [hlane, L0, hbi]) (by rw [hlane]; exact L1)
        (fun k h1 h2 => by rw [hlane]; exact Lk k h1 h2) (by rw [hlane]; exact L5)
        (fun l h1 h2 => by rw [hlane]; exact Lz l h1 h2) (by rw [hlane]; exact L16) hp
      · show (Lvm.QSig.ov M _ 0 (oA pre.1.n)).val ^^^ _ = _
        rw [Lvm.QSig.ov_oA, hZ]; exact UInt64.zero_xor
      · show (Lvm.QSig.ov M _ 0 (oS _ 0)).val = _
        rw [Lvm.QSig.SigH.ov_nil M _ hd0]
        rw [Lvm.QSig.SigH.sOut1_val (hs24 (128 + u) (by unfold wotsLen; omega) s hs l hl).1]; rfl
      · show (Lvm.QSig.ov M _ 0 (oS _ 0)).val = _
        rw [Lvm.QSig.SigH.ov_nil M _ hd0, show I.bx + 24 * (128 + u) + 8 * s + (2 * l + 1) =
          I.bx + 24 * (128 + u) + 8 * s + 2 * l + 1 by ring]
        rw [Lvm.QSig.SigH.sOut1_val (hs24 (128 + u) (by unfold wotsLen; omega) s hs l hl).2]; rfl
  · -- WOTS public-key leaf
    show digAt M.k (I.yc + 4 * 0) = _
    rw [Nat.mul_zero, Nat.add_zero, hs3]
    have hEk : ∀ k < 532, (M.k (I.be + 2 * k)).val = (M.k (endc o (k / 4) (k % 4))).val <<< (8 : Nat).toUInt64 ∧
        (M.k (I.be + 2 * k + 1)).val = (M.k (endc o (k / 4) (k % 4))).val >>> (56 : Nat).toUInt64 := by
      intro k hk
      have h1 := hbe (k / 4) (by unfold wotsLen; omega) (k % 4) (Nat.mod_lt k (by decide))
      have heq : I.be + 8 * (k / 4) + 2 * (k % 4) = I.be + 2 * k := by omega
      rw [heq] at h1
      exact ⟨Lvm.QSig.SigH.sOut1_val h1.1, Lvm.QSig.SigH.sOut1_val h1.2⟩
    have hbi' : (M.k I.bi).val = (M.k I.sg).val <<< (8 : Nat).toUInt64 := hbi
    obtain ⟨A0, A1⟩ := Lvm.QSig.leafA_spec hla.1 (jf := 0) (by simp)
    rw [ela] at A0 A1
    have hB : ∀ m < 512, Lvm.QSig.V M (o.msg.lb.cell 0 m).n =
        Lvm.QSig.V M (I.be + 2 * m + 1) ^^^ Lvm.QSig.V M (I.be + 2 * (m + 1)) := fun m hm => by
      rw [← elb]; exact Lvm.QSig.leafB_spec hlb.1 (by simpa using hm)
    obtain ⟨C1, C2, C3, C4⟩ := Lvm.QSig.leafC_spec hlc.1 (jf := 0) (by simp) hZ
    beta_reduce at C1 C2 C3 C4
    rw [elc] at C1 C2 C3 C4
    dsimp only [Lvm.QSig.V] at A0 A1 hB C1 C2 C3 C4
    refine Lvm.QSig.SigH.leaf_of_lanes (lane := fun m => (M.k (leafLane o m)).val)
      (E := fun k => (M.k (endc o (k / 4) (k % 4))).val) hj ?_ ?_ (fun m h1 h2 => ?_) ?_
      (fun l h1 h2 => ?_) ?_ (by simp [wotsLen]) (fun i hi k hk => ?_) hs0
      (fun u hu => by
        have h1 := hs1 u hu
        rw [← Lvm.QSig.xorMsg_lanes (hxEq (399 + u) (by omega)), Lvm.QSig.SigH.xcell_leaf _ _ hu] at h1
        exact h1) hs2
    · show (M.k (leafLane o 0)).val = _; simp only [leafLane, show (0 : Nat) < 2 by decide, ↓reduceIte]; rw [A0, hbi']
    · show (M.k (leafLane o 1)).val = _; simp only [leafLane, show (1 : Nat) < 2 by decide, ↓reduceIte]
      rw [A1]; exact (hEk 0 (by decide)).1
    · show (M.k (leafLane o m)).val = _
      by_cases hm : m < 514
      · simp only [leafLane, show ¬ m < 2 by omega, hm, ↓reduceIte]
        rw [hB (m - 2) (by omega), show m - 2 + 1 = m - 1 by omega]
        exact congrArg₂ _ (hEk (m - 2) (by omega)).2 (hEk (m - 1) (by omega)).1
      · simp only [leafLane, show ¬ m < 2 by omega, hm, ↓reduceIte]
        rw [C1 (m - 514) (by omega), show 512 + (m - 514) = m - 2 by omega, show 513 + (m - 514) = m - 1 by omega]
        exact congrArg₂ _ (hEk (m - 2) (by omega)).2 (hEk (m - 1) (by omega)).1
    · show (M.k (leafLane o 533)).val = _
      simp only [leafLane, show ¬ (533 : Nat) < 2 by decide, show ¬ (533 : Nat) < 514 by decide, ↓reduceIte]
      rw [show (533 : Nat) - 514 = 19 from rfl, C2]
      exact congrArg (· ^^^ _) (hEk 531 (by decide)).2
    · show (M.k (leafLane o l)).val = _
      simp only [leafLane, show ¬ l < 2 by omega, show ¬ l < 514 by omega, ↓reduceIte]
      exact C3 (l - 514) (by omega) (by omega)
    · show (M.k (leafLane o 543)).val = _
      simp only [leafLane, show ¬ (543 : Nat) < 2 by decide, show ¬ (543 : Nat) < 514 by decide, ↓reduceIte]
      exact C4
    · simp only [List.getElem_map, List.getElem_range]
      rw [digOfW_get _ hk, show (4 * i + k / 8) / 4 = i by omega, show (4 * i + k / 8) % 4 = k / 8 by omega]; rfl
  · -- Merkle auth path (`t < 16`)
    have ht' : t < 16 := by simpa [sigAt', sigHeight] using ht
    show digAt M.k (I.yc + 4 * (t + 1)) = _
    have hnd : digAt M.k (I.yc + 4 * (t + 1)) =
        sigNode (digOfW fun l => (M.k (o.pa.cell (4 + l) t).n).val)
          (digOfW fun l => (M.k (o.pa.cell (8 + l) t).n).val) := by
      obtain ⟨st, hp, hd⟩ := hpathKS t ht'
      rw [hd]; rw [Lvm.QSig.SigH.xcell_path _ _ ht'] at hp
      have hjf : t < 2 ^ ([4] : List Nat).sum := by simpa using ht'
      have ht4 : t < 2 ^ 4 := by simpa using ht'
      have hd4 := Lvm.QSig.SigH.loop_dims_eq [4] (twoLanes pre.1.n 0x4D I.bp (I.bp + 8) 16) r6
      obtain ⟨L0, Lk, L4, Lb, L8, Lz, L16⟩ := Lvm.QSig.two_spec hxp.1 hjf hZ
      beta_reduce at L0 Lk L4 Lb L8 Lz L16
      have hlane : ∀ l, (M.k (o.msg.xp.cell l t).n).val =
          Lvm.QSig.V M ((loop [4] (twoLanes pre.1.n 0x4D I.bp (I.bp + 8) 16) r6).1.cell l t).n := fun l => by rw [exp]
      refine Lvm.QSig.SigH.node_of_lanes (lane := fun l => (M.k (o.msg.xp.cell l t).n).val)
        (A := fun k => Lvm.QSig.OV M (loop [4] (twoLanes pre.1.n 0x4D I.bp (I.bp + 8) 16) r6).1 t (oS (I.bp + k) 16))
        (B := fun k => Lvm.QSig.OV M (loop [4] (twoLanes pre.1.n 0x4D I.bp (I.bp + 8) 16) r6).1 t (oS (I.bp + 8 + k) 16))
        (fun l hl => ⟨?_, ?_⟩) (fun l hl => ⟨?_, ?_⟩) (by rw [hlane]; exact L0)
        (fun k h1 h2 => by rw [hlane]; exact Lk k h1 h2) (by rw [hlane]; exact L4)
        (fun k h1 h2 => by rw [hlane]; exact Lb k h1 h2) (by rw [hlane]; exact L8)
        (fun l h1 h2 => by rw [hlane]; exact Lz l h1 h2) (by rw [hlane]; exact L16) hp
      · have h1 := (hbp t ht' 0 (by decide) l hl).1
        simp only [Nat.mul_zero, Nat.add_zero] at h1
        rw [Lvm.QSig.ovS_V hd4 ht4 (show I.bp + 2 * l + 16 * t = I.bp + 16 * t + 2 * l by ring)]
        dsimp only [Lvm.QSig.V]; rw [Lvm.QSig.SigH.sOut1_val h1]; rfl
      · have h1 := (hbp t ht' 0 (by decide) l hl).2
        simp only [Nat.mul_zero, Nat.add_zero] at h1
        rw [Lvm.QSig.ovS_V hd4 ht4 (show I.bp + (2 * l + 1) + 16 * t = I.bp + 16 * t + 2 * l + 1 by ring)]
        dsimp only [Lvm.QSig.V]; rw [Lvm.QSig.SigH.sOut1_val h1]; rfl
      · have h1 := (hbp t ht' 1 (by decide) l hl).1
        rw [show 4 + 4 * 1 + l = 8 + l by ring] at h1
        rw [Lvm.QSig.ovS_V hd4 ht4 (show I.bp + 8 + 2 * l + 16 * t = I.bp + 16 * t + 8 * 1 + 2 * l by ring)]
        dsimp only [Lvm.QSig.V]; rw [Lvm.QSig.SigH.sOut1_val h1]; rfl
      · have h1 := (hbp t ht' 1 (by decide) l hl).2
        rw [show 4 + 4 * 1 + l = 8 + l by ring] at h1
        rw [Lvm.QSig.ovS_V hd4 ht4 (show I.bp + 8 + (2 * l + 1) + 16 * t = I.bp + 16 * t + 8 * 1 + 2 * l + 1 by ring)]
        dsimp only [Lvm.QSig.V]; rw [Lvm.QSig.SigH.sOut1_val h1]; rfl
    rw [hnd]
    have hb := hbiBit t ht'
    unfold Out1 at hb
    have hbool : M.k (I.bi + 1 + t) = 0 ∨ M.k (I.bi + 1 + t) = 1 := by
      rw [hb]; exact Lvm.QSig.SigH.bit_bool _ (by omega)
    have hA : (digOfW fun l => (M.k (o.pa.cell (4 + l) t).n).val) =
        if M.k (I.bi + 1 + t) = 1 then digAt M.k (I.sg + 533 + 4 * t) else digAt M.k (I.yc + 4 * t) :=
      Lvm.QSig.SigH.digOfW_ite fun l hl => by
        have hps := Lvm.QSig.SigH.path_spec hpa.1 ht' hl hbool
        rw [← hpaEq, hps.1]
        split_ifs <;> exact Lvm.QSig.SigH.kval_congr M (by omega)
    have hB : (digOfW fun l => (M.k (o.pa.cell (8 + l) t).n).val) =
        if M.k (I.bi + 1 + t) = 1 then digAt M.k (I.yc + 4 * t) else digAt M.k (I.sg + 533 + 4 * t) :=
      Lvm.QSig.SigH.digOfW_ite fun l hl => by
        have hps := Lvm.QSig.SigH.path_spec hpa.1 ht' hl hbool
        rw [← hpaEq, hps.2]
        split_ifs <;> exact Lvm.QSig.SigH.kval_congr M (by omega)
    have key : M.k (I.bi + 1 + t) = 1 ↔ ¬ ((M.k I.sg).val.toNat / 2 ^ t % 2 = 0) := by
      rw [hb, Lvm.QSig.SigH.w64_bit _ (by omega), Lvm.QSig.SigH.ubit_testBit, Nat.testBit_eq_decide_div_mod_eq]
      have h01 : ¬ ((0 : FK) = 1) := by decide
      by_cases hq : (M.k I.sg).val.toNat / 2 ^ t % 2 = 1
      · simp [hq]
      · simp [hq, h01]
    simp only [sigAt', List.getElem_map, List.getElem_range]
    rw [hA, hB]
    by_cases hc : M.k (I.bi + 1 + t) = 1
    · have := key.mp hc; simp only [hc, ↓reduceIte, this]
    · have : (M.k I.sg).val.toNat / 2 ^ t % 2 = 0 := by by_contra hn; exact hc (key.mpr hn)
      simp only [hc, ↓reduceIte, this]
  · -- Root equality `yc + 64 = vk`
    show digAt M.k (I.yc + 4 * 16) = digAt M.k I.vk
    exact Lvm.QSig.digAt_congr fun l hl => by
      rw [show I.yc + 4 * 16 + l = I.yc + 64 + l by ring, hvkEq l hl]

private theorem pureBM_value {α : Type} (o : α) (p : Ptr) : ((pure o : BM α) p).1 = o := rfl

set_option maxHeartbeats 800000 in
/-- **Full soundness of `qsigPure4`**: WOTS signature (`SigOk`), `nodeStmt (c', h) = cL`,
`vk' = vk`, `magic = magicInner4K`, `b ∈ {1, 2}`, `n = 0`, and `hdrPairs6`! -/
theorem qsigPure4_full_sound {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} {sb : ℕ} {so : SigOut}
    (hyls : I.yls = I.ys + 4 * 447)
    (h : Ok c M (qsigPure4 I sb) p) (hg : M.k I.flag = 1) (hks : SigKSin I M.k)
    (hso : (qsigPure4 I sb p).1 = so)
    (hbitsW : ∀ S ∈ sigSpecsW I so (fun _ => noPl), ∀ x < S.n,
      ∃ wv : FK, (S.rd = true → M.k (S.wc x) = wv) ∧
        ∀ i < S.outs.length, (S.out i).Valid → M.k (S.oc i x) = ⟨(S.out i).word wv.val⟩)
    (hs8Hdr : ∀ x < 8, ∃ wv : FK, M.k ((s8Pure4Hdr I noPl).wc x) = wv ∧
      M.k ((s8Pure4Hdr I noPl).oc 0 x) = ⟨(BOut.shl 8).word wv.val⟩ ∧
      M.k ((s8Pure4Hdr I noPl).oc 1 x) = ⟨(BOut.shr 56).word wv.val⟩)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true ∧
    digAt M.k I.cL = nodeStmt (digAt M.k (I.hd + 5)) (digAt M.k (I.hd + 14)) ∧
    digAt M.k (I.hd + 1) = digAt M.k I.vk ∧
    (∀ pr ∈ Lvm6.Q.hdrPairs6 I.hd sb, M.k pr.1 = M.k pr.2) ∧
    M.k (sb + Lvm6.Q.hdrW 0) = magicInner4K ∧
    (M.k (sb + Lvm6.Q.hdrW 1) = w64 1 ∨ M.k (sb + Lvm6.Q.hdrW 1) = w64 2) ∧
    M.k (I.hd + 13) = 0 := by
  subst hso
  unfold qsigPure4 at h
  obtain ⟨h1, h, e1⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨h2, h, e2⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨h3, h, e3⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨h4, h, e4⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨h5, h, e5⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨h6, h, e6⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨h7, h, e7⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨h8, -, e8⟩ := Lvm.QSig.ok_bind' h
  have hhdr := hdrCopyPure4_spec h1 hg
  set p1 := p.adv (hdrCopyPure4 I.hd sb I.flag p).2
  set pre := (gPre I p1).1
  set p2 := p1.adv (gPre I p1).2
  have hE : (qsigPure4 I sb p).1 = (qsigW I pre p2).1 := by
    rw [qsigPure4]
    exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (pureBM_value (qsigW I pre p2).1 _))))))))
  rw [hE] at hbitsW
  have hsig := qsigW_sigOk h2 h3 hg hks hbitsW hinj
  have hvk : ∀ l < 4, M.k (I.hd + 1 + l) = M.k (I.vk + l) := fun l hl => by
    obtain ⟨q, hq⟩ := ok_seqAll _ _ h7 _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
    exact assertEqKK_spec hq.1 hq.2 hg
  have hcL : ∀ l < 4, M.k (I.cL + l) = M.k (I.ys + 4 * 447 + l) := fun l hl => by
    obtain ⟨q, hq⟩ := ok_seqAll _ _ h8 _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
    exact assertEqKK_spec hq.1 hq.2 hg
  set pns := p2.adv (qsigW I pre p2).2
  have hxs447 : ∀ l < 17, M.k (pns.k + l) = M.k (I.xs + 17 * 447 + l) := fun l hl => by
    obtain ⟨q, hq⟩ := ok_seqAll _ _ h6 _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
    simpa only [show 17 * 447 = 7599 by decide, getPtr_apply_eq, Ptr.adv_nil] using assertEqKK_spec hq.1 hq.2 hg
  have hpreSpec := Lvm.QSig.gPre_spec h2.1
  obtain ⟨_, _, hZ, _, _⟩ := hpreSpec
  have hNodeStmt : digAt M.k I.cL = nodeStmt (digAt M.k (I.hd + 5)) (digAt M.k (I.hd + 14)) := by
    have hcLdig : digAt M.k I.cL = digAt M.k I.yls :=
      Lvm.QSig.digAt_congr fun l hl => by rw [hyls, hcL l hl]
    rw [hcLdig]
    obtain ⟨st, hperm, hdig⟩ := hks.ls
    have hloop : SegsHold c M pns (loop [] (twoLanes pre.1.n 0x4E I.bcl I.bh 0) pns).2 := by
      simpa only [getPtr_apply_eq, Ptr.adv_nil] using h5.1
    obtain ⟨L0, La, L4, Lb, L8, Lz, L16⟩ := Lvm.QSig.two_spec hloop (jf := 0) (by simp) hZ
    beta_reduce at L0 La L4 Lb L8 Lz L16
    have hA : ∀ n, Lvm.QSig.OV M (loop [] (twoLanes pre.1.n 0x4E I.bcl I.bh 0) pns).1 0 (oS n 0) =
        Lvm.QSig.V M n :=
      fun n => congrArg FK.val (Lvm.QSig.ov_oS_nil M _ rfl n 0)
    simp only [hA] at L0 La L4 Lb L8
    have hcellK : ∀ l < 17, ((loop [] (twoLanes pre.1.n 0x4E I.bcl I.bh 0) pns).1.cell l 0).n = pns.k + l := by
      intro l hl
      have := Lvm.QSig.loop_cellK (dims := []) (tpl := twoLanes pre.1.n 0x4E I.bcl I.bh 0) pns
        (Lvm.QSig.twoLanes_allK _ _ _ _ _) (by rw [Lvm.QSig.twoLanes_len]; exact hl) (jf := 0)
      simpa using this
    have heLane : ∀ l < 17, lanesW M.k (fun l => I.xs + 17 * 447 + l) l =
        Lvm.QSig.V M ((loop [] (twoLanes pre.1.n 0x4E I.bcl I.bh 0) pns).1.cell l 0).n := by
      intro l hl
      simp only [lanesW, Lvm.QSig.V, hcellK l hl, hxs447 l hl]
    have hclB : ∀ k < 4,
        Lvm.QSig.V M (I.bcl + 2 * k) = (M.k (I.hd + 5 + k)).val <<< (8 : Nat).toUInt64 ∧
        Lvm.QSig.V M (I.bcl + 2 * k + 1) = (M.k (I.hd + 5 + k)).val >>> (56 : Nat).toUInt64 := by
      intro k hk
      obtain ⟨wv, hwc, ho0, ho1⟩ := hs8Hdr k (by omega)
      simp only [s8Pure4Hdr, hk, ↓reduceIte, Nat.add_zero] at hwc ho0 ho1
      rw [← hwc] at ho0 ho1
      exact ⟨congrArg FK.val ho0, congrArg FK.val ho1⟩
    have hhB : ∀ k < 4,
        Lvm.QSig.V M (I.bh + 2 * k) = (M.k (I.hd + 14 + k)).val <<< (8 : Nat).toUInt64 ∧
        Lvm.QSig.V M (I.bh + 2 * k + 1) = (M.k (I.hd + 14 + k)).val >>> (56 : Nat).toUInt64 := by
      intro k hk
      obtain ⟨wv, hwc, ho0, ho1⟩ := hs8Hdr (4 + k) (by omega)
      simp only [s8Pure4Hdr, show ¬ (4 + k < 4) by omega, ↓reduceIte, Nat.add_sub_cancel_left, Nat.add_zero] at hwc ho0 ho1
      rw [← hwc] at ho0 ho1
      exact ⟨congrArg FK.val ho0, congrArg FK.val ho1⟩
    have B := Lvm.Wots.two_lanes tagNode (fun l => (M.k (I.hd + 5 + l)).val) (fun l => (M.k (I.hd + 14 + l)).val)
      (lanesW M.k (fun l => I.xs + 17 * 447 + l)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hdig]
      exact Lvm.KSponge.nodeStmt_block _ _ _ st B.1 B.2.1 B.2.2.1 B.2.2.2 hperm
    · rw [heLane 0 (by decide), L0]
      have h0 := (hclB 0 (by decide)).1; simp only [Nat.mul_zero, Nat.add_zero] at h0
      exact congrArg₂ (· ^^^ ·) h0 rfl
    · intro k hk1 hk2
      rw [heLane k (by omega), La k hk1 hk2, show I.bcl + (2 * k - 1) = I.bcl + 2 * (k - 1) + 1 by omega]
      exact congrArg₂ (· ^^^ ·) (hclB (k - 1) (by omega)).2 (hclB k hk2).1
    · rw [heLane 4 (by decide), L4]
      have h0 := (hhB 0 (by decide)).1; simp only [Nat.mul_zero, Nat.add_zero] at h0
      exact congrArg₂ (· ^^^ ·) (hclB 3 (by decide)).2 h0
    · intro k hk1 hk2
      rw [heLane (4 + k) (by omega), Lb k hk1 hk2, show I.bh + (2 * k - 1) = I.bh + 2 * (k - 1) + 1 by omega]
      exact congrArg₂ (· ^^^ ·) (hhB (k - 1) (by omega)).2 (hhB k hk2).1
    · rw [heLane 8 (by decide), L8]
      exact congrArg (· ^^^ _) (hhB 3 (by decide)).2
    · intro l hl1 hl2; rw [heLane l (by omega), Lz l hl1 hl2]
    · rw [heLane 16 (by decide), L16]
  exact ⟨hsig, hNodeStmt, Lvm.QSig.digAt_congr fun l hl => by rw [hvk l hl],
    hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2⟩

/-- Magic byte extraction helper for `magicInner4K` (`"Slvm4\0\0\2"`). -/
private theorem magicInner4_of_cell {P : List PE6} {ws : List Word} {M : Mem}
    (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length) (h1 : 40 ≤ (P.getD 1 default).len)
    (hB : 56 + (P.getD 1 default).len ≤ (wordsBytes ws).length)
    (hs0 : M.k (sbC + Lvm6.Q.hdrW 0) = laneK ws (Lvm6.Q.hdrW 0))
    (hmg : M.k (sbC + Lvm6.Q.hdrW 0) = magicInner4K) :
    (Lvm6.Q.hdrOf6 (decode6 P ws)).take 8 = magicInner4 := by
  have hlen : 8 ≤ (Lvm6.Q.hdrOf6 (decode6 P ws)).length := by
    rw [Lvm6.Q.hdrOf6, Lvm.Replay.qOf, seed_entry h0 hP]
    simp only [entryAt, Lvm.Replay.bl_mk, List.length_drop, List.length_take]; omega
  have e1 : (Lvm6.Q.hdrOf6 (decode6 P ws)).take 8 = (List.range 8).map fun t => (Lvm6.Q.hdrOf6 (decode6 P ws)).getD t 0 := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 _
    simp only [List.getElem_take, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (Lvm6.Q.hdrOf6 (decode6 P ws)).length by simp at hi1; omega), Option.getD_some]
  have e2 : Lvm.QLink.lw ws (Lvm6.Q.hdrW 0) = 0x020000346D766C53 := by
    rw [← laneK_val, ← hs0, hmg]; rfl
  rw [e1]
  have e3 : ((List.range 8).map fun t => (Lvm6.Q.hdrOf6 (decode6 P ws)).getD t 0) =
      (List.range 8).map fun t => ((0x020000346D766C53 : ℕ) / 256 ^ t % 256).toUInt8 := by
    apply List.map_congr_left; intro t ht
    have ht8 := List.mem_range.mp ht
    rw [hdr_getD h0 hP (by omega), show 88 + t = 8 * Lvm6.Q.hdrW 0 + t by simp [Lvm6.Q.hdrW, seedW],
      byte_of_lane ws _ _ ht8, e2]
  rw [e3]; decide

/-- **`ChildHdr4 false` (Leaf4)** from `qsigLeaf4_sound` + stream cells! -/
theorem childHdr4_leaf4 {P : List PE6} {ws : List Word} {M : Mem}
    (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length) (h1 : 152 ≤ (P.getD 1 default).len)
    (hB : 56 + (P.getD 1 default).len ≤ (wordsBytes ws).length)
    (hs : ∀ j < 27, M.k (sbC + j) = laneK ws j)
    (hcp : ∀ pr ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC, M.k pr.1 = M.k pr.2)
    (hmg : M.k (sbC + Lvm6.Q.hdrW 0) = magicInner4K)
    (hb0 : M.k (sbC + Lvm6.Q.hdrW 1) = 0)
    (hnk : M.k (sigI4.hd + 13) = Lvm6.Q.nStarK)
    (hch : ChildOkS sigI4 M.k) :
    ChildHdr4 false (digAt M.k sigI4.vk) (digAt M.k sigI4.cL) (decode6 P ws) := by
  have cp : ∀ a b, (a, b) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC → M.k a = M.k b := fun a b h => hcp (a, b) h
  have m0 : (sigI4.hd, sbC + Lvm6.Q.hdrW 1) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC := by simp [Lvm6.Q.hdrPairs6]
  have m13 : (sigI4.hd + 13, sbC + Lvm6.Q.hdrW 2) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC := by simp [Lvm6.Q.hdrPairs6]
  have mc : ∀ l < 4, (sigI4.hd + 5 + l, sbC + Lvm6.Q.hdrW 7 + l) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC := fun l hl => by
    simp only [Lvm6.Q.hdrPairs6, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  have mv : ∀ l < 4, (sigI4.hd + 1 + l, sbC + Lvm6.Q.hdrW 11 + l) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC := fun l hl => by
    simp only [Lvm6.Q.hdrPairs6, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩)))
  have mh : ∀ l < 4, (sigI4.hd + 14 + l, sbC + Lvm6.Q.hdrW 3 + l) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC := fun l hl => by
    simp only [Lvm6.Q.hdrPairs6, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inr ⟨l, hl, rfl⟩
  have hb : (M.k sigI4.hd).val.toNat = le8 (Lvm6.Q.hdrOf6 (decode6 P ws)) 8 := by
    rw [cp _ _ m0, hs _ (by simp [Lvm6.Q.hdrW, seedW]), laneK_val,
      show (8 : ℕ) = 8 * 1 from rfl, le8_hdr h0 hP (by omega)]
  have hbZero : (M.k sigI4.hd).val.toNat = 0 := by rw [cp _ _ m0, hb0]; rfl
  have hn : (M.k (sigI4.hd + 13)).val.toNat = le8 (Lvm6.Q.hdrOf6 (decode6 P ws)) 16 := by
    rw [cp _ _ m13, hs _ (by simp [Lvm6.Q.hdrW, seedW]), laneK_val,
      show (16 : ℕ) = 8 * 2 from rfl, le8_hdr h0 hP (by omega)]
  have hnv : (M.k (sigI4.hd + 13)).val.toNat = 2 ^ 17 := by rw [hnk]; rfl
  have hh : digAt M.k (sigI4.hd + 14) = dig32 (Lvm6.Q.hdrOf6 (decode6 P ws)) 24 := by
    rw [show (24 : ℕ) = 8 * 3 from rfl]
    refine (dig32_hdr h0 hP (by omega) fun l hl => ?_).symm
    rw [cp _ _ (mh l hl), Nat.add_assoc, hs _ (by simp [Lvm6.Q.hdrW, seedW]; omega)]
  have hc : digAt M.k (sigI4.hd + 5) = dig32 (Lvm6.Q.hdrOf6 (decode6 P ws)) 56 := by
    rw [show (56 : ℕ) = 8 * 7 from rfl]
    refine (dig32_hdr h0 hP (by omega) fun l hl => ?_).symm
    rw [cp _ _ (mc l hl), Nat.add_assoc, hs _ (by simp [Lvm6.Q.hdrW, seedW]; omega)]
  have hv : digAt M.k (sigI4.hd + 1) = dig32 (Lvm6.Q.hdrOf6 (decode6 P ws)) 88 := by
    rw [show (88 : ℕ) = 8 * 11 from rfl]
    refine (dig32_hdr h0 hP (by omega) fun l hl => ?_).symm
    rw [cp _ _ (mv l hl), Nat.add_assoc, hs _ (by simp [Lvm6.Q.hdrW, seedW]; omega)]
  obtain ⟨_, hvk, _, _, hz, hst⟩ := hch
  refine ⟨magicInner4_of_cell h0 hP (by omega) hB (hs _ (by simp [Lvm6.Q.hdrW, seedW])) hmg,
    by rw [← hv, hvk], ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨by rw [← hb, hbZero], by rw [← hn, hnv], by rw [← hc]; exact hz hbZero, ?_⟩
  rw [hst, hbZero, ite_eq_left rfl, hh, hn]

/-- **`ChildHdr4 true` (Pure4)** from `qsigPure4_full_sound` + stream cells! -/
theorem childHdr4_pure4 {P : List PE6} {ws : List Word} {M : Mem}
    (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length) (h1 : 152 ≤ (P.getD 1 default).len)
    (hB : 56 + (P.getD 1 default).len ≤ (wordsBytes ws).length)
    (hs : ∀ j < 27, M.k (sbC + j) = laneK ws j)
    (hcp : ∀ pr ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC, M.k pr.1 = M.k pr.2)
    (hmg : M.k (sbC + Lvm6.Q.hdrW 0) = magicInner4K)
    (hb12 : M.k (sbC + Lvm6.Q.hdrW 1) = w64 1 ∨ M.k (sbC + Lvm6.Q.hdrW 1) = w64 2)
    (hn0 : M.k (sigI4.hd + 13) = 0)
    (hvk : digAt M.k (sigI4.hd + 1) = digAt M.k sigI4.vk)
    (hcL : digAt M.k sigI4.cL = nodeStmt (digAt M.k (sigI4.hd + 5)) (digAt M.k (sigI4.hd + 14))) :
    ChildHdr4 true (digAt M.k sigI4.vk) (digAt M.k sigI4.cL) (decode6 P ws) := by
  have cp : ∀ a b, (a, b) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC → M.k a = M.k b := fun a b h => hcp (a, b) h
  have m0 : (sigI4.hd, sbC + Lvm6.Q.hdrW 1) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC := by simp [Lvm6.Q.hdrPairs6]
  have m13 : (sigI4.hd + 13, sbC + Lvm6.Q.hdrW 2) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC := by simp [Lvm6.Q.hdrPairs6]
  have mc : ∀ l < 4, (sigI4.hd + 5 + l, sbC + Lvm6.Q.hdrW 7 + l) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC := fun l hl => by
    simp only [Lvm6.Q.hdrPairs6, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩))
  have mv : ∀ l < 4, (sigI4.hd + 1 + l, sbC + Lvm6.Q.hdrW 11 + l) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC := fun l hl => by
    simp only [Lvm6.Q.hdrPairs6, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩)))
  have mh : ∀ l < 4, (sigI4.hd + 14 + l, sbC + Lvm6.Q.hdrW 3 + l) ∈ Lvm6.Q.hdrPairs6 sigI4.hd sbC := fun l hl => by
    simp only [Lvm6.Q.hdrPairs6, List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inr ⟨l, hl, rfl⟩
  have hb : (M.k (sbC + Lvm6.Q.hdrW 1)).val.toNat = le8 (Lvm6.Q.hdrOf6 (decode6 P ws)) 8 := by
    rw [hs _ (by simp [Lvm6.Q.hdrW, seedW]), laneK_val, show (8 : ℕ) = 8 * 1 from rfl, le8_hdr h0 hP (by omega)]
  have hn : (M.k (sigI4.hd + 13)).val.toNat = le8 (Lvm6.Q.hdrOf6 (decode6 P ws)) 16 := by
    rw [cp _ _ m13, hs _ (by simp [Lvm6.Q.hdrW, seedW]), laneK_val, show (16 : ℕ) = 8 * 2 from rfl, le8_hdr h0 hP (by omega)]
  have hh : digAt M.k (sigI4.hd + 14) = dig32 (Lvm6.Q.hdrOf6 (decode6 P ws)) 24 := by
    rw [show (24 : ℕ) = 8 * 3 from rfl]
    refine (dig32_hdr h0 hP (by omega) fun l hl => ?_).symm
    rw [cp _ _ (mh l hl), Nat.add_assoc, hs _ (by simp [Lvm6.Q.hdrW, seedW]; omega)]
  have hc : digAt M.k (sigI4.hd + 5) = dig32 (Lvm6.Q.hdrOf6 (decode6 P ws)) 56 := by
    rw [show (56 : ℕ) = 8 * 7 from rfl]
    refine (dig32_hdr h0 hP (by omega) fun l hl => ?_).symm
    rw [cp _ _ (mc l hl), Nat.add_assoc, hs _ (by simp [Lvm6.Q.hdrW, seedW]; omega)]
  have hv : digAt M.k (sigI4.hd + 1) = dig32 (Lvm6.Q.hdrOf6 (decode6 P ws)) 88 := by
    rw [show (88 : ℕ) = 8 * 11 from rfl]
    refine (dig32_hdr h0 hP (by omega) fun l hl => ?_).symm
    rw [cp _ _ (mv l hl), Nat.add_assoc, hs _ (by simp [Lvm6.Q.hdrW, seedW]; omega)]
  refine ⟨magicInner4_of_cell h0 hP (by omega) hB (hs _ (by simp [Lvm6.Q.hdrW, seedW])) hmg,
    by rw [← hv, hvk], ?_⟩
  simp only [↓reduceIte]
  refine ⟨?_, by rw [← hn, hn0]; rfl, by rw [hcL, hc, hh]⟩
  rcases hb12 with h1' | h2'
  · left; rw [← hb, h1']; rfl
  · right; rw [← hb, h2']; rfl

/-- Size bound of `reassemble4 P (decode6 P ws)`: bounded by `hashedLen6 P < 2^64`. -/
theorem reassemble4_size_lt {P : List PE6} {ws : List Word}
    (hsz : hashedLen6 P ≤ 8 * ws.length) (hlt : hashedLen6 P < 2 ^ 64) :
    (reassemble4 P (decode6 P ws)).size < 2 ^ 64 := by
  have hle : ∀ k ≤ P.length, (bodyTo4 (decode6 P ws) P k).length ≤ ((List.range k).map fun i => (P.getD i default).len).sum := by
    intro k
    induction k with
    | zero => intro _; simp [bodyTo4]
    | succ k ih =>
      intro hk
      rw [bodyTo4_succ, List.length_append, List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      have h1 := contrib4_length_le (decode6 P ws) k (P.getD k default)
      have h2 := qOf_size6 P ws (show k < P.length by omega) (Lvm6.Q.hB6 hsz (by omega))
      have h3 := ih (by omega)
      omega
  have hsumLe : ((List.range P.length).map fun i => (P.getD i default).len).sum ≤ hashedLen6 P := by
    have hmap : (List.range P.length).map (fun i => (P.getD i default).len) = lens6 P := by
      apply List.ext_getElem (by simp [lens6])
      intro i hi1 _
      have hi : i < P.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, lens6, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hmap, hashedLen6_eq]
    have hslen : ∀ l : List ℕ, l.sum ≤ slenS l := by
      intro l; induction l with
      | nil => simp [slenS]
      | cons a l ih =>
        simp only [List.sum_cons, slenS, List.map_cons]
        have : slenS l = (l.map (40 + ·)).sum := rfl
        omega
    exact (hslen _).trans (Nat.le_add_left _ _)
  have hszEq : (reassemble4 P (decode6 P ws)).size = (bodyTo4 (decode6 P ws) P P.length).length := by
    simp [reassemble4, ByteArray.size]
  have htot := hle P.length le_rfl
  omega

/-- Query size cap for every entry in `decode6 P ws` from `plan4OkB P os = true`. -/
theorem tr_caps_of_plan {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) :
    ∀ e ∈ decode6 P ws, e.1.size ≤ queryCap := by
  obtain ⟨_, h0, htail, _⟩ := plan4OkB_facts hplan
  intro e he
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem he
  have hi : i < P.length := by rwa [decode6_length] at hi'
  have hq : Lvm.Replay.qOf (decode6 P ws) i = (decode6 P ws)[i].1 := by
    simp only [Lvm.Replay.qOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  rw [← hq, qOf_size6 P ws hi (Lvm6.Q.hB6 hsz hi)]
  by_cases hi0 : i = 0
  · subst hi0; rw [h0]; decide
  · exact (htail i (by omega) hi).2

/-! ## 3. 4-ary `walk4` `runSeq` Simulation & Stream Split (`VInner4Fast_runSeq_of_walk4`) -/

/-! ### 3.1. Decoded Trace, Answer Bits, and `reassemble4` Byte-Lane Lemmas -/

private theorem plan4OkB_full {P : List PE6} {os : List Open4Q} (h : plan4OkB P os = true) :
    2 ≤ P.length ∧
    P.getD 0 default = ⟨.q0, 7⟩ ∧
    (∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 ∧ (P.getD i default).len ≤ queryCap) ∧
    (∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g → 1 ≤ i ∧ st < i ∧ 32 ≤ (P.getD i default).len) ∧
    (∀ o ∈ os, 2 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ P.length ∧ 0 < o.per ∧ 0 < o.path4 ∧
      o.h = 2 * o.path4 + 6 ∧ o.ce + 4 ≤ o.i0) ∧
    hashedLen6 P ≤ 8 * 2 ^ 16 := by
  obtain ⟨h2, h0, htail, hlen⟩ := plan4OkB_facts h
  simp only [plan4OkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hfsAll⟩, hosAll⟩, _⟩ := h
  refine ⟨h2, h0, htail, fun i hi st g hk => ?_, fun o ho => hosAll o ho, hlen⟩
  have hmem : (P.getD i default, i) ∈ P.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have h1 := hfsAll _ hmem
  simpa only [hk, decide_eq_true_eq] using h1

private theorem take16_of_laneLink4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws) :
    (wordsBytes ws).take 16 = enc64 lane0C ++ enc64 lane1C6 := by
  obtain ⟨h2, h0, _, _, _, _⟩ := plan4OkB_full hplan
  have h2ws : 2 ≤ ws.length := by
    have hge : 48 ≤ hashedLen6 P := by
      have h0e : bOff6 P 1 = 48 := by
        have hlen0 : (lens6 P).take 1 = [7] := by
          cases P with
          | nil => simp at h2
          | cons p0 ps =>
            simp only [List.getD_cons_zero] at h0
            simp [lens6, h0]
        simp only [bOff6, hlen0, Lvm.QLink.slenS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rfl
      have hm := bOff6_mono4 P (by omega : 1 ≤ P.length)
      rw [bOff6_end4, h0e] at hm; exact hm
    have := hlink.size; omega
  have e : ws.take 2 = [ws.getD 0 0, ws.getD 1 0] := by
    rcases ws with _ | ⟨a, _ | ⟨b, ws⟩⟩ <;> simp_all
  rw [show (16 : ℕ) = 8 * 2 from rfl, wordsBytes_take, e, ← hlink.c0, ← hlink.c1]
  rfl

theorem qOf_zero_of_laneLink4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws) :
    Lvm.Replay.qOf (decode6 P ws) 0 = ⟨q0Inner4.toArray⟩ := by
  obtain ⟨h2, h0, _, _, _, _⟩ := plan4OkB_full hplan
  apply Lvm6.Q.ba_of_bl
  change Lvm.Replay.bl (Lvm.Replay.qOf (decode6 P ws) 0) = Lvm.Replay.bl ⟨q0Inner4.toArray⟩
  rw [bl_qOf6 P ws (by omega), h0, Lvm.Replay.bl_mk]
  show ((wordsBytes ws).drop 9).take 7 = q0Inner4
  rw [Lvm.QLink.drop_take_of_take (m := 16) (by omega), take16_of_laneLink4 hplan hlink, Lvm6.Q.first16_6]
  decide

theorem aOf_lanes4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi : i < P.length) :
    (Lvm.Replay.aOf (decode6 P ws) i).toList = wordsBytes ((ws.drop (ansLane6 P i)).take 4) := by
  obtain ⟨h2, h0, htail, _, _, _⟩ := plan4OkB_full hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ j, 1 ≤ j → j < P.length → (P.getD j default).len % 8 = 0 := fun j h1 hj => (htail j h1 hj).1
  rw [aOf_toList6 P ws hi (Lvm6.Q.hB6 hsz hi), ← Lvm.QLink.wordsBytes_slice]
  congr 2
  by_cases hi0 : i = 0
  · subst hi0
    simp only [ansLane6, ↓reduceIte, bOff6, List.take_zero, Lvm.QLink.slenS, List.map_nil, List.sum_nil, h0len]
    rfl
  · have hbm := bOff6_mod8 h0len h2 hmod i hi.le (by omega)
    have hl8 := hmod i (by omega) hi
    simp only [ansLane6, hi0, ↓reduceIte, eLane6]
    omega

theorem aOf_getD4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) {i x : ℕ}
    (hi : i < P.length) (hx : x < 32) :
    (Lvm.Replay.aOf (decode6 P ws) i).toList.getD x 0 = (wordsBytes ws).getD (8 * ansLane6 P i + x) 0 := by
  rw [aOf_lanes4 hplan hsz hi, ← Lvm.QLink.wordsBytes_slice, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem drawN_lanes4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi : i < P.length) :
    Lvm6.Q.drawN (Lvm.Replay.aOf (decode6 P ws) i) =
      Lvm.QLink.lw ws (ansLane6 P i) + 2 ^ 64 * Lvm.QLink.lw ws (ansLane6 P i + 1) := by
  obtain ⟨h2, h0, htail, _, _, _⟩ := plan4OkB_full hplan
  have hb := ansLane6_bound4 (by rw [h0]) h2 (fun j h1 hj => (htail j h1 hj).1) hsz hi
  have hlen : ((ws.drop (ansLane6 P i)).take 4).length = 4 := by simp; omega
  have ha := aOf_lanes4 hplan hsz hi
  have u := fun k hk => Lvm.QLink.u64At_digest hlen ha (k := k) hk
  simp only [Lvm6.Q.drawN]
  rw [show (0 : ℕ) = 8 * 0 from rfl, u 0 (by omega), show (8 : ℕ) = 8 * 1 from rfl, u 1 (by omega)]
  simp only [Lvm.QLink.lw, Lvm.QLink.lw_of_slice (by omega : 0 < 4) (by omega),
    Lvm.QLink.lw_of_slice (by omega : 1 < 4) (by omega), Nat.add_zero]

theorem powLane_lanes4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi : i < P.length) :
    Lvm6.Q.powLane (Lvm.Replay.aOf (decode6 P ws) i) = Lvm.QLink.lw ws (ansLane6 P i + 2) := by
  obtain ⟨h2, h0, htail, _, _, _⟩ := plan4OkB_full hplan
  have hb := ansLane6_bound4 (by rw [h0]) h2 (fun j h1 hj => (htail j h1 hj).1) hsz hi
  have hlen : ((ws.drop (ansLane6 P i)).take 4).length = 4 := by simp; omega
  have ha := aOf_lanes4 hplan hsz hi
  have u := Lvm.QLink.u64At_digest hlen ha (k := 2) (by omega)
  simp only [Lvm6.Q.powLane, Lvm.QLink.lw]
  rw [show (16 : ℕ) = 8 * 2 from rfl, u]
  exact congrArg BitVec.toNat (Lvm.QLink.lw_of_slice (by omega : 2 < 4) (by omega))

theorem answerBits_eq_drawN_powLane (a : Digest) :
    Lvm.answerBits a = Lvm6.Q.drawN a + 2 ^ 128 * Lvm6.Q.powLane a := rfl

theorem drawN_lt_2_128 (a : Digest) : Lvm6.Q.drawN a < 2 ^ 128 := by
  unfold Lvm6.Q.drawN
  have h0 : Lvm.u64At (Lvm.digestBytes a) 0 < 2 ^ 64 := UInt64.toNat_lt_size _
  have h1 : Lvm.u64At (Lvm.digestBytes a) 8 < 2 ^ 64 := UInt64.toNat_lt_size _
  have h128 : (2 ^ 128 : ℕ) = 2 ^ 64 * 2 ^ 64 := by decide
  omega

theorem answerBits_mod_128 (a : Digest) : Lvm.answerBits a % 2 ^ 128 = Lvm6.Q.drawN a := by
  rw [answerBits_eq_drawN_powLane, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (drawN_lt_2_128 a)]

theorem pw_answerBits_iff {g : ℕ} (hg : g ≤ 64) (a : Digest) :
    Lvm6.V.pw g (Lvm.answerBits a) = true ↔ Lvm6.Q.powLane a < 2 ^ (64 - g) := by
  unfold Lvm6.V.pw
  rw [decide_eq_true_eq, answerBits_eq_drawN_powLane]
  have hpow : 2 ^ (192 - g) = 2 ^ 128 * 2 ^ (64 - g) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hd := drawN_lt_2_128 a
  rw [hpow]
  constructor
  · intro hlt
    by_contra hge
    have h1 : 2 ^ 128 * 2 ^ (64 - g) ≤ 2 ^ 128 * Lvm6.Q.powLane a :=
      Nat.mul_le_mul_left _ (Nat.le_of_not_lt hge)
    omega
  · intro hlt
    have h1 : 2 ^ 128 * (Lvm6.Q.powLane a + 1) ≤ 2 ^ 128 * 2 ^ (64 - g) :=
      Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_succ] at h1
    omega

theorem testBit_drawN4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    {e n : ℕ} (he : e < P.length) (hn : n < 128) :
    (Lvm6.Q.drawN (Lvm.Replay.aOf (decode6 P ws) e)).testBit n = ansBit6 P ws e n := by
  rw [drawN_lanes4 hplan hsz he, Lvm6.Q.testBit_two _ _ (Lvm.QLink.lw_lt _ _), ansBit6]
  split_ifs with h1
  · rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, Nat.add_zero]
  · rw [show n / 64 = 1 by omega, show n % 64 = n - 64 by omega]

theorem posList_eq_posL6_4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    {e ht cnt : ℕ} (he : e < P.length) (hfit : cnt * ht ≤ 128) :
    Lvm6.V.posList ht cnt (Lvm6.Q.drawN (Lvm.Replay.aOf (decode6 P ws) e)) =
      (List.range cnt).map fun j => posL6 P ws e (j * ht) ht := by
  unfold Lvm6.V.posList
  apply List.map_congr_left
  intro j hj
  have hjc := List.mem_range.mp hj
  have hmul : j * ht + ht ≤ cnt * ht := by
    have : (j + 1) * ht ≤ cnt * ht := Nat.mul_le_mul_right ht hjc
    rwa [Nat.add_mul, Nat.one_mul] at this
  exact (Lvm6.Q.posL6_eq P ws _ e (j * ht) ht fun n hn1 hn2 =>
    (testBit_drawN4 hplan hsz he (by omega)).symm).symm

theorem bodyTo4_append_drop (tr : Trace) (P : List PE6) :
    ∀ k ≤ P.length, ∃ rest, bodyTo4 tr P P.length = bodyTo4 tr P k ++ rest := by
  intro k hk
  have h : ∀ d, k + d ≤ P.length → ∃ rest, bodyTo4 tr P (k + d) = bodyTo4 tr P k ++ rest := by
    intro d
    induction d with
    | zero => intro _; exact ⟨[], by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨r, hr⟩ := ih (by omega)
      exact ⟨r ++ contrib4 tr (k + d) (P.getD (k + d) default), by
        rw [show k + (d + 1) = (k + d) + 1 by omega, bodyTo4_succ, hr, List.append_assoc]⟩
  have h1 := h (P.length - k) (by omega)
  rwa [show k + (P.length - k) = P.length by omega] at h1

theorem bodyTo4_at (tr : Trace) (P : List PE6) {k : ℕ} (hk : k < P.length) :
    ∃ rest, bodyTo4 tr P P.length = bodyTo4 tr P k ++ contrib4 tr k (P.getD k default) ++ rest := by
  obtain ⟨rest, hrest⟩ := bodyTo4_append_drop tr P (k + 1) (by omega)
  rw [bodyTo4_succ] at hrest
  exact ⟨rest, hrest⟩

theorem bodyTo4_len_le_size (tr : Trace) (P : List PE6) {k : ℕ} (hk : k ≤ P.length) :
    (bodyTo4 tr P k).length ≤ (reassemble4 P tr).size := by
  obtain ⟨rest, hr⟩ := bodyTo4_append_drop tr P k hk
  have hsz : (reassemble4 P tr).size = (bodyTo4 tr P P.length).length := by simp [reassemble4, ByteArray.size]
  rw [hsz, hr, List.length_append]; omega

theorem extract_reassemble4_at (tr : Trace) (P : List PE6) {k : ℕ} (hk : k < P.length) :
    (reassemble4 P tr).extract (bodyTo4 tr P k).length
      ((bodyTo4 tr P k).length + (Link4.contrib4 tr k (P.getD k default)).length) =
      ⟨(Link4.contrib4 tr k (P.getD k default)).toArray⟩ := by
  obtain ⟨rest, hr⟩ := bodyTo4_at tr P hk
  apply Lvm6.Q.ba_of_bl
  change Lvm.Replay.bl _ = Lvm.Replay.bl _
  rw [Lvm.Replay.bl_mk]
  refine Lvm6.Q.bl_extract_body (c := Link4.contrib4 tr k (P.getD k default)) (rest := rest) ?_ rfl
  rw [reassemble4, Lvm.Replay.bl_mk, hr, List.append_assoc, List.drop_left]

theorem extract_reassemble4_sub (tr : Trace) (P : List PE6) {k a len : ℕ} (hk : k < P.length)
    (hsub : a + len ≤ (Link4.contrib4 tr k (P.getD k default)).length) :
    Lvm.Replay.bl ((reassemble4 P tr).extract ((bodyTo4 tr P k).length + a) ((bodyTo4 tr P k).length + a + len)) =
      ((Link4.contrib4 tr k (P.getD k default)).drop a).take len := by
  obtain ⟨rest, hr⟩ := bodyTo4_at tr P hk
  have hdrop : (Lvm.Replay.bl (reassemble4 P tr)).drop ((bodyTo4 tr P k).length + a) =
      ((Link4.contrib4 tr k (P.getD k default)).drop a).take len ++
        (((Link4.contrib4 tr k (P.getD k default)).drop a).drop len ++ rest) := by
    rw [reassemble4, Lvm.Replay.bl_mk, hr, List.append_assoc, ← List.drop_drop, List.drop_left,
      List.drop_append_of_le_length (by omega), ← List.append_assoc, List.take_append_drop]
  exact Lvm6.Q.bl_extract_body hdrop (by rw [List.length_take, List.length_drop]; omega)

theorem extract_zero_empty (π : ByteArray) (a : ℕ) : π.extract a (a + 0) = ByteArray.empty := by
  apply Lvm6.Q.ba_of_bl
  change Lvm.Replay.bl (π.extract a (a + 0)) = Lvm.Replay.bl ByteArray.empty
  have h := Lvm6.Q.bl_extract_body (π := π) (a := a) (c := []) (rest := (Lvm.Replay.bl π).drop a)
    (by simp) rfl
  simpa using h

theorem extract_append_extract (π : ByteArray) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ π.size) :
    π.extract a b ++ π.extract b c = π.extract a c := by
  apply Lvm6.Q.ba_of_bl
  change Lvm.Replay.bl (π.extract a b ++ π.extract b c) = Lvm.Replay.bl (π.extract a c)
  have h1 := Lvm6.Q.bl_extract_body (π := π) (a := a) (n := b - a)
    (c := ((Lvm.Replay.bl π).drop a).take (b - a))
    (rest := ((Lvm.Replay.bl π).drop a).drop (b - a)) (by simp)
    (by rw [List.length_take, List.length_drop, Lvm6.Q.bl_size]; omega)
  have h2 := Lvm6.Q.bl_extract_body (π := π) (a := b) (n := c - b)
    (c := ((Lvm.Replay.bl π).drop b).take (c - b))
    (rest := ((Lvm.Replay.bl π).drop b).drop (c - b)) (by simp)
    (by rw [List.length_take, List.length_drop, Lvm6.Q.bl_size]; omega)
  have h3 := Lvm6.Q.bl_extract_body (π := π) (a := a) (n := c - a)
    (c := ((Lvm.Replay.bl π).drop a).take (c - a))
    (rest := ((Lvm.Replay.bl π).drop a).drop (c - a)) (by simp)
    (by rw [List.length_take, List.length_drop, Lvm6.Q.bl_size]; omega)
  rw [show a + (b - a) = b by omega] at h1
  rw [show b + (c - b) = c by omega] at h2
  rw [show a + (c - a) = c by omega] at h3
  rw [Lvm.Replay.bl_append, h1, h2, h3]
  have hca : c - a = (b - a) + (c - b) := by omega
  rw [hca, List.take_add, List.drop_drop, show a + (b - a) = b by omega]

theorem contrib4_fs_len {P : List PE6} {ws : List Word}
    (hsz : hashedLen6 P ≤ 8 * ws.length) {i st g : ℕ} (hi : i < P.length)
    (hk : (P.getD i default).k = .fs st g) :
    (Link4.contrib4 (decode6 P ws) i (P.getD i default)).length = (P.getD i default).len - 32 := by
  have he : P.getD i default = ⟨.fs st g, (P.getD i default).len⟩ := by cases h : P.getD i default; simp_all
  rw [he, Link4.contrib4, List.length_drop, Lvm6.Q.bl_size, qOf_size6 P ws hi (Lvm6.Q.hB6 hsz hi), he]

theorem qOf_fs_eq4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws) {i st g : ℕ}
    (hi : i < P.length) (hk : (P.getD i default).k = .fs st g) :
    let tr := decode6 P ws
    let π := reassemble4 P tr
    Lvm.Replay.qOf tr i = Lvm.digestBytes (Lvm.Replay.aOf tr st) ++
      π.extract (bodyTo4 tr P i).length ((bodyTo4 tr P i).length + ((P.getD i default).len - 32)) := by
  obtain ⟨h2, h0, htail, hfs, _, _⟩ := plan4OkB_full hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ j, 1 ≤ j → j < P.length → (P.getD j default).len % 8 = 0 := fun j h1 hj => (htail j h1 hj).1
  obtain ⟨h1i, hsti, h32i⟩ := hfs i hi st g hk
  have hsz := hlink.size
  have hlenC := contrib4_fs_len hsz hi hk
  have hext := extract_reassemble4_at (decode6 P ws) P hi
  rw [hlenC] at hext
  dsimp only
  rw [hext]
  apply Lvm6.Q.ba_of_bl
  change Lvm.Replay.bl _ = Lvm.Replay.bl _
  rw [Lvm.Replay.bl_append, Lvm.Replay.bl_mk]
  have hdig : Lvm.Replay.bl (Lvm.digestBytes (Lvm.Replay.aOf (decode6 P ws) st)) =
      (Lvm.Replay.aOf (decode6 P ws) st).toList := rfl
  have hdrop : Link4.contrib4 (decode6 P ws) i (P.getD i default) = (Lvm.Replay.bl (Lvm.Replay.qOf (decode6 P ws) i)).drop 32 := by
    have he : P.getD i default = ⟨.fs st g, (P.getD i default).len⟩ := by cases h : P.getD i default; simp_all
    conv_lhs => rw [he, Link4.contrib4]
  have htake : (Lvm.Replay.bl (Lvm.Replay.qOf (decode6 P ws) i)).take 32 = (Lvm.Replay.aOf (decode6 P ws) st).toList := by
    rw [aOf_lanes4 hplan hsz (by omega), bl_qOf6 P ws hi, List.take_take, Nat.min_eq_left h32i,
      show (32 : ℕ) = 8 * 4 from rfl]
    have hbm := bOff6_mod8 h0len h2 hmod i hi.le h1i
    rw [show bOff6 P i + 8 = 8 * (eLane6 P i + 1) by simp only [eLane6]; omega,
      Lvm.QLink.wordsBytes_slice]
    congr 1
    have hbi := eLane6_bound4 h0len h2 hmod hsz h1i hi
    have hba := ansLane6_bound4 h0len h2 hmod hsz (show st < P.length by omega)
    exact Lvm.QLink.slice_eq (by omega) hba (hlink.fsLen i hi st g hk).2
  rw [hdig, hdrop, ← htake]
  exact (List.take_append_drop 32 (Lvm.Replay.bl (Lvm.Replay.qOf (decode6 P ws) i))).symm

theorem pi_getD4 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length) {i st g y : ℕ}
    (hi : i < P.length) (hk : (P.getD i default).k = .fs st g) (hy : 32 + y < (P.getD i default).len) :
    (Lvm.Replay.bl (reassemble4 P (decode6 P ws))).getD ((bodyTo4 (decode6 P ws) P i).length + y) 0 =
      (wordsBytes ws).getD (8 * eLane6 P i + 40 + y) 0 := by
  obtain ⟨h2, h0, htail, hfs, _, _⟩ := plan4OkB_full hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ j, 1 ≤ j → j < P.length → (P.getD j default).len % 8 = 0 := fun j h1 hj => (htail j h1 hj).1
  obtain ⟨h1i, _, _⟩ := hfs i hi st g hk
  obtain ⟨rest, hr⟩ := bodyTo4_at (decode6 P ws) P hi
  have hc : Link4.contrib4 (decode6 P ws) i (P.getD i default) = (Lvm.Replay.bl (Lvm.Replay.qOf (decode6 P ws) i)).drop 32 := by
    have he : P.getD i default = ⟨.fs st g, (P.getD i default).len⟩ := by cases h : P.getD i default; simp_all
    conv_lhs => rw [he, Link4.contrib4]
  have hlenC : y < (Link4.contrib4 (decode6 P ws) i (P.getD i default)).length := by
    rw [contrib4_fs_len hsz hi hk]; omega
  rw [reassemble4, Lvm.Replay.bl_mk, hr, List.append_assoc,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hlenC, hc, bl_qOf6 P ws hi,
    List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take_of_lt (by omega),
    List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  have hbm := bOff6_mod8 h0len h2 hmod i hi.le h1i
  congr 1; simp only [eLane6]; omega

/-! ### 3.2. Stream-Word `EvM` Bridges (PT-28 Clean, Zero Legacy Imports) -/

private theorem wordsBytes_getD4 {ws : List Word} {j i : ℕ} (hj : j < ws.length) (hi : i < 8) :
    (wordsBytes ws).getD (8 * j + i) 0 = (wordBytes (ws.getD j 0)).getD i 0 := by
  rw [← Lvm.VEq.getD_drop_bytes, Lvm.QLink.wordsBytes_drop, List.drop_eq_getElem_cons hj,
    Lvm.QLink.wordsBytes_cons, List.getD_append _ _ _ _ (by rw [wordBytes_length]; exact hi),
    List.getD_eq_getElem ws 0 hj]

private theorem kOf_lane4 {ws : List Word} {j : ℕ} (hj : j < ws.length) {l : List UInt8}
    (h : ∀ i < 8, l.getD i 0 = (wordsBytes ws).getD (8 * j + i) 0) :
    Lvm.FS.kOfBytes l = FK.toBF64 (laneK ws j) := by
  apply BF64.ext
  apply BitVec.eq_of_toNat_eq
  rw [Lvm.VEq.toNat_kOfBytes]
  have hb : ∀ i : Fin 8, (l.getD i 0).toNat = (ws.getD j 0).toNat / 256 ^ (i : ℕ) % 256 := fun i => by
    rw [h i i.isLt, wordsBytes_getD4 hj i.isLt, ← ofLE_wordBytes, ofLE_div_mod]
  simp only [hb]
  show _ = (ws.getD j 0).toNat
  have hx := (ws.getD j 0).isLt
  generalize (ws.getD j 0).toNat = x at hx ⊢
  simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; omega

private theorem limb_lane4 {M : Mem} {ws : List Word} (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {B : List UInt8} {a : ℕ} (l : Fin 3) (ha : a + l < ws.length)
    (h : ∀ i < 8, B.getD (8 * l + i) 0 = (wordsBytes ws).getD (8 * (a + l) + i) 0) :
    (Lvm.FS.eOfBytes B).limb l = lk M (a + l) := by
  rw [Lvm6.V.limb_eOfBytes, lk, hM _ ha]
  exact kOf_lane4 ha fun i hi => by rw [Lvm.VEq.getD_drop_bytes]; exact h i hi

theorem evm_e4 {M : Mem} {ws : List Word} (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {a : ℕ} (ha : a + 2 ≤ ws.length) {B : List UInt8}
    (h : ∀ i < 16, B.getD i 0 = (wordsBytes ws).getD (8 * a + i) 0) :
    EvM M (.e a) (.read (Lvm.FS.eOfBytes B)) := by
  have h0 := limb_lane4 hM (B := B) (a := a) 0 (by simp; omega) fun i hi => by
    simpa using h i (by omega)
  have h1 := limb_lane4 hM (B := B) (a := a) 1 (by simp; omega) fun i hi => by
    have := h (8 + i) (by omega)
    simp only [Fin.val_one]; rw [show 8 * (a + 1) + i = 8 * a + (8 + i) by ring]; simpa using this
  simp only [Fin.val_zero, Nat.add_zero, Fin.val_one] at h0 h1
  show LeanVM.Parameters.e2OfE _ = ev2 M (ld2 a)
  rw [ev2_ld2]
  exact congrArg₂ (fun x y => (⟨x, y⟩ : E2)) h0 h1

theorem evm_k4 {M : Mem} {ws : List Word} (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {a : ℕ} (ha : a < ws.length) {B : List UInt8}
    (h : ∀ i < 8, B.getD i 0 = (wordsBytes ws).getD (8 * a + i) 0) :
    EvM M (.k a) (.read (Lvm.FS.eOfBytes B)) := by
  have h0 := limb_lane4 hM (B := B) (a := a) 0 (by simpa using ha) fun i hi => by
    simpa using h i hi
  simp only [Fin.val_zero, Nat.add_zero] at h0
  exact h0

theorem evm_d4 {M : Mem} {ws : List Word} (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {a g : ℕ} (ha : a + 3 ≤ ws.length) {B : List UInt8}
    (h : ∀ i < 24, B.getD i 0 = (wordsBytes ws).getD (8 * a + i) 0) :
    EvM M (.d a g) (.sample (Lvm.FS.eOfBytes B)) := by
  have hl : ∀ l : Fin 3, (Lvm.FS.eOfBytes B).limb l = lk M (a + l) := fun l =>
    limb_lane4 hM l (by have := l.isLt; omega) fun i hi => by
      have := h (8 * l + i) (by have := l.isLt; omega)
      rw [this]; congr 1; ring
  exact ⟨by simpa using hl 0, by simpa using hl 1, by simpa using hl 2⟩

/-! ### 3.3. Public 4-ary Plan Walker (`WS4Sim`, `walkPlan4Sim`, `schedOk4B`) & `walkA4` Bridge -/

structure WS4Sim where
  i    : ℕ
  st   : ℕ
  buf  : ℕ
  caps : List (ℕ × ℕ)
  pd0  : ℕ
  deriving DecidableEq, Inhabited

def stepPlan4 (L : List Lev4) (w : WS4Sim) : Item4 → List PE6 × WS4Sim
  | .E k => ([], { w with buf := w.buf + 16 * k })
  | .K k => ([], { w with buf := w.buf + 8 * k })
  | .cap4 idx =>
    let i0 := w.i
    ([⟨.fs w.st 0, 32 + w.buf + 32 * capChunkRoots4⟩,
      ⟨.fs (i0 + 0) 0, capChunkQueryBytes4⟩,
      ⟨.fs (i0 + 1) 0, capChunkQueryBytes4⟩,
      ⟨.fs (i0 + 2) 0, capChunkQueryBytes4⟩],
     { w with i := i0 + 4, st := i0 + 3, buf := 0, caps := (idx, i0) :: w.caps })
  | .G g =>
    ([⟨.fs w.st g, 32 + w.buf + 8⟩], { w with i := w.i + 1, st := w.i, buf := 0 })
  | .D 0 => ([], w)
  | .D (k + 1) =>
    let i0 := w.i
    (⟨.fs w.st 0, 32 + w.buf⟩ :: (List.range k).map (fun j => ⟨.fs (i0 + j) 0, 32⟩),
     { w with i := i0 + k + 1, st := i0 + k, buf := 0 })
  | .B =>
    ([⟨.fs w.st 0, 32 + w.buf⟩], { w with i := w.i + 1, st := w.i, buf := 0 })
  | .pos idx g =>
    let l := L.getD idx default
    let d := l.draws
    let i0 := w.i
    (⟨.fs w.st g, 32 + w.buf + 8⟩ :: (List.range (d - 1)).map (fun j => ⟨.fs (i0 + j) 0, 32⟩),
     { w with i := i0 + d, st := i0 + d - 1, buf := 0, pd0 := i0 })
  | .open4 idx =>
    let l := L.getD idx default
    let p4 := l.path4
    let ce := (w.caps.find? (·.1 == idx)).map Prod.snd |>.getD 0
    ((List.range l.nOpen).flatMap fun j =>
        ⟨.leaf, l.leafB⟩ :: (List.range p4).map fun lvl =>
          ⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
            (if lvl + 1 = p4 then some (ce, 32, 2 * p4) else none), nodePayloadBytes4W⟩,
     { w with i := w.i + l.nOpen * (1 + p4) })

def walkPlan4Sim (L : List Lev4) : WS4Sim → List Item4 → List PE6 × WS4Sim
  | w, [] => ([], w)
  | w, it :: r =>
    let (es, w') := stepPlan4 L w it
    let (es2, w2) := walkPlan4Sim L w' r
    (es ++ es2, w2)

theorem walkPlan4Sim_append (L : List Lev4) :
    ∀ (a b : List Item4) (w : WS4Sim),
      walkPlan4Sim L w (a ++ b) =
        ((walkPlan4Sim L w a).1 ++ (walkPlan4Sim L (walkPlan4Sim L w a).2 b).1,
         (walkPlan4Sim L (walkPlan4Sim L w a).2 b).2)
  | [], b, w => by simp [walkPlan4Sim]
  | it :: a, b, w => by
    simp only [List.cons_append, walkPlan4Sim, walkPlan4Sim_append L a b, List.append_assoc]

/-- Exact stream word lane at walk state `w`. -/
def laneW4 (P : List PE6) (w : WS4Sim) : ℕ := eLane6 P w.i + 5 + w.buf / 8

/-- O(N) static schedule-alignment checker guaranteeing every `cap4`/`D`/`pos`/`open4` precondition. -/
def schedOk4B (L : List Lev4) (os : List Open4Q) : WS4Sim → ℕ → ℕ → Option ℕ → List Item4 → Bool
  | w, _, _, _, [] => w.buf == 0
  | w, capCnt, openIdx, lastPos, it :: r =>
    let w' := (stepPlan4 L w it).2
    match it with
    | .E _ | .K _ => schedOk4B L os w' capCnt openIdx lastPos r
    | .cap4 idx =>
      let l := L.getD idx default
      (w.buf == 0) && (idx == capCnt) && (l.lv == capLog4) && decide (idx < L.length) &&
      schedOk4B L os w' (capCnt + 1) openIdx lastPos r
    | .G g => decide (g ≤ 64) && schedOk4B L os w' capCnt openIdx lastPos r
    | .D k => (w.buf == 0) && decide (1 ≤ k) && schedOk4B L os w' capCnt openIdx lastPos r
    | .B => schedOk4B L os w' capCnt openIdx lastPos r
    | .pos idx g =>
      let l := L.getD idx default
      decide (g ≤ 64 ∧ 1 ≤ l.draws ∧ 0 < l.per ∧ l.per * l.ht ≤ 128 ∧
        (l.draws - 1) * l.per < l.nOpen ∧ l.nOpen ≤ l.draws * l.per) &&
      schedOk4B L os w' capCnt openIdx (some idx) r
    | .open4 idx =>
      let l := L.getD idx default
      let o := os.getD openIdx default
      let ce := (w.caps.find? (·.1 == idx)).map Prod.snd |>.getD 0
      (w.buf == 0) && (lastPos == some idx) &&
      decide (idx < capCnt ∧ openIdx < os.length ∧
        o = ⟨w.i, l.nOpen, l.leafB, l.path4, l.ht, w.pd0, l.per, ce⟩ ∧
        1 ≤ l.path4 ∧ l.ht = 2 * l.path4 + 6 ∧ l.lv = capLog4 ∧ l.leafB % 8 = 0 ∧
        w.pd0 + l.draws ≤ w.i ∧ l.per * l.ht ≤ 128 ∧ l.nOpen ≤ l.draws * l.per ∧
        (w.caps.find? (·.1 == idx)).isSome) &&
      schedOk4B L os w' capCnt (openIdx + 1) lastPos r

/-- State transition of `schedOk4B` (`(capCnt, openIdx, lastPos)` after `its`). -/
def stepMeta4 (capCnt openIdx : ℕ) (lastPos : Option ℕ) : Item4 → ℕ × ℕ × Option ℕ
  | .cap4 _ => (capCnt + 1, openIdx, lastPos)
  | .pos idx _ => (capCnt, openIdx, some idx)
  | .open4 _ => (capCnt, openIdx + 1, lastPos)
  | _ => (capCnt, openIdx, lastPos)

def walkMeta4 : ℕ → ℕ → Option ℕ → List Item4 → ℕ × ℕ × Option ℕ
  | c, o, lp, [] => (c, o, lp)
  | c, o, lp, it :: r =>
    let m := stepMeta4 c o lp it
    walkMeta4 m.1 m.2.1 m.2.2 r

theorem stepPlan4_len_eq (L : List Lev4) (w : WS4Sim) (it : Item4) :
    (stepPlan4 L w it).1.length = Shape4.queriesI4 L it ∧
    (stepPlan4 L w it).2.i = w.i + (stepPlan4 L w it).1.length := by
  cases it with
  | E k => simp [stepPlan4, Shape4.queriesI4]
  | K k => simp [stepPlan4, Shape4.queriesI4]
  | cap4 idx =>
    simp [stepPlan4, Shape4.queriesI4, capChunkCount4, capRoots4, capChunkRoots4, capLog4]
  | G g => simp [stepPlan4, Shape4.queriesI4]
  | D k =>
    cases k with
    | zero => simp [stepPlan4, Shape4.queriesI4]
    | succ k => simp [stepPlan4, Shape4.queriesI4]; omega
  | B => simp [stepPlan4, Shape4.queriesI4]
  | pos idx g =>
    have hpos : 1 ≤ (L.getD idx default).draws := by unfold Lev4.draws; omega
    simp only [stepPlan4, Shape4.queriesI4, List.length_cons, List.length_map, List.length_range]
    exact ⟨by omega, by omega⟩
  | open4 idx =>
    simp only [stepPlan4, Shape4.queriesI4, List.length_flatMap, List.length_cons, List.length_map,
      List.length_range]
    have hs : ((List.range (L.getD idx default).nOpen).map fun _ => (L.getD idx default).path4 + 1).sum =
        (L.getD idx default).nOpen * (1 + (L.getD idx default).path4) := by
      rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; ring
    exact ⟨hs, by rw [hs]⟩

/-- Lookahead: if `w.buf > 0` and `schedOk4B` holds, the next plan entry is `.fs` holding `w.buf` bytes. -/
theorem first_fs4 {L : List Lev4} {os : List Open4Q} :
    ∀ (R : List Item4) (w : WS4Sim) (c o : ℕ) (lp : Option ℕ),
      schedOk4B L os w c o lp R = true → 0 < w.buf →
      ∃ st g len es, (walkPlan4Sim L w R).1 = ⟨.fs st g, len⟩ :: es ∧ 32 + w.buf ≤ len
  | [], w, _, _, _, hok, hb => by simp [schedOk4B] at hok; omega
  | it :: R, w, c, o, lp, hok, hb => by
    cases it with
    | E k =>
      obtain ⟨st, g, len, es, he, hl⟩ := first_fs4 R { w with buf := w.buf + 16 * k } c o lp hok (by dsimp only; omega)
      dsimp only at hl
      exact ⟨st, g, len, es, by simpa [walkPlan4Sim, stepPlan4] using he, by omega⟩
    | K k =>
      obtain ⟨st, g, len, es, he, hl⟩ := first_fs4 R { w with buf := w.buf + 8 * k } c o lp hok (by dsimp only; omega)
      dsimp only at hl
      exact ⟨st, g, len, es, by simpa [walkPlan4Sim, stepPlan4] using he, by omega⟩
    | cap4 idx =>
      simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq] at hok; omega
    | G g => exact ⟨w.st, g, 32 + w.buf + 8, _, rfl, by omega⟩
    | D k =>
      simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq] at hok; omega
    | B => exact ⟨w.st, 0, 32 + w.buf, _, rfl, le_rfl⟩
    | pos idx g => exact ⟨w.st, g, 32 + w.buf + 8, _, rfl, by omega⟩
    | open4 idx =>
      simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq] at hok; omega

/-- Algebraic proof that `walkA4` produces `laneW4 P w_k` at every item `k` of `s`! -/
theorem walkA4_eq_laneW4 {P : List PE6} {os : List Open4Q} {L : List Lev4}
    (hplan : plan4OkB P os = true) :
    ∀ (s : List Item4) (w : WS4Sim) (capCnt openIdx : ℕ) (lastPos : Option ℕ),
      2 ≤ w.i → w.buf % 8 = 0 → P.drop w.i = (walkPlan4Sim L w s).1 →
      schedOk4B L os w capCnt openIdx lastPos s = true →
      ∀ k < s.length,
        (walkA4 L s ((lens6 P).drop w.i) (laneW4 P w) (bOff6 P w.i)).getD k 0 =
          laneW4 P (walkPlan4Sim L w (s.take k)).2
  | [], _, _, _, _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | it :: s, w, capCnt, openIdx, lastPos, h2, h8, hdrop, hok, k, hk => by
    cases k with
    | zero => simp [walkA4, walkPlan4Sim]
    | succ k' =>
      have hk' : k' < s.length := by simp at hk; omega
      have hStepLen := stepPlan4_len_eq L w it
      have hdrop' : P.drop (stepPlan4 L w it).2.i = (walkPlan4Sim L (stepPlan4 L w it).2 s).1 := by
        rw [hStepLen.2, ← List.drop_drop, hdrop, walkPlan4Sim, List.drop_left]
      have hbufMod : (stepPlan4 L w it).2.buf % 8 = 0 := by
        cases it with
        | D m => cases m <;> simp [stepPlan4] <;> omega
        | _ => simp [stepPlan4] <;> omega
      have hok' : schedOk4B L os (stepPlan4 L w it).2
          (stepMeta4 capCnt openIdx lastPos it).1
          (stepMeta4 capCnt openIdx lastPos it).2.1
          (stepMeta4 capCnt openIdx lastPos it).2.2 s = true := by
        cases it <;> simp only [schedOk4B, stepMeta4, Bool.and_eq_true] at hok ⊢
        all_goals first | exact hok | exact hok.2
      have hrec := walkA4_eq_laneW4 hplan s (stepPlan4 L w it).2 _ _ _ (by have := hStepLen.2; omega)
        hbufMod hdrop' hok' k' hk'
      have htake : (walkPlan4Sim L w ((it :: s).take (k' + 1))).2 =
          (walkPlan4Sim L (stepPlan4 L w it).2 (s.take k')).2 := rfl
      rw [htake, ← hrec]
      have hOffGen : ∀ n : ℕ, bOff6 P w.i + slenS (((lens6 P).drop w.i).take n) = bOff6 P (w.i + n) := fun n => by
        rw [bOff6, bOff6, Nat.add_assoc, ← slenS_append4, ← List.take_add]
      cases it with
      | E m =>
        have hlane : layStep4 L (.E m) (laneW4 P w) = laneW4 P (stepPlan4 L w (.E m)).2 := by
          simp only [layStep4, laneW4, stepPlan4]; omega
        simp only [walkA4, List.getD_cons_succ, stepPlan4, hlane]
      | K m =>
        have hlane : layStep4 L (.K m) (laneW4 P w) = laneW4 P (stepPlan4 L w (.K m)).2 := by
          simp only [layStep4, laneW4, stepPlan4]; omega
        simp only [walkA4, List.getD_cons_succ, stepPlan4, hlane]
      | cap4 idx =>
        have hw2i : (stepPlan4 L w (.cap4 idx)).2.i = w.i + Shape4.queriesI4 L (.cap4 idx) := by rw [hStepLen.2, hStepLen.1]
        have hlane : bOff6 P (stepPlan4 L w (.cap4 idx)).2.i / 8 + 5 = laneW4 P (stepPlan4 L w (.cap4 idx)).2 := by
          unfold laneW4 eLane6; rw [show (stepPlan4 L w (.cap4 idx)).2.buf = 0 from rfl]
        simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]
      | G g =>
        have hw2i : (stepPlan4 L w (.G g)).2.i = w.i + Shape4.queriesI4 L (.G g) := by rw [hStepLen.2, hStepLen.1]
        have hlane : bOff6 P (stepPlan4 L w (.G g)).2.i / 8 + 5 = laneW4 P (stepPlan4 L w (.G g)).2 := by
          unfold laneW4 eLane6; rw [show (stepPlan4 L w (.G g)).2.buf = 0 from rfl]
        simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]
      | D m =>
        simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        cases m with
        | zero => omega
        | succ m' =>
          have hw2i : (stepPlan4 L w (.D (m' + 1))).2.i = w.i + Shape4.queriesI4 L (.D (m' + 1)) := by rw [hStepLen.2, hStepLen.1]
          have hlane : bOff6 P (stepPlan4 L w (.D (m' + 1))).2.i / 8 + 5 = laneW4 P (stepPlan4 L w (.D (m' + 1))).2 := by
            unfold laneW4 eLane6; rw [show (stepPlan4 L w (.D (m' + 1))).2.buf = 0 from rfl]
          simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]
      | B =>
        have hw2i : (stepPlan4 L w .B).2.i = w.i + Shape4.queriesI4 L .B := by rw [hStepLen.2, hStepLen.1]
        have hlane : bOff6 P (stepPlan4 L w .B).2.i / 8 + 5 = laneW4 P (stepPlan4 L w .B).2 := by
          unfold laneW4 eLane6; rw [show (stepPlan4 L w .B).2.buf = 0 from rfl]
        simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]
      | pos idx g =>
        have hw2i : (stepPlan4 L w (.pos idx g)).2.i = w.i + Shape4.queriesI4 L (.pos idx g) := by rw [hStepLen.2, hStepLen.1]
        have hlane : bOff6 P (stepPlan4 L w (.pos idx g)).2.i / 8 + 5 = laneW4 P (stepPlan4 L w (.pos idx g)).2 := by
          unfold laneW4 eLane6; rw [show (stepPlan4 L w (.pos idx g)).2.buf = 0 from rfl]
        simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]
      | open4 idx =>
        simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq] at hok
        have hbuf0 : w.buf = 0 := hok.1.1.1
        have hw2i : (stepPlan4 L w (.open4 idx)).2.i = w.i + Shape4.queriesI4 L (.open4 idx) := by rw [hStepLen.2, hStepLen.1]
        have hlane : bOff6 P (stepPlan4 L w (.open4 idx)).2.i / 8 + 5 = laneW4 P (stepPlan4 L w (.open4 idx)).2 := by
          unfold laneW4 eLane6; rw [show (stepPlan4 L w (.open4 idx)).2.buf = 0 from hbuf0]
        simp only [walkA4, List.getD_cons_succ, hOffGen, List.drop_drop, ← hw2i, hlane]

/-- **Kernel-verified static plan/schedule alignment** for `Leaf4_t8` and `Pure4_t7` (O(N), `< 1s`). -/
theorem plans4_sched_static :
    planLeaf4_t8.drop 2 = (walkPlan4Sim PLeaf4_t8.levels ⟨2, 1, 0, [], 0⟩ schedLeaf4_t8).1 ∧
    schedOk4B PLeaf4_t8.levels opensLeaf4_t8 ⟨2, 1, 0, [], 0⟩ 0 0 none schedLeaf4_t8 = true ∧
    planPure4_t7.drop 2 = (walkPlan4Sim levsPure4_t7 ⟨2, 1, 0, [], 0⟩ schedPure4_t7).1 ∧
    schedOk4B levsPure4_t7 opensPure4_t7 ⟨2, 1, 0, [], 0⟩ 0 0 none schedPure4_t7 = true := by
  decide +kernel

/-! ### 3.4. `walk4` `runSeq` Simulation & Stream Split -/

/-- Exact invariant between `WS4Sim` and `NS4` during `walk4` replay on `(decode6 P ws, reassemble4 P (decode6 P ws))`. -/
def Inv4 (P : List PE6) (os : List Open4Q) (L : List Lev4) (ws : List Word)
    (w : WS4Sim) (capCnt openIdx : ℕ) (lastPos : Option ℕ) (ns : NS4) (R : List Item4) : Prop :=
  let tr := decode6 P ws
  let π := reassemble4 P tr
  2 ≤ w.i ∧ w.i ≤ P.length ∧ w.st < w.i ∧ w.buf % 8 = 0 ∧
  ns.off = (bodyTo4 tr P w.i).length + w.buf ∧
  ns.off ≤ π.size ∧
  ns.st = Lvm.Replay.aOf tr w.st ∧
  ns.buf = π.extract (bodyTo4 tr P w.i).length ((bodyTo4 tr P w.i).length + w.buf) ∧
  ns.caps.length = capCnt ∧
  (∀ c < capCnt, ∃ ce, w.caps.find? (·.1 == c) = some (c, ce) ∧ 2 ≤ ce ∧ ce + 4 ≤ w.i ∧
    let l := L.getD c default
    ns.caps[c]? = some ((bodyTo4 tr P ce).length, l.ht, l.lv, l.leafB) ∧
    (∀ m < 4, ∃ st', P.getD (ce + m) default = ⟨.fs st' 0, capChunkQueryBytes4⟩)) ∧
  (∀ idx, lastPos = some idx →
    let l := L.getD idx default
    ns.ps = (List.range l.nOpen).map fun j => posL6 P ws (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht) ∧
  P.drop w.i = (walkPlan4Sim L w R).1 ∧
  schedOk4B L os w capCnt openIdx lastPos R = true

private theorem drop_getD_eq {α : Type} [Inhabited α] {P es rest : List α} {n j : ℕ}
    (h : P.drop n = es ++ rest) (hj : j < es.length) :
    n + j < P.length ∧ P.getD (n + j) default = es.getD j default := by
  have h0 : (P.drop n)[j]? = some es[j] := by
    rw [h, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  rw [List.getElem?_drop] at h0
  refine ⟨(List.getElem?_eq_some_iff.mp h0).1, ?_⟩
  rw [List.getD_eq_getElem?_getD, h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

private theorem trace_split_drop {tr : Trace} {i n : ℕ} (_hin : i + n ≤ tr.length) :
    tr.drop i = (tr.drop i).take n ++ tr.drop (i + n) := by
  conv_lhs => rw [← List.take_append_drop n (tr.drop i)]
  rw [List.drop_drop, Nat.add_comm]

private theorem trace_drop_cons {tr : Trace} {i : ℕ} (hi : i < tr.length) :
    tr.drop i = (Lvm.Replay.qOf tr i, Lvm.Replay.aOf tr i) :: tr.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi]
  congr 1
  simp only [Lvm.Replay.qOf, Lvm.Replay.aOf, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

private theorem rdStep4_rep_runSeq (π : ByteArray) (w : ℕ) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool) (rest : Trace),
      ns.off + w * m ≤ π.size →
      ns.buf = π.extract (ns.off - ns.buf.size) ns.off →
      ns.buf.size ≤ ns.off →
      (repStep4 (rdStep4 π w) m ns k).runSeq rest =
        (k { ns with
          off := ns.off + w * m
          buf := π.extract (ns.off - ns.buf.size) (ns.off + w * m)
          acc := ((List.range m).map fun j => NV4.rd (ns.off + w * j) w).reverse ++ ns.acc }).runSeq rest
  | 0, ns, k, rest, _, hbuf, _ => by
    simp only [repStep4, Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil, List.reverse_nil,
      List.nil_append, ← hbuf]
  | m + 1, ns, k, rest, hsz, hbuf, hble => by
    have hmul : w * (m + 1) = w + w * m := by ring
    conv_lhs => rw [repStep4, rdStep4]
    have hnot : ¬ π.size - ns.off < w := by omega
    rw [ite_eq_right hnot]
    set ns1 : NS4 := { ns with
      off := ns.off + w
      buf := ns.buf ++ π.extract ns.off (ns.off + w)
      acc := NV4.rd ns.off w :: ns.acc }
    have hbuf1 : ns1.buf = π.extract (ns.off - ns.buf.size) (ns.off + w) := by
      dsimp only [ns1]
      conv_lhs => rw [hbuf]
      exact extract_append_extract π (by omega) (by omega) (by omega)
    have hszBuf1 : ns1.buf.size = ns.buf.size + w := by
      dsimp only [ns1]
      rw [ByteArray.size_append, ByteArray.size_extract]; omega
    have hsub1 : ns1.off - ns1.buf.size = ns.off - ns.buf.size := by rw [hszBuf1]; dsimp only [ns1]; omega
    have ih := rdStep4_rep_runSeq π w m ns1 k rest (by dsimp only [ns1]; omega)
      (by rw [hsub1]; exact hbuf1) (by rw [hszBuf1]; dsimp only [ns1]; omega)
    rw [ih]
    have hnsEq : ({ ns1 with
        off := ns1.off + w * m
        buf := π.extract (ns1.off - ns1.buf.size) (ns1.off + w * m)
        acc := ((List.range m).map fun j => NV4.rd (ns1.off + w * j) w).reverse ++ ns1.acc } : NS4) =
      { ns with
        off := ns.off + w * (m + 1)
        buf := π.extract (ns.off - ns.buf.size) (ns.off + w * (m + 1))
        acc := ((List.range (m + 1)).map fun j => NV4.rd (ns.off + w * j) w).reverse ++ ns.acc } := by
      have hoffEq : ns1.off + w * m = ns.off + w * (m + 1) := by dsimp only [ns1]; omega
      have haccEq : ((List.range m).map fun j => NV4.rd (ns1.off + w * j) w).reverse ++ ns1.acc =
          ((List.range (m + 1)).map fun j => NV4.rd (ns.off + w * j) w).reverse ++ ns.acc := by
        have ef : (fun j => NV4.rd (ns1.off + w * j) w) = (fun j => NV4.rd (ns.off + w * (j + 1)) w) := by
          funext j; dsimp only [ns1]; congr 1; ring
        rw [ef, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, List.append_assoc]
        simp only [Nat.mul_zero, Nat.add_zero, List.singleton_append, ns1]
        rfl
      dsimp only [ns1] at hoffEq hsub1 haccEq ⊢
      rw [hsub1, hoffEq, haccEq]
    rw [hnsEq]

/-- `absorbCapChunks4` sequentially consumes `rem` consecutive `544 B` `.fs` entries (`capChunkQuery4`). -/
private theorem absorbCapChunks4_runSeq {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws) :
    ∀ (rem ce st0 : ℕ) (k : Digest → ℕ → OProg Bool),
      ce + rem ≤ P.length →
      (∀ m < rem, P.getD (ce + m) default =
        ⟨.fs (if m = 0 then st0 else ce + m - 1) 0, capChunkQueryBytes4⟩) →
      (absorbCapChunks4 (reassemble4 P (decode6 P ws)) rem
          (Lvm.Replay.aOf (decode6 P ws) st0) (bodyTo4 (decode6 P ws) P ce).length k).runSeq
        ((decode6 P ws).drop ce) =
        (k (Lvm.Replay.aOf (decode6 P ws) (if rem = 0 then st0 else ce + rem - 1))
          (bodyTo4 (decode6 P ws) P (ce + rem)).length).runSeq ((decode6 P ws).drop (ce + rem))
  | 0, ce, st0, k, _, _ => by simp [absorbCapChunks4]
  | rem + 1, ce, st0, k, hle, hfs => by
    set tr := decode6 P ws
    set π := reassemble4 P tr
    have h0 := hfs 0 (by omega)
    simp only [Nat.add_zero, ↓reduceIte] at h0
    have hceLt : ce < P.length := by omega
    have hlenC : (Link4.contrib4 tr ce (P.getD ce default)).length = 32 * capChunkRoots4 := by
      rw [contrib4_fs_len hlink.size hceLt (by rw [h0]), h0]
      change capChunkQueryBytes4 - 32 = 32 * capChunkRoots4; decide
    have hbody1 : (bodyTo4 tr P (ce + 1)).length = (bodyTo4 tr P ce).length + 32 * capChunkRoots4 := by
      rw [bodyTo4_succ, List.length_append, hlenC]
    have hszLe : (bodyTo4 tr P ce).length + 32 * capChunkRoots4 ≤ π.size := by
      rw [← hbody1]; exact bodyTo4_len_le_size tr P (by omega)
    have hq0 : Lvm.Replay.qOf tr ce =
        capChunkQuery4 (Lvm.Replay.aOf tr st0)
          (π.extract (bodyTo4 tr P ce).length ((bodyTo4 tr P ce).length + 32 * capChunkRoots4)) := by
      have hq := qOf_fs_eq4 hplan hlink hceLt (by rw [h0])
      dsimp only at hq
      rw [h0] at hq
      exact hq
    have htrDrop : tr.drop ce = (Lvm.Replay.qOf tr ce, Lvm.Replay.aOf tr ce) :: tr.drop (ce + 1) :=
      trace_drop_cons (by rw [decode6_length]; exact hceLt)
    unfold absorbCapChunks4
    dsimp only
    rw [ite_eq_right (Nat.not_lt.mpr hszLe), htrDrop, OProg.runSeq, ite_eq_left hq0, ← hbody1]
    have ih := absorbCapChunks4_runSeq hplan hlink rem (ce + 1) ce k (by omega) fun m hm => by
      have hm1 := hfs (m + 1) (by omega)
      rw [show ce + 1 + m = ce + (m + 1) by omega, hm1]
      cases m <;> simp
    rw [ih]
    have hstEq : (if rem = 0 then ce else ce + 1 + rem - 1) = ce + (rem + 1) - 1 := by
      split_ifs <;> omega
    dsimp only [tr, π] at ih ⊢
    rw [hstEq, show ce + 1 + rem = ce + (rem + 1) by omega]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]

private theorem foldl_zipIdx_shift {α β : Type} (f : α → β → ℕ → α) :
    ∀ (l : List β) (s : ℕ) (acc0 : α),
      (l.zipIdx s).foldl (fun acc p => f acc p.1 p.2) acc0 =
        (l.zipIdx 0).foldl (fun acc p => f acc p.1 (s + p.2)) acc0
  | [], _, _ => rfl
  | x :: xs, s, acc0 => by
    simp only [List.zipIdx_cons, List.foldl_cons, Nat.add_zero]
    rw [foldl_zipIdx_shift f xs (s + 1), foldl_zipIdx_shift (fun acc b k => f acc b (s + k)) xs 1]
    congr 1; funext acc p; congr 1; omega

/-- `posRest4` sequentially consumes `cs.length` consecutive `32 B` ungrinded `.fs` draws. -/
private theorem posRest4_runSeq {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws) (ht : ℕ) :
    ∀ (cs : List ℕ) (i0 st0 : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      i0 + cs.length ≤ P.length →
      ns.st = Lvm.Replay.aOf (decode6 P ws) st0 →
      ns.buf = ByteArray.empty →
      (∀ j < cs.length, P.getD (i0 + j) default = ⟨.fs (if j = 0 then st0 else i0 + j - 1) 0, 32⟩) →
      (posRest4 (reassemble4 P (decode6 P ws)) ht cs ns k).runSeq ((decode6 P ws).drop i0) =
        (k { ns with
          st := Lvm.Replay.aOf (decode6 P ws) (if cs.length = 0 then st0 else i0 + cs.length - 1)
          ps := (cs.zipIdx).foldl (fun ps p =>
            Lvm6.V.addPs ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf (decode6 P ws) (i0 + p.2)))) ns.ps
          acc := ((List.range cs.length).map fun j => NV4.draw (Lvm.Replay.aOf (decode6 P ws) (i0 + j))).reverse ++
            ns.acc }).runSeq ((decode6 P ws).drop (i0 + cs.length))
  | [], i0, st0, ns, k, _, hst, _, _ => by
    cases ns; simp [posRest4, List.zipIdx, Nat.add_zero] at hst ⊢; rw [hst]
  | c :: cs, i0, st0, ⟨off, buf, st, caps, ps, acc⟩, k, hle, hst, hbuf, hfs => by
    dsimp only at hst hbuf
    subst hbuf
    set tr := decode6 P ws
    set π := reassemble4 P tr
    have h0 := hfs 0 (by simp)
    simp only [Nat.add_zero, ↓reduceIte] at h0
    have hlt : i0 < P.length := by simp at hle; omega
    have hq0 : Lvm.Replay.qOf tr i0 = Lvm.digestBytes st ++ ByteArray.empty := by
      have hq := qOf_fs_eq4 hplan hlink (i := i0) hlt (by rw [h0])
      dsimp only at hq
      rw [h0] at hq
      have hemp : π.extract (bodyTo4 tr P i0).length ((bodyTo4 tr P i0).length + (32 - 32)) = ByteArray.empty :=
        extract_zero_empty π (bodyTo4 tr P i0).length
      rw [hemp] at hq
      rw [hq, hst]
    have hcap : 32 + ByteArray.empty.size ≤ queryCap := by decide
    have htrDrop : tr.drop i0 = (Lvm.Replay.qOf tr i0, Lvm.Replay.aOf tr i0) :: tr.drop (i0 + 1) :=
      trace_drop_cons (by rw [decode6_length]; exact hlt)
    unfold posRest4
    rw [ite_eq_left hcap, htrDrop, OProg.runSeq, ite_eq_left hq0]
    set ns1 : NS4 := ⟨off, ByteArray.empty, Lvm.Replay.aOf tr i0, caps,
      Lvm6.V.addPs ht c ps (Lvm.answerBits (Lvm.Replay.aOf tr i0)),
      NV4.draw (Lvm.Replay.aOf tr i0) :: acc⟩
    have ih := posRest4_runSeq hplan hlink ht cs (i0 + 1) i0 ns1 k (by simp at hle ⊢; omega) rfl rfl fun j hj => by
      have hj1 := hfs (j + 1) (by simp; omega)
      rw [show i0 + 1 + j = i0 + (j + 1) by omega, hj1]
      cases j <;> simp
    rw [ih]
    have hfold : ((c :: cs).zipIdx).foldl (fun ps p =>
        Lvm6.V.addPs ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf tr (i0 + p.2)))) ps =
        (cs.zipIdx).foldl (fun ps p =>
          Lvm6.V.addPs ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf tr (i0 + 1 + p.2)))) ns1.ps := by
      simp only [List.zipIdx_cons, List.foldl_cons, Nat.add_zero]
      rw [foldl_zipIdx_shift (fun ps x k => Lvm6.V.addPs ht x ps (Lvm.answerBits (Lvm.Replay.aOf tr (i0 + k)))) cs 1 ns1.ps]
      congr 1; funext ps' p; congr 3; omega
    have hacc : ((List.range cs.length).map fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + 1 + j))).reverse ++ ns1.acc =
        ((List.range (c :: cs).length).map fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + j))).reverse ++ acc := by
      have ef : (fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + 1 + j))) =
          (fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + (j + 1)))) := by
        funext j; congr 2; omega
      rw [ef, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
        List.append_assoc]
      simp only [Nat.add_zero, List.singleton_append, ns1]; rfl
    have hstEq : (if cs.length = 0 then i0 else i0 + (cs.length + 1) - 1) = i0 + (cs.length + 1) - 1 := by
      split_ifs <;> omega
    dsimp only [tr, π] at ih hfold hacc ⊢
    rw [show i0 + 1 + cs.length = i0 + (c :: cs).length by simp; omega]
    congr 1
    apply congrArg k
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
    rw [List.length_cons] at hacc
    rw [hstEq, hacc, ← hfold]

/-- Helper: `foldl addPs` over `cnts4 l` produces the exact `l.nOpen` positions `posL6`. -/
private theorem pos_foldl_eq_posL6 {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    {l : Lev4} {pd0 : ℕ}
    (hpd : pd0 + l.draws ≤ P.length) (hper : 0 < l.per) (hfit : l.per * l.ht ≤ 128)
    (hlo : (l.draws - 1) * l.per < l.nOpen) (hhi : l.nOpen ≤ l.draws * l.per) :
    ((cnts4 l).zipIdx).foldl (fun ps p =>
      Lvm6.V.addPs l.ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf (decode6 P ws) (pd0 + p.2)))) [] =
      (List.range l.nOpen).map fun j => posL6 P ws (pd0 + j / l.per) (j % l.per * l.ht) l.ht := by
  have hstep : ∀ k ≤ l.draws,
      (((List.range k).map fun d => (min l.per (l.nOpen - d * l.per), d)).foldl (fun ps p =>
        Lvm6.V.addPs l.ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf (decode6 P ws) (pd0 + p.2)))) []) =
      (List.range (min (k * l.per) l.nOpen)).map fun j =>
        posL6 P ws (pd0 + j / l.per) (j % l.per * l.ht) l.ht := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.foldl_append]
      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
      rw [ih (by omega)]
      unfold Lvm6.V.addPs
      rw [answerBits_mod_128, posList_eq_posL6_4 hplan hsz (by omega)
        (le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) hfit)]
      have hmin : min ((k + 1) * l.per) l.nOpen = min (k * l.per) l.nOpen + min l.per (l.nOpen - k * l.per) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hmin, List.range_add, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      have hkle : k * l.per ≤ l.nOpen := by
        have : k ≤ l.draws - 1 := by omega
        exact le_trans (Nat.mul_le_mul_right l.per this) (Nat.le_of_lt hlo)
      have hm : min (k * l.per) l.nOpen = k * l.per := Nat.min_eq_left hkle
      have hjper : j < l.per := lt_of_lt_of_le hj' (Nat.min_le_left _ _)
      simp only [Function.comp_def, hm]
      rw [Nat.add_comm (k * l.per) j, Nat.add_mul_div_right _ _ hper, Nat.div_eq_of_lt hjper, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjper]
  have hzip : (cnts4 l).zipIdx = (List.range l.draws).map fun d => (min l.per (l.nOpen - d * l.per), d) := by
    apply List.ext_getElem (by simp [cnts4])
    intro i hi1 _
    have hi : i < l.draws := by simpa [cnts4] using hi1
    simp [cnts4, hi]
  rw [hzip, hstep l.draws le_rfl, Nat.min_eq_right hhi]

private theorem digestAt_toList4 (π : ByteArray) {off : ℕ} (h : off + 32 ≤ π.size) :
    (Lvm.digestAt π off).toList = ((Lvm.Replay.bl π).drop off).take 32 := by
  apply List.ext_getElem (by rw [List.length_take, List.length_drop, Lvm6.Q.bl_size]; simp; omega)
  intro b hb1 _
  have hb32 : b < 32 := by simpa using hb1
  simp only [Lvm.digestAt, Vector.toList_ofFn, List.getElem_ofFn, Lvm.Replay.get!_bl,
    List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Lvm6.Q.bl_size]; omega), Option.getD_some]

/-- Construct `Open4Seq` + exact opened leaf offsets and `rowsOf` equality for one `.open4 idx` batch! -/
theorem open4Seq_of_laneLink4 {P : List PE6} {os : List Open4Q} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {o : Open4Q} (ho : o ∈ os) (hce1 : 1 ≤ o.ce)
    (hpdLt : ∀ j < o.t, o.pd0 + j / o.per < P.length) (hperFit : o.per * o.h ≤ 128)
    (hcapEnt : ∀ m < 4, ∃ st', P.getD (o.ce + m) default = ⟨.fs st' 0, capChunkQueryBytes4⟩)
    (hopenEnt : ∀ j < o.t,
      P.getD (o.i0 + j * (1 + o.path4)) default = ⟨.leaf, o.row⟩ ∧
      ∀ lvl < o.path4, P.getD (o.i0 + j * (1 + o.path4) + 1 + lvl) default =
        ⟨.node (o.pd0 + j / o.per) (j % o.per * o.h) o.h (2 * lvl)
          (if lvl + 1 = o.path4 then some (o.ce, 32, 2 * o.path4) else none), nodePayloadBytes4W⟩)
    (hrow8 : o.row % 8 = 0) :
    let tr := decode6 P ws
    let π := reassemble4 P tr
    let ps := (List.range o.t).map fun j => posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h
    let offs := (List.range o.t).map fun j => (bodyTo4 tr P (o.i0 + j * (1 + o.path4))).length
    Open4Seq π (bodyTo4 tr P o.ce).length o.h capLog4 o.row ps (bodyTo4 tr P o.i0).length
      ((tr.drop o.i0).take (o.t * (1 + o.path4))) (bodyTo4 tr P (o.i0 + o.t * (1 + o.path4))).length offs ∧
    offs.map (fun off => Lvm.FS.padRowOf Lvm.FS.kOfBytes (o.row / 8) (o.row / 8)
      (((Lvm.Replay.bl π).drop off).take o.row)) =
      rowsOf M (canonOpenRows4 o (o.row / 8) (eLane6 P o.i0 + 1)) := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  obtain ⟨h2, h0, htail, _, hosB, _⟩ := plan4OkB_full hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ j, 1 ≤ j → j < P.length → (P.getD j default).len % 8 = 0 := fun j h1 hj => (htail j h1 hj).1
  obtain ⟨hi02, hi0End, hperPos, hp1, hhEq, hceLe⟩ := hosB o ho
  have hsz := hlink.size
  have hcapBody : ∀ m ≤ 4, (bodyTo4 tr P (o.ce + m)).length = (bodyTo4 tr P o.ce).length + 512 * m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨st', hst'⟩ := hcapEnt m (by omega)
      rw [show o.ce + (m + 1) = (o.ce + m) + 1 by omega, bodyTo4_succ, List.length_append, ih (by omega),
        contrib4_fs_len hsz (by omega) (by rw [hst']), hst']
      simp only [PE6.len, capChunkQueryBytes4, capChunkRoots4]; omega
  have hcapLane : ∀ m < 4, eLane6 P (o.ce + m) = eLane6 P o.ce + capChunkStride4 * m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨st', hst'⟩ := hcapEnt m (by omega)
      rw [show o.ce + (m + 1) = (o.ce + m) + 1 by omega,
        eLane6_step4 h0len h2 hmod (by omega) (by omega), ih (by omega), hst']
      simp only [PE6.len, capChunkStride4, capChunkQueryBytes4, capChunkRoots4]; omega
  have hshFit : ∀ j < o.t, j % o.per * o.h + o.h ≤ 128 := fun j _ => by
    have hm : j % o.per + 1 ≤ o.per := Nat.mod_lt j hperPos
    have hmul : (j % o.per + 1) * o.h ≤ o.per * o.h := Nat.mul_le_mul_right o.h hm
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hpos_of_posL6 : ∀ j < o.t,
      Lvm6.Q.posOf tr (o.pd0 + j / o.per) (j % o.per * o.h) o.h =
        posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h := fun j hj => by
    unfold Lvm6.Q.posOf
    have hf := hshFit j hj
    exact (Lvm6.Q.posL6_eq P ws _ (o.pd0 + j / o.per) (j % o.per * o.h) o.h fun n hn1 hn2 =>
      (testBit_drawN4 hplan hsz (hpdLt j hj) (by omega)).symm).symm
  have hsubPos : ∀ j < o.t, ∀ s w, s + w ≤ o.h →
      (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h / 2 ^ s) % 2 ^ w =
        posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + s) w := fun j hj s w hsw => by
    have hf := hshFit j hj
    rw [← hpos_of_posL6 j hj, Lvm6.Q.posOf,
      (Lvm6.Q.posL6_eq P ws _ (o.pd0 + j / o.per) (j % o.per * o.h + s) w fun n hn1 hn2 =>
        (testBit_drawN4 hplan hsz (hpdLt j hj) (by omega)).symm)]
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    by_cases ht : t < w
    · have hst : s + t < o.h := by omega
      simp only [ht, decide_true, Bool.true_and, hst, ↓reduceIte]
      congr 1; omega
    · simp [ht]
  -- Exact entry lane formula for every leaf and internal node of `o`
  have hopenLane : ∀ j < o.t, ∀ slot ≤ o.path4,
      eLane6 P (o.i0 + j * (1 + o.path4) + slot) =
        eLane6 P o.i0 + posStride4 o * j + (if slot = 0 then 0 else (5 + o.row / 8) + nodeStride4 * (slot - 1)) := by
    have hwithin : ∀ j < o.t, ∀ slot ≤ o.path4,
        eLane6 P (o.i0 + j * (1 + o.path4) + slot) =
          eLane6 P (o.i0 + j * (1 + o.path4)) + (if slot = 0 then 0 else (5 + o.row / 8) + nodeStride4 * (slot - 1)) := by
      intro j hj slot
      induction slot with
      | zero => intro _; simp
      | succ slot ih =>
        intro hsl
        have hidxLt : o.i0 + j * (1 + o.path4) + slot < P.length := by
          have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [← Nat.add_assoc, eLane6_step4 h0len h2 hmod (by omega) hidxLt, ih (by omega)]
        cases slot with
        | zero =>
          simp only [Nat.add_zero, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, Nat.sub_self,
            Nat.mul_zero, (hopenEnt j hj).1]
          omega
        | succ slot' =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hnd := (hopenEnt j hj).2 slot' (by omega)
          rw [show o.i0 + j * (1 + o.path4) + (slot' + 1) = o.i0 + j * (1 + o.path4) + 1 + slot' by omega, hnd]
          dsimp only; unfold nodeStride4 nodePayloadBytes4W; omega
    have hleaf : ∀ j < o.t, eLane6 P (o.i0 + j * (1 + o.path4)) = eLane6 P o.i0 + posStride4 o * j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hstep : o.i0 + (j + 1) * (1 + o.path4) = o.i0 + j * (1 + o.path4) + o.path4 + 1 := by ring
        have hidxLt : o.i0 + j * (1 + o.path4) + o.path4 < P.length := by
          have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [hstep, eLane6_step4 h0len h2 hmod (by omega) hidxLt, hwithin j (by omega) o.path4 le_rfl,
          ih (by omega)]
        have hnd := (hopenEnt j (by omega)).2 (o.path4 - 1) (by omega)
        rw [show o.i0 + j * (1 + o.path4) + o.path4 = o.i0 + j * (1 + o.path4) + 1 + (o.path4 - 1) by omega, hnd]
        simp only [show o.path4 ≠ 0 by omega, ↓reduceIte]
        have hns : nodeStride4 * (o.path4 - 1) + 21 = nodeStride4 * o.path4 := by unfold nodeStride4; omega
        unfold posStride4 nodePayloadBytes4W
        rw [Nat.mul_succ]; omega
    intro j hj slot hsl
    rw [hwithin j hj slot hsl, hleaf j hj]
  -- Exact body offset inside one opened position
  have hbodyWithin : ∀ j < o.t, ∀ slot ≤ o.path4 + 1,
      (bodyTo4 tr P (o.i0 + j * (1 + o.path4) + slot)).length =
        (bodyTo4 tr P (o.i0 + j * (1 + o.path4))).length +
          (if slot = 0 then 0 else o.row + 96 * (slot - 1)) := by
    intro j hj slot
    induction slot with
    | zero => intro _; simp
    | succ slot ih =>
      intro hsl
      have hidxLt : o.i0 + j * (1 + o.path4) + slot < P.length := by
        have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [← Nat.add_assoc, bodyTo4_succ, List.length_append, ih (by omega)]
      cases slot with
      | zero =>
        simp only [Nat.add_zero, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, Nat.sub_self,
          Nat.mul_zero, (hopenEnt j hj).1, Link4.contrib4, Lvm6.Q.bl_size]
        have hq : (Lvm.Replay.qOf tr (o.i0 + j * (1 + o.path4))).size = o.row := by
          rw [qOf_size6 P ws (by simpa using hidxLt) (Lvm6.Q.hB6 hsz (by simpa using hidxLt)), (hopenEnt j hj).1]
        rw [hq]
      | succ slot' =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hnd := (hopenEnt j hj).2 slot' (by omega)
        have hEqIdx : o.i0 + j * (1 + o.path4) + (slot' + 1) = o.i0 + j * (1 + o.path4) + 1 + slot' := by omega
        rw [hEqIdx, hnd, Link4.contrib4]
        have hqsz : (Lvm.Replay.qOf tr (o.i0 + j * (1 + o.path4) + 1 + slot')).size = nodePayloadBytes4W := by
          rw [qOf_size6 P ws (by omega) (Lvm6.Q.hB6 hsz (by omega)), hnd]
        rw [sibs4Of_length _ _ hqsz]; omega
  -- Helper: digest of 4 consecutive stream words `a..a+3` equals `aOf tr k` when `lw` matches
  have hdigWordsEq : ∀ (a k : ℕ), a + 4 ≤ ws.length → k < P.length →
      (∀ l < 4, Lvm.QLink.lw ws (a + l) = Lvm.QLink.lw ws (ansLane6 P k + l)) →
      wordsBytes ((ws.drop a).take 4) = (Lvm.Replay.aOf tr k).toList := fun a k ha hk hlw => by
    rw [aOf_lanes4 hplan hsz hk]
    congr 1
    exact Lvm.QLink.slice_eq ha (ansLane6_bound4 h0len h2 hmod hsz hk) hlw
  -- Climb4Seq for any position `j < o.t` from `lvl` to `o.path4`
  have hclimbFrom : ∀ j < o.t, ∀ rem ≤ o.path4,
      let lvl := o.path4 - rem
      let p := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h
      let prevIdx := o.i0 + j * (1 + o.path4) + lvl
      Climb4Seq π rem (Lvm.Replay.aOf tr prevIdx) (p / 4 ^ lvl)
        (bodyTo4 tr P (prevIdx + 1)).length
        ((tr.drop (prevIdx + 1)).take rem)
        (Lvm.Replay.aOf tr (o.i0 + j * (1 + o.path4) + o.path4))
        (bodyTo4 tr P (o.i0 + j * (1 + o.path4) + o.path4 + 1)).length := by
    intro j hj rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero, List.take_zero, Climb4Seq, true_and]
    | succ rem ih =>
      intro hrem
      set lvl := o.path4 - (rem + 1)
      set p := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h
      set prevIdx := o.i0 + j * (1 + o.path4) + lvl
      set nodeIdx := prevIdx + 1
      have hlvlLt : lvl < o.path4 := by omega
      have hndEq : P.getD nodeIdx default =
          ⟨.node (o.pd0 + j / o.per) (j % o.per * o.h) o.h (2 * lvl)
            (if lvl + 1 = o.path4 then some (o.ce, 32, 2 * o.path4) else none), nodePayloadBytes4W⟩ := by
        have := (hopenEnt j hj).2 lvl hlvlLt
        rwa [show o.i0 + j * (1 + o.path4) + 1 + lvl = nodeIdx by omega] at this
      have hnodeLt : nodeIdx < P.length := by
        have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hqsz : (Lvm.Replay.qOf tr nodeIdx).size = nodePayloadBytes4W := by
        rw [qOf_size6 P ws hnodeLt (Lvm6.Q.hB6 hsz hnodeLt), hndEq]
      have hcontrib : Link4.contrib4 tr nodeIdx (P.getD nodeIdx default) =
          sibs4Of (Lvm.Replay.qOf tr nodeIdx) (p / 4 ^ lvl) := by
        rw [hndEq, Link4.contrib4, hpos_of_posL6 j hj, show (2 : ℕ) ^ (2 * lvl) = 4 ^ lvl by rw [pow_mul]; rfl]
      have hbodyNext : (bodyTo4 tr P (nodeIdx + 1)).length = (bodyTo4 tr P nodeIdx).length + 96 := by
        rw [bodyTo4_succ, List.length_append, hcontrib, sibs4Of_length _ _ hqsz]
      have hsz96 : (bodyTo4 tr P nodeIdx).length + 96 ≤ π.size := by
        rw [← hbodyNext]; exact bodyTo4_len_le_size tr P (by omega)
      -- Siblings from `π` at `(bodyTo4 tr P nodeIdx).length + 32*k`
      have hsib : ∀ k < 3, (Lvm.digestAt π ((bodyTo4 tr P nodeIdx).length + 32 * k)).toList =
          ((sibs4Of (Lvm.Replay.qOf tr nodeIdx) (p / 4 ^ lvl)).drop (32 * k)).take 32 := fun k hk => by
        have hlenC : (Link4.contrib4 tr nodeIdx (P.getD nodeIdx default)).length = 96 := by
          rw [hcontrib, sibs4Of_length _ _ hqsz]
        have hext := extract_reassemble4_sub tr P hnodeLt (a := 32 * k) (len := 32) (by omega)
        rw [hcontrib, Lvm.Replay.bl_extract, Nat.add_sub_cancel_left] at hext
        rw [digestAt_toList4 π (by omega), hext]
      -- Predecessor digest in `qOf tr nodeIdx` at slot `(p / 4 ^ lvl) % 4`
      have hslotEq : (p / 4 ^ lvl) % 4 = posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2 := by
        have h := hsubPos j hj (2 * lvl) 2 (by omega)
        rwa [show (2 : ℕ) ^ (2 * lvl) = 4 ^ lvl by rw [pow_mul]; rfl] at h
      have hwinCur : Lvm.FS.win (Lvm.Replay.qOf tr nodeIdx) (32 * ((p / 4 ^ lvl) % 4)) =
          Lvm.Replay.aOf tr prevIdx := by
        obtain ⟨_, hndL⟩ := hlink.openNode4 o ho j hj lvl hlvlLt
        have hnodeLane : eLane6 P nodeIdx = eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * lvl := by
          have := hopenLane j hj (lvl + 1) (by omega)
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
          rw [show nodeIdx = o.i0 + j * (1 + o.path4) + (lvl + 1) by omega, this]; omega
        have hprevAns : ansLane6 P prevIdx =
            if lvl = 0 then eLane6 P o.i0 + posStride4 o * j + 1 + o.row / 8
            else eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (lvl - 1) + 17 := by
          have hp0 : prevIdx ≠ 0 := by omega
          dsimp only [prevIdx] at hp0 ⊢
          simp only [ansLane6, hp0, ↓reduceIte]
          cases hlv : lvl with
          | zero =>
            have hpl := hopenLane j hj 0 (Nat.zero_le _)
            simp only [↓reduceIte, Nat.add_zero] at hpl ⊢
            rw [(hopenEnt j hj).1, hpl]
          | succ lvl' =>
            have hpl := hopenLane j hj (lvl' + 1) (by omega)
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hpl ⊢
            have hpe := (hopenEnt j hj).2 lvl' (by omega)
            rw [show o.i0 + j * (1 + o.path4) + (lvl' + 1) = o.i0 + j * (1 + o.path4) + 1 + lvl' by omega, hpe]
            rw [show o.i0 + j * (1 + o.path4) + 1 + lvl' = o.i0 + j * (1 + o.path4) + (lvl' + 1) by omega, hpl]
            simp only [PE6.len, nodePayloadBytes4W]; omega
        have hslotLt : (p / 4 ^ lvl) % 4 < 4 := Nat.mod_lt _ (by decide)
        have hwinBl : (Lvm.FS.win (Lvm.Replay.qOf tr nodeIdx) (32 * ((p / 4 ^ lvl) % 4))).toList =
            wordsBytes ((ws.drop (eLane6 P nodeIdx + 1 + 4 * ((p / 4 ^ lvl) % 4))).take 4) := by
          have hbm := bOff6_mod8 h0len h2 hmod nodeIdx hnodeLt.le (by omega)
          have h32 : 32 * ((p / 4 ^ lvl) % 4) + 32 ≤ (Lvm.Replay.qOf tr nodeIdx).size := by
            rw [hqsz]; unfold nodePayloadBytes4W; omega
          have hw32 : (Lvm.FS.win (Lvm.Replay.qOf tr nodeIdx) (32 * ((p / 4 ^ lvl) % 4))).toList =
              ((Lvm.Replay.bl (Lvm.Replay.qOf tr nodeIdx)).drop (32 * ((p / 4 ^ lvl) % 4))).take 32 := by
            have hqb : Lvm.FS.qb (Lvm.Replay.qOf tr nodeIdx) = Lvm.Replay.bl (Lvm.Replay.qOf tr nodeIdx) := rfl
            apply List.ext_getElem (by rw [List.length_take, List.length_drop, Lvm6.Q.bl_size]; simp; omega)
            intro b hb1 _
            have hb32 : b < 32 := by simpa using hb1
            simp only [Lvm.FS.win, Lvm.FS.dg, Vector.toList_ofFn, List.getElem_ofFn, List.getElem_take,
              List.getElem_drop, hqb]
            rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem (by rw [Lvm6.Q.bl_size]; omega),
              Option.getD_some]
          rw [hw32, bl_qOf6 P ws hnodeLt, hndEq, List.drop_take, List.take_take,
            Nat.min_eq_left (by simp only [PE6.len, nodePayloadBytes4W]; omega), List.drop_drop,
            show (32 : ℕ) = 8 * 4 from rfl,
            show bOff6 P nodeIdx + 8 + 32 * ((p / 4 ^ lvl) % 4) = 8 * (eLane6 P nodeIdx + 1 + 4 * ((p / 4 ^ lvl) % 4)) by
              simp only [eLane6]; omega,
            Lvm.QLink.wordsBytes_slice]
        apply Vector.ext; intro b hb
        have hlist : (Lvm.FS.win (Lvm.Replay.qOf tr nodeIdx) (32 * ((p / 4 ^ lvl) % 4))).toList =
            (Lvm.Replay.aOf tr prevIdx).toList := by
          rw [hwinBl]
          have hnb := eLane6_bound4 h0len h2 hmod hsz (by omega : 1 ≤ nodeIdx) hnodeLt
          rw [hndEq] at hnb
          refine hdigWordsEq _ prevIdx (by simp only [PE6.len, nodePayloadBytes4W] at hnb; omega) (by omega) fun l hl => ?_
          have heq := (hndL l hl).symm
          rw [← hslotEq, ← hnodeLane, ← hprevAns] at heq
          exact heq
        have hbi := congrArg (fun l => l[b]?) hlist
        simpa [Vector.getElem?_toList, hb] using hbi
      have hqNode : nodeQuery4W ((p / 4 ^ lvl) % 4) (Lvm.Replay.aOf tr prevIdx)
          (Lvm.digestAt π (bodyTo4 tr P nodeIdx).length)
          (Lvm.digestAt π ((bodyTo4 tr P nodeIdx).length + 32))
          (Lvm.digestAt π ((bodyTo4 tr P nodeIdx).length + 64)) = Lvm.Replay.qOf tr nodeIdx := by
        have hmod4 : ((p / 4 ^ lvl) % 4) % 4 = (p / 4 ^ lvl) % 4 := Nat.mod_mod _ 4
        have hsibsMod : sibs4Of (Lvm.Replay.qOf tr nodeIdx) ((p / 4 ^ lvl) % 4) =
            sibs4Of (Lvm.Replay.qOf tr nodeIdx) (p / 4 ^ lvl) := by simp [sibs4Of, hmod4]
        have hwin' : Lvm.FS.win (Lvm.Replay.qOf tr nodeIdx) (32 * (((p / 4 ^ lvl) % 4) % 4)) =
            Lvm.Replay.aOf tr prevIdx := by rwa [hmod4]
        rw [← hwin']
        exact nodeQuery4W_of_sibs4 (Lvm.Replay.qOf tr nodeIdx) ((p / 4 ^ lvl) % 4) hqsz _ _ _
          (by rw [hsibsMod]; simpa using hsib 0 (by decide))
          (by rw [hsibsMod]; simpa using hsib 1 (by decide))
          (by rw [hsibsMod]; simpa using hsib 2 (by decide))
      have htakeSucc : (tr.drop nodeIdx).take (rem + 1) =
          (Lvm.Replay.qOf tr nodeIdx, Lvm.Replay.aOf tr nodeIdx) :: (tr.drop (nodeIdx + 1)).take rem := by
        rw [trace_drop_cons (by rw [decode6_length]; exact hnodeLt), List.take_succ_cons]
      have hnext := ih (by omega)
      have hsubEq : o.path4 - rem = lvl + 1 := by omega
      have hdiv4 : p / 4 ^ lvl / 4 = p / 4 ^ (lvl + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
      simp only [hsubEq] at hnext
      refine ⟨hsz96, Lvm.Replay.aOf tr nodeIdx, (tr.drop (nodeIdx + 1)).take rem, ?_, ?_⟩
      · rw [htakeSucc, hqNode]
      · rw [hdiv4, ← hbodyNext]
        simpa [prevIdx, nodeIdx, Nat.add_assoc] using hnext
  -- Cap hit for every `j < o.t`
  have hcapHitJ : ∀ j < o.t,
      let p := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h
      let topIdx := o.i0 + j * (1 + o.path4) + o.path4
      capHit4 π (bodyTo4 tr P o.ce).length o.h capLog4 p (Lvm.Replay.aOf tr topIdx) = true := fun j hj => by
    dsimp only
    set p := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h
    set topIdx := o.i0 + j * (1 + o.path4) + o.path4
    have hpLt : p < 2 ^ o.h := Lvm6.Q.posL6_lt ..
    have hidxEq : p % 2 ^ o.h / 2 ^ (o.h - capLog4) =
        posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6 := by
      have h := hsubPos j hj (2 * o.path4) 6 (by omega)
      have hdivLt : p / 2 ^ (2 * o.path4) < 2 ^ 6 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
        rwa [show 6 + 2 * o.path4 = o.h by omega]
      rw [Nat.mod_eq_of_lt hpLt, show o.h - capLog4 = 2 * o.path4 by unfold capLog4; omega,
        ← Nat.mod_eq_of_lt hdivLt]
      exact h
    set capIdx := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6
    have hcapLt : capIdx < 64 := Lvm6.Q.posL6_lt ..
    unfold capHit4
    simp only [hidxEq, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hcapLt, ?_⟩
    set c := capIdx / 16
    set r := capIdx % 16
    have hc4 : c < 4 := by omega
    have hr16 : r < 16 := by omega
    have hceMLt : o.ce + c < P.length := by omega
    obtain ⟨st', hst'⟩ := hcapEnt c hc4
    have hcoEq : (bodyTo4 tr P o.ce).length + 32 * capIdx = (bodyTo4 tr P (o.ce + c)).length + 32 * r := by
      rw [hcapBody c (by omega)]; omega
    have hlenC : (Link4.contrib4 tr (o.ce + c) (P.getD (o.ce + c) default)).length = 512 := by
      rw [contrib4_fs_len hsz hceMLt (by rw [hst']), hst']
      change capChunkQueryBytes4 - 32 = 512; decide
    have hext := extract_reassemble4_sub tr P hceMLt (a := 32 * r) (len := 32) (by omega)
    have hdigBl : (Lvm.digestAt π ((bodyTo4 tr P o.ce).length + 32 * capIdx)).toList =
        wordsBytes ((ws.drop (eLane6 P o.ce + 5 + capChunkOffset4 capIdx)).take 4) := by
      rw [hcoEq]
      have h1 : (Lvm.digestAt π ((bodyTo4 tr P (o.ce + c)).length + 32 * r)).toList =
          ((Link4.contrib4 tr (o.ce + c) (P.getD (o.ce + c) default)).drop (32 * r)).take 32 := by
        have hceBodyLe : (bodyTo4 tr P (o.ce + c)).length + 32 * r + 32 ≤ π.size := by
          have hle1 := bodyTo4_len_le_size tr P (k := o.ce + c + 1) (by omega)
          rw [bodyTo4_succ, List.length_append, hlenC] at hle1; dsimp only [π] at hle1 ⊢; omega
        rw [Lvm.Replay.bl_extract, Nat.add_sub_cancel_left] at hext
        rw [digestAt_toList4 π hceBodyLe, hext]
      rw [h1, hst', Link4.contrib4, bl_qOf6 P ws hceMLt, hst', List.drop_drop, List.drop_take,
        List.take_take, Nat.min_eq_left (by simp only [PE6.len, capChunkQueryBytes4, capChunkRoots4]; omega), List.drop_drop,
        show (32 : ℕ) = 8 * 4 from rfl]
      have hbm := bOff6_mod8 h0len h2 hmod (o.ce + c) hceMLt.le (by omega)
      have hcl := hcapLane c hc4
      rw [show bOff6 P (o.ce + c) + 8 + (32 + 32 * r) = 8 * (eLane6 P o.ce + 5 + capChunkOffset4 capIdx) by
        have hbm2 := hbm.2
        simp only [capChunkOffset4, capChunkStride4] at hcl ⊢
        omega,
        Lvm.QLink.wordsBytes_slice]
    have htopLt : topIdx < P.length := by
      have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have htopAns : ansLane6 P topIdx =
        eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17 := by
      have htl := hopenLane j hj o.path4 le_rfl
      have htnd := (hopenEnt j hj).2 (o.path4 - 1) (by omega)
      have ht0 : topIdx ≠ 0 := by omega
      simp only [ansLane6, ht0, ↓reduceIte]
      rw [show topIdx = o.i0 + j * (1 + o.path4) + 1 + (o.path4 - 1) by omega, htnd]
      rw [show o.i0 + j * (1 + o.path4) + 1 + (o.path4 - 1) = o.i0 + j * (1 + o.path4) + o.path4 by omega, htl]
      simp only [show o.path4 ≠ 0 by omega, ↓reduceIte, PE6.len, nodePayloadBytes4W]; omega
    have hcapBnd : eLane6 P o.ce + 5 + capChunkOffset4 capIdx + 4 ≤ ws.length := by
      have hcb := eLane6_bound4 h0len h2 hmod hsz (by omega : 1 ≤ o.ce + c) hceMLt
      rw [hst', hcapLane c hc4] at hcb
      simp only [PE6.len, capChunkQueryBytes4, capChunkStride4, capChunkRoots4] at hcb
      simp only [capChunkOffset4, capChunkStride4, capChunkQueryBytes4, capChunkRoots4]; omega
    apply Vector.ext; intro b hb
    have hlist : (Lvm.digestAt π ((bodyTo4 tr P o.ce).length + 32 * capIdx)).toList =
        (Lvm.Replay.aOf tr topIdx).toList := by
      rw [hdigBl]
      refine hdigWordsEq _ topIdx hcapBnd htopLt fun l hl => ?_
      rw [htopAns]
      exact (hlink.openCap4 o ho j hj l hl).symm
    have hbi := congrArg (fun l => l[b]?) hlist
    simpa [Vector.getElem?_toList, hb] using hbi
  -- Assemble `Open4Seq` over `j = o.t - k .. o.t` by induction on `k ≤ o.t`
  have hopenSuffix : ∀ k ≤ o.t,
      let j0 := o.t - k
      let psS := ((List.range k).map fun d => posL6 P ws (o.pd0 + (j0 + d) / o.per) ((j0 + d) % o.per * o.h) o.h)
      let offsS := ((List.range k).map fun d => (bodyTo4 tr P (o.i0 + (j0 + d) * (1 + o.path4))).length)
      Open4Seq π (bodyTo4 tr P o.ce).length o.h capLog4 o.row psS
        (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length
        ((tr.drop (o.i0 + j0 * (1 + o.path4))).take (k * (1 + o.path4)))
        (bodyTo4 tr P (o.i0 + o.t * (1 + o.path4))).length offsS := by
    intro k
    induction k with
    | zero =>
      intro _; simp [Open4Seq]
    | succ k ih =>
      intro hk
      set j0 := o.t - (k + 1)
      have hj0 : j0 < o.t := by omega
      have hleafIdxLt : o.i0 + j0 * (1 + o.path4) < P.length := by
        have : (j0 + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj0
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hleafEnt := (hopenEnt j0 hj0).1
      have hleafLen : (Link4.contrib4 tr (o.i0 + j0 * (1 + o.path4)) (P.getD (o.i0 + j0 * (1 + o.path4)) default)).length = o.row := by
        rw [hleafEnt, Link4.contrib4, Lvm6.Q.bl_size, qOf_size6 P ws hleafIdxLt (Lvm6.Q.hB6 hsz hleafIdxLt), hleafEnt]
      have hbody1 : (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4) + 1)).length =
          (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length + o.row := by
        rw [bodyTo4_succ, List.length_append, hleafLen]
      have hszRow : o.row ≤ π.size - (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length := by
        have hle1 := bodyTo4_len_le_size tr P (k := o.i0 + j0 * (1 + o.path4) + 1) (by omega)
        rw [hbody1] at hle1; dsimp only [π] at hle1 ⊢; omega
      have hqLeaf : π.extract (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length
          ((bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length + o.row) =
          Lvm.Replay.qOf tr (o.i0 + j0 * (1 + o.path4)) := by
        have hext := extract_reassemble4_at tr P hleafIdxLt
        rw [hleafLen] at hext
        rw [hext, hleafEnt, Link4.contrib4]
        exact Lvm6.Q.ba_of_bl (Lvm.Replay.bl_mk _)
      have htrSplit : (tr.drop (o.i0 + j0 * (1 + o.path4))).take ((k + 1) * (1 + o.path4)) =
          (Lvm.Replay.qOf tr (o.i0 + j0 * (1 + o.path4)), Lvm.Replay.aOf tr (o.i0 + j0 * (1 + o.path4))) ::
            ((tr.drop (o.i0 + j0 * (1 + o.path4) + 1)).take o.path4 ++
              (tr.drop (o.i0 + (j0 + 1) * (1 + o.path4))).take (k * (1 + o.path4))) := by
        have hlenEq : (k + 1) * (1 + o.path4) = 1 + (o.path4 + k * (1 + o.path4)) := by ring
        rw [hlenEq, show (1 + (o.path4 + k * (1 + o.path4))) = (o.path4 + k * (1 + o.path4)) + 1 by omega,
          trace_drop_cons (by rw [decode6_length]; exact hleafIdxLt), List.take_succ_cons, List.take_add,
          List.drop_drop, show o.i0 + j0 * (1 + o.path4) + 1 + o.path4 = o.i0 + (j0 + 1) * (1 + o.path4) by ring]
      have hclimb0 := hclimbFrom j0 hj0 o.path4 le_rfl
      simp only [Nat.sub_self, Nat.add_zero, pow_zero, Nat.div_one] at hclimb0
      have hrest := ih (by omega)
      have hnextJ : o.t - k = j0 + 1 := by omega
      simp only [hnextJ] at hrest
      have hpsCons : (List.range (k + 1)).map (fun d => posL6 P ws (o.pd0 + (j0 + d) / o.per) ((j0 + d) % o.per * o.h) o.h) =
          posL6 P ws (o.pd0 + j0 / o.per) (j0 % o.per * o.h) o.h ::
            (List.range k).map (fun d => posL6 P ws (o.pd0 + (j0 + 1 + d) / o.per) ((j0 + 1 + d) % o.per * o.h) o.h) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
        congr 1; apply List.map_congr_left; intro d _
        rw [show j0 + (d + 1) = j0 + 1 + d by omega]
      have hoffsCons : (List.range (k + 1)).map (fun d => (bodyTo4 tr P (o.i0 + (j0 + d) * (1 + o.path4))).length) =
          (bodyTo4 tr P (o.i0 + j0 * (1 + o.path4))).length ::
            (List.range k).map (fun d => (bodyTo4 tr P (o.i0 + (j0 + 1 + d) * (1 + o.path4))).length) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
        congr 1; apply List.map_congr_left; intro d _
        rw [show j0 + (d + 1) = j0 + 1 + d by omega]
      dsimp only
      rw [hpsCons, Open4Seq]
      refine ⟨hszRow, Lvm.Replay.aOf tr (o.i0 + j0 * (1 + o.path4)),
        Lvm.Replay.aOf tr (o.i0 + j0 * (1 + o.path4) + o.path4),
        (bodyTo4 tr P (o.i0 + (j0 + 1) * (1 + o.path4))).length,
        (List.range k).map (fun d => (bodyTo4 tr P (o.i0 + (j0 + 1 + d) * (1 + o.path4))).length),
        (tr.drop (o.i0 + j0 * (1 + o.path4) + 1)).take o.path4,
        (tr.drop (o.i0 + (j0 + 1) * (1 + o.path4))).take (k * (1 + o.path4)),
        ?_, ?_, hcapHitJ j0 hj0, hrest, hoffsCons⟩
      · rw [htrSplit, hqLeaf]
      · have hpMod : posL6 P ws (o.pd0 + j0 / o.per) (j0 % o.per * o.h) o.h % 2 ^ o.h =
            posL6 P ws (o.pd0 + j0 / o.per) (j0 % o.per * o.h) o.h := Nat.mod_eq_of_lt (Lvm6.Q.posL6_lt ..)
        rw [show (o.h - capLog4) / 2 = o.path4 by unfold capLog4; omega, hpMod, ← hbody1,
          show o.i0 + (j0 + 1) * (1 + o.path4) = o.i0 + j0 * (1 + o.path4) + o.path4 + 1 by ring]
        exact hclimb0
  refine ⟨?_, ?_⟩
  · have h := hopenSuffix o.t le_rfl
    simpa [Nat.sub_self] using h
  · -- Prove opened rows equal `rowsOf M (canonOpenRows4 o (o.row / 8) (eLane6 P o.i0 + 1))`
    unfold Lvm6.QC.rowsOf canonOpenRows4 canonOpenRow4
    simp only [Nat.sub_self, List.replicate_zero, List.nil_append, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    have hleafIdxLt : o.i0 + j * (1 + o.path4) < P.length := by
      have : (j + 1) * (1 + o.path4) ≤ o.t * (1 + o.path4) := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hleafEnt := (hopenEnt j hj').1
    have hleafLane : eLane6 P (o.i0 + j * (1 + o.path4)) = eLane6 P o.i0 + posStride4 o * j := by
      simpa using hopenLane j hj' 0 (Nat.zero_le _)
    have hleafLen : (Link4.contrib4 tr (o.i0 + j * (1 + o.path4)) (P.getD (o.i0 + j * (1 + o.path4)) default)).length = o.row := by
      rw [hleafEnt, Link4.contrib4, Lvm6.Q.bl_size, qOf_size6 P ws hleafIdxLt (Lvm6.Q.hB6 hsz hleafIdxLt), hleafEnt]
    have hrowBytes : ((Lvm.Replay.bl π).drop (bodyTo4 tr P (o.i0 + j * (1 + o.path4))).length).take o.row =
        Lvm.Replay.bl (Lvm.Replay.qOf tr (o.i0 + j * (1 + o.path4))) := by
      obtain ⟨rest, hr⟩ := bodyTo4_at tr P hleafIdxLt
      dsimp only [π]
      rw [reassemble4, Lvm.Replay.bl_mk, hr, List.append_assoc, List.drop_left,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hleafEnt, Link4.contrib4]
    dsimp only [tr, π] at hrowBytes ⊢
    simp only [Function.comp_def, Lvm.FS.padRowOf_full _ le_rfl, Lvm.FS.rowOf, hrowBytes, List.map_map]
    apply List.map_congr_left
    intro m hm
    have hm' := List.mem_range.mp hm
    have hlb := eLane6_bound4 h0len h2 hmod hsz (by omega : 1 ≤ o.i0 + j * (1 + o.path4)) hleafIdxLt
    rw [hleafEnt, hleafLane] at hlb
    simp only [PE6.len] at hlb
    have hcellLt : eLane6 P o.i0 + 1 + j * posStride4 o + m < ws.length := by
      rw [Nat.mul_comm j (posStride4 o)]; omega
    have hbm := bOff6_mod8 h0len h2 hmod (o.i0 + j * (1 + o.path4)) hleafIdxLt.le (by omega)
    show Lvm.FS.kOfBytes _ = lk M (eLane6 P o.i0 + 1 + j * posStride4 o + m)
    rw [lk, hM _ hcellLt]
    refine kOf_lane4 hcellLt fun b hb => ?_
    rw [bl_qOf6 P ws hleafIdxLt, hleafEnt, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hb,
      List.getElem?_drop, List.getElem?_take_of_lt (by dsimp only; omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    congr 1
    have hdiv : bOff6 P (o.i0 + j * (1 + o.path4)) / 8 = eLane6 P o.i0 + j * posStride4 o := by
      have : eLane6 P (o.i0 + j * (1 + o.path4)) = bOff6 P (o.i0 + j * (1 + o.path4)) / 8 := rfl
      rw [hleafLane, Nat.mul_comm (posStride4 o) j] at this
      exact this.symm
    omega

/-- Map a plain `Item4` (`.E`, `.K`, `.G`, `.D`, `.B`) to its `Lvm6.Item`. -/
def toItem6 : Item4 → Option Lvm6.Item
  | .E k => some (.E k)
  | .K k => some (.K k)
  | .G g => some (.G g)
  | .D k => some (.D k)
  | .B   => some .B
  | _    => none

def isPlain4 : Item4 → Bool
  | .E _ | .K _ | .G _ | .D _ | .B => true
  | _ => false

theorem toItem6_of_plain {it : Item4} (hp : isPlain4 it = true) : ∃ x : Lvm6.Item, toItem6 it = some x := by
  cases it <;> simp [isPlain4, toItem6] at hp ⊢

/-- **Single-item `stepItem4` `runSeq` simulation**:
executes ANY `Item4` on `tr.drop w.i`, preserves `Inv4`, and returns the exact new `NS4` state and transcript segment! -/
theorem sim_stepItem4 {P : List PE6} {os : List Open4Q} {L : List Lev4} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P ws)
    (it : Item4) {w : WS4Sim} {capCnt openIdx : ℕ} {lastPos : Option ℕ} {ns : NS4} {R : List Item4}
    (hInv : Inv4 P os L ws w capCnt openIdx lastPos ns (it :: R)) :
    let tr := decode6 P ws
    let π := reassemble4 P tr
    let w' := (stepPlan4 L w it).2
    let m' := stepMeta4 capCnt openIdx lastPos it
    ∃ seg : List NV4, ∃ ns' : NS4,
      ns'.acc = seg ++ ns.acc ∧
      Inv4 P os L ws w' m'.1 m'.2.1 m'.2.2 ns' R ∧
      (∀ k : NS4 → OProg Bool,
        (stepItem4 π L it ns k).runSeq (tr.drop w.i) = (k ns').runSeq (tr.drop w'.i)) ∧
      (match it with
       | .E n =>
         EvMatch M (layItems [.E n] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧ PowLay M (layItems [.E n] (laneW4 P w)) ∧
         layEnd [.E n] (laneW4 P w) = laneW4 P w'
       | .K n =>
         EvMatch M (layItems [.K n] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧ PowLay M (layItems [.K n] (laneW4 P w)) ∧
         layEnd [.K n] (laneW4 P w) = laneW4 P w'
       | .G g =>
         EvMatch M (layItems [.G g] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧ PowLay M (layItems [.G g] (laneW4 P w)) ∧
         layEnd [.G g] (laneW4 P w) = laneW4 P w'
       | .D n =>
         EvMatch M (layItems [.D n] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧ PowLay M (layItems [.D n] (laneW4 P w)) ∧
         layEnd [.D n] (laneW4 P w) = laneW4 P w'
       | .B =>
         EvMatch M (layItems [.B] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧ PowLay M (layItems [.B] (laneW4 P w)) ∧
         layEnd [.B] (laneW4 P w) = laneW4 P w'
       | .cap4 idx =>
         valsOfNV4 π seg = [.cap (L.getD idx default).ht ((L.getD idx default).leafB / 8)]
       | .pos idx g =>
         EvMatch M (layItems [.G g, .D ((L.getD idx default).draws - 1)] (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
         NoRows (valsOfNV4 π seg) ∧
         PowLay M (layItems [.G g, .D ((L.getD idx default).draws - 1)] (laneW4 P w))
       | .open4 idx =>
         let o := os.getD openIdx default
         valsOfNV4 π seg = [.rows idx
           ((List.range o.t).map fun j => posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h)
           (rowsOf M (canonOpenRows4 o (o.row / 8) (eLane6 P o.i0 + 1)))]) := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  obtain ⟨h2, h0, htail, hfsP, hosB, _⟩ := plan4OkB_full hplan
  have h0len : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ j, 1 ≤ j → j < P.length → (P.getD j default).len % 8 = 0 := fun j h1 hj => (htail j h1 hj).1
  have hsz := hlink.size
  obtain ⟨hwi2, hwiLe, hstLt, hbuf8, hoffEq, hoffLe, hstEq, hbufEq, hcapsLen, hcaps, hpsInv, hdrop, hok⟩ := hInv
  have hStepLen := stepPlan4_len_eq L w it
  have hdrop' : P.drop (stepPlan4 L w it).2.i = (walkPlan4Sim L (stepPlan4 L w it).2 R).1 := by
    rw [hStepLen.2, ← List.drop_drop, hdrop, walkPlan4Sim, List.drop_left]
  have hwi'Le : (stepPlan4 L w it).2.i ≤ P.length := by
    have hlen : (P.drop w.i).length = (walkPlan4Sim L w (it :: R)).1.length := congrArg List.length hdrop
    simp only [List.length_drop, walkPlan4Sim, List.length_append] at hlen; omega
  have hbufSz : ns.buf.size = w.buf := by
    have hle : (bodyTo4 (decode6 P ws) P w.i).length + w.buf ≤ (reassemble4 P (decode6 P ws)).size := by omega
    rw [hbufEq, ByteArray.size_extract, Nat.min_eq_left hle, Nat.add_sub_cancel_left]
  have hsubOff : ns.off - ns.buf.size = (bodyTo4 (decode6 P ws) P w.i).length := by rw [hoffEq, hbufSz]; omega
  have hgetD_take_drop : ∀ (l : List UInt8) (o n i : ℕ), i < n → ((l.drop o).take n).getD i 0 = l.getD (o + i) 0 :=
    fun l o n i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  have hforall₂_range : ∀ {α β : Type} {Rel : α → β → Prop} {f : ℕ → α} {g : ℕ → β} {k : ℕ},
      (∀ j < k, Rel (f j) (g j)) → List.Forall₂ Rel ((List.range k).map f) ((List.range k).map g) :=
    fun h => by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun j hj => h j (List.mem_range.mp hj)
  cases it with
  | E n =>
    have hok' : schedOk4B L os { w with buf := w.buf + 16 * n } capCnt openIdx lastPos R = true := hok
    have hoff'Le : ns.off + 16 * n ≤ π.size := by
      by_cases h0n : n = 0
      · subst h0n; simpa using hoffLe
      · obtain ⟨st, g, len, es, he, hlen⟩ := first_fs4 R { w with buf := w.buf + 16 * n } capCnt openIdx lastPos hok' (by dsimp only; omega)
        have hdropE : P.drop w.i = [⟨.fs st g, len⟩] ++ es := by simpa [walkPlan4Sim, stepPlan4, he] using hdrop
        obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdropE (j := 0) (by simp)
        simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
        have hb1 := bodyTo4_len_le_size tr P (k := w.i + 1) (by omega)
        rw [bodyTo4_succ, List.length_append, contrib4_fs_len hsz hwiLt (by rw [hget]), hget] at hb1
        dsimp only [tr, π] at hb1 hlen hoffEq ⊢; omega
    set seg := ((List.range n).map fun j => NV4.rd (ns.off + 16 * j) 16).reverse
    set ns' : NS4 := { ns with
      off := ns.off + 16 * n
      buf := π.extract (bodyTo4 tr P w.i).length ((bodyTo4 tr P w.i).length + (w.buf + 16 * n))
      acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨hwi2, hwiLe, hstLt, by simp [stepPlan4]; omega, by dsimp only [ns', stepPlan4]; omega, hoff'Le, hstEq, rfl,
       hcapsLen, hcaps, hpsInv, hdrop', hok'⟩,
      fun k => ?_, ?_, ?_, ?_, ?_⟩
    · have hrep := rdStep4_rep_runSeq π 16 n ns k (tr.drop w.i) hoff'Le
        (by rw [hsubOff, hoffEq]; exact hbufEq) (by omega)
      rw [hsubOff] at hrep
      simpa only [stepItem4, stepPlan4, ns', seg, tr, π, hoffEq, Nat.add_assoc] using hrep
    · -- EvMatch for `.E n`
      unfold valsOfNV4
      simp only [seg, List.reverse_reverse, List.map_map, layItems, List.append_nil]
      refine hforall₂_range fun j hj => ?_
      obtain ⟨st, g, len, es, he, hlen⟩ := first_fs4 R { w with buf := w.buf + 16 * n } capCnt openIdx lastPos hok' (by dsimp only; omega)
      have hdropE : P.drop w.i = [⟨.fs st g, len⟩] ++ es := by simpa [walkPlan4Sim, stepPlan4, he] using hdrop
      obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdropE (j := 0) (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
      have hbd := eLane6_bound4 h0len h2 hmod hsz (by omega) hwiLt
      rw [hget] at hbd
      dsimp only at hbd hlen
      simp only [Function.comp_def, toEv, NV4.val]
      refine evm_e4 hM (by unfold laneW4; omega) fun b hb => ?_
      rw [hgetD_take_drop _ _ _ _ hb, hoffEq,
        show (bodyTo4 tr P w.i).length + w.buf + 16 * j + b = (bodyTo4 tr P w.i).length + (w.buf + 16 * j + b) by omega,
        pi_getD4 hplan hsz hwiLt (by rw [hget]) (by rw [hget]; dsimp only; omega)]
      congr 1; unfold laneW4; omega
    · intro v hv
      simp only [valsOfNV4, seg, List.reverse_reverse, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hv
      obtain ⟨j, -, rfl⟩ := hv; intro _ _ _ h; simp only [NV4.val, reduceCtorEq] at h
    · intro a g hm; simp [layItems] at hm
    · simp only [layEnd, laneW4, stepPlan4]; omega
  | K n =>
    have hok' : schedOk4B L os { w with buf := w.buf + 8 * n } capCnt openIdx lastPos R = true := hok
    have hoff'Le : ns.off + 8 * n ≤ π.size := by
      by_cases h0n : n = 0
      · subst h0n; simpa using hoffLe
      · obtain ⟨st, g, len, es, he, hlen⟩ := first_fs4 R { w with buf := w.buf + 8 * n } capCnt openIdx lastPos hok' (by dsimp only; omega)
        have hdropE : P.drop w.i = [⟨.fs st g, len⟩] ++ es := by simpa [walkPlan4Sim, stepPlan4, he] using hdrop
        obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdropE (j := 0) (by simp)
        simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
        have hb1 := bodyTo4_len_le_size tr P (k := w.i + 1) (by omega)
        rw [bodyTo4_succ, List.length_append, contrib4_fs_len hsz hwiLt (by rw [hget]), hget] at hb1
        dsimp only [tr, π] at hb1 hlen hoffEq ⊢; omega
    set seg := ((List.range n).map fun j => NV4.rd (ns.off + 8 * j) 8).reverse
    set ns' : NS4 := { ns with
      off := ns.off + 8 * n
      buf := π.extract (bodyTo4 tr P w.i).length ((bodyTo4 tr P w.i).length + (w.buf + 8 * n))
      acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨hwi2, hwiLe, hstLt, by simp [stepPlan4]; omega, by dsimp only [ns', stepPlan4]; omega, hoff'Le, hstEq, rfl,
       hcapsLen, hcaps, hpsInv, hdrop', hok'⟩,
      fun k => ?_, ?_, ?_, ?_, ?_⟩
    · have hrep := rdStep4_rep_runSeq π 8 n ns k (tr.drop w.i) hoff'Le
        (by rw [hsubOff, hoffEq]; exact hbufEq) (by omega)
      rw [hsubOff] at hrep
      simpa only [stepItem4, stepPlan4, ns', seg, tr, π, hoffEq, Nat.add_assoc] using hrep
    · unfold valsOfNV4
      simp only [seg, List.reverse_reverse, List.map_map, layItems, List.append_nil]
      refine hforall₂_range fun j hj => ?_
      obtain ⟨st, g, len, es, he, hlen⟩ := first_fs4 R { w with buf := w.buf + 8 * n } capCnt openIdx lastPos hok' (by dsimp only; omega)
      have hdropE : P.drop w.i = [⟨.fs st g, len⟩] ++ es := by simpa [walkPlan4Sim, stepPlan4, he] using hdrop
      obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdropE (j := 0) (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
      have hbd := eLane6_bound4 h0len h2 hmod hsz (by omega) hwiLt
      rw [hget] at hbd
      dsimp only at hbd hlen
      simp only [Function.comp_def, toEv, NV4.val]
      refine evm_k4 hM (by unfold laneW4; omega) fun b hb => ?_
      rw [hgetD_take_drop _ _ _ _ hb, hoffEq,
        show (bodyTo4 tr P w.i).length + w.buf + 8 * j + b = (bodyTo4 tr P w.i).length + (w.buf + 8 * j + b) by omega,
        pi_getD4 hplan hsz hwiLt (by rw [hget]) (by rw [hget]; dsimp only; omega)]
      congr 1; unfold laneW4; omega
    · intro v hv
      simp only [valsOfNV4, seg, List.reverse_reverse, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hv
      obtain ⟨j, -, rfl⟩ := hv; intro _ _ _ h; simp only [NV4.val, reduceCtorEq] at h
    · intro a g hm; simp [layItems] at hm
    · simp only [layEnd, laneW4, stepPlan4]; omega
  | cap4 idx =>
    simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hbuf0, hidxEq⟩, hlvEq⟩, hidxLt⟩, hok'⟩ := hok
    set l := L.getD idx default
    have hdrop4 : P.drop w.i =
        [⟨.fs w.st 0, capChunkQueryBytes4⟩, ⟨.fs (w.i + 0) 0, capChunkQueryBytes4⟩,
         ⟨.fs (w.i + 1) 0, capChunkQueryBytes4⟩, ⟨.fs (w.i + 2) 0, capChunkQueryBytes4⟩] ++
          (walkPlan4Sim L (stepPlan4 L w (.cap4 idx)).2 R).1 := by
      simpa [walkPlan4Sim, stepPlan4, hbuf0, capChunkQueryBytes4, capChunkRoots4] using hdrop
    have hfs4 : ∀ m < 4, P.getD (w.i + m) default =
        ⟨.fs (if m = 0 then w.st else w.i + m - 1) 0, capChunkQueryBytes4⟩ := fun m hm => by
      obtain ⟨_, hg⟩ := drop_getD_eq hdrop4 hm
      rw [hg]; interval_cases m <;> rfl
    have habs := absorbCapChunks4_runSeq hplan hlink 4 w.i w.st
    have hemp : π.extract (bodyTo4 tr P (w.i + 4)).length ((bodyTo4 tr P (w.i + 4)).length + 0) = ByteArray.empty :=
      extract_zero_empty π (bodyTo4 tr P (w.i + 4)).length
    set seg := [NV4.cap4 idx ns.off l.ht l.leafB]
    set ns' : NS4 := { ns with
      off := (bodyTo4 tr P (w.i + 4)).length
      st := Lvm.Replay.aOf tr (w.i + 3)
      buf := ByteArray.empty
      caps := ns.caps ++ [(ns.off, l.ht, l.lv, l.leafB)]
      acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp [stepPlan4],
       by simp only [ns', stepPlan4, Nat.add_zero]; rfl, bodyTo4_len_le_size tr P hwi'Le, rfl,
       by simp only [ns', stepPlan4]; exact hemp.symm, by simp [ns', hcapsLen, stepMeta4], ?_, ?_, hdrop', hok'⟩,
      fun k => ?_, ?_⟩
    · intro c hc
      simp only [stepMeta4] at hc
      by_cases hlt : c < capCnt
      · obtain ⟨ce, hf, hce2, hce4, hget, hfe⟩ := hcaps c hlt
        refine ⟨ce, ?_, hce2, by simp only [stepPlan4]; omega, ?_, hfe⟩
        · simp only [stepPlan4, List.find?_cons, show (idx == c) = false from beq_false_of_ne (by omega)]
          exact hf
        · simp only [ns', List.getElem?_append_left (by omega : c < ns.caps.length)]
          exact hget
      · have hcEq : c = idx := by omega
        subst hcEq
        refine ⟨w.i, by simp [stepPlan4], hwi2, by simp only [stepPlan4]; omega, ?_, fun m hm => ⟨_, hfs4 m hm⟩⟩
        dsimp only [ns']
        rw [List.getElem?_append_right (by omega : ns.caps.length ≤ c), hcapsLen, hidxEq, Nat.sub_self]
        simp only [List.getElem?_cons_zero, hoffEq, hbuf0, Nat.add_zero, l, hidxEq]
    · intro idx' hlp
      simpa [ns', stepPlan4] using hpsInv idx' hlp
    · unfold stepItem4
      have hcond : ¬ (ns.buf.size ≠ 0 ∨ l.lv ≠ capLog4) := by rw [hbufSz, hbuf0, hlvEq]; simp
      dsimp only [l] at hcond ⊢
      rw [ite_eq_right hcond, hstEq, hoffEq, hbuf0, Nat.add_zero]
      let kCap : Digest → ℕ → OProg Bool := fun st' off' =>
        k { ns with
            off := off'
            st := st'
            buf := ByteArray.empty
            caps := ns.caps ++ [((bodyTo4 tr P w.i).length, (L.getD idx default).ht, (L.getD idx default).lv, (L.getD idx default).leafB)]
            acc := NV4.cap4 idx (bodyTo4 tr P w.i).length (L.getD idx default).ht (L.getD idx default).leafB :: ns.acc }
      have hrun := habs kCap hwi'Le hfs4
      dsimp only [tr, π] at hrun ⊢
      have h4 : (4 : ℕ) = capChunkCount4 := by decide
      rw [← h4]
      simpa only [kCap, ns', seg, hoffEq, hbuf0, Nat.add_zero, stepPlan4, l,
        List.cons_append, List.nil_append, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte,
        show w.i + 4 - 1 = w.i + 3 by omega] using hrun
    · simp only [valsOfNV4, seg, List.reverse_singleton, List.map_singleton, NV4.val, l]
  | G g =>
    simp only [schedOk4B, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hg64, hok'⟩ := hok
    have hdrop1 : P.drop w.i = [⟨.fs w.st g, 32 + w.buf + 8⟩] ++ (walkPlan4Sim L (stepPlan4 L w (.G g)).2 R).1 := by
      simpa [walkPlan4Sim, stepPlan4] using hdrop
    obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdrop1 (j := 0) (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
    have hbody1 : (bodyTo4 tr P (w.i + 1)).length = ns.off + 8 := by
      rw [bodyTo4_succ, List.length_append, contrib4_fs_len hsz hwiLt (by rw [hget]), hget, hoffEq]
      dsimp only [tr]; omega
    have hsz8 : ns.off + 8 ≤ π.size := by rw [← hbody1]; exact bodyTo4_len_le_size tr P (by omega)
    have hq0 : Lvm.Replay.qOf tr w.i = Lvm.digestBytes ns.st ++ (ns.buf ++ π.extract ns.off (ns.off + 8)) := by
      have hq := qOf_fs_eq4 hplan hlink hwiLt (by rw [hget])
      dsimp only at hq
      rw [hget, show (PE6.mk (.fs w.st g) (32 + w.buf + 8)).len - 32 = w.buf + 8 by dsimp only; omega] at hq
      rw [hq, hstEq, hbufEq, hoffEq, extract_append_extract π (by omega) (by omega) (by omega), Nat.add_assoc]
    have hcap : 32 + (ns.buf ++ π.extract ns.off (ns.off + 8)).size ≤ queryCap := by
      have hlenCap := (htail w.i (by omega) hwiLt).2
      rw [hget] at hlenCap
      dsimp only at hlenCap
      simp only [ByteArray.size_append, hbufSz, ByteArray.size_extract]; omega
    have hpowG : Lvm6.V.pw g (Lvm.answerBits (Lvm.Replay.aOf tr w.i)) = true := by
      rw [pw_answerBits_iff hg64, powLane_lanes4 hplan hsz hwiLt]
      exact hpow w.i hwiLt w.st g (by rw [hget])
    have hemp : π.extract (bodyTo4 tr P (w.i + 1)).length ((bodyTo4 tr P (w.i + 1)).length + 0) = ByteArray.empty :=
      extract_zero_empty π (bodyTo4 tr P (w.i + 1)).length
    have hans : ansLane6 P w.i = eLane6 P w.i + 1 + (32 + w.buf + 8) / 8 := by
      simp only [ansLane6, show w.i ≠ 0 by omega, ↓reduceIte, hget]
    have hbd := eLane6_bound4 h0len h2 hmod hsz (by omega) hwiLt
    rw [hget] at hbd
    dsimp only at hbd
    have hab := ansLane6_bound4 h0len h2 hmod hsz hwiLt
    have hsucc := eLane6_step4 h0len h2 hmod (by omega) hwiLt
    rw [hget] at hsucc
    dsimp only at hsucc
    set seg := [NV4.draw (Lvm.Replay.aOf tr w.i), NV4.rd ns.off 8]
    set ns' : NS4 := { ns with
      off := ns.off + 8
      st := Lvm.Replay.aOf tr w.i
      buf := ByteArray.empty
      acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp [stepPlan4],
       by simp only [ns', stepPlan4, Nat.add_zero]; exact hbody1.symm, hsz8, rfl, by simp [ns', stepPlan4, hemp],
       hcapsLen, fun c hc => by
         obtain ⟨ce, hf, hce2, hce4, hg, hfe⟩ := hcaps c hc
         exact ⟨ce, hf, hce2, by simp only [stepPlan4]; omega, hg, hfe⟩,
       hpsInv, hdrop', hok'⟩,
      fun k => ?_, ?_, ?_, ?_, ?_⟩
    · unfold stepItem4 rdStep4 drawStep4
      dsimp only
      rw [ite_eq_right (show ¬ π.size - ns.off < 8 by omega)]
      rw [ite_eq_left hcap, trace_drop_cons (by rw [decode6_length]; exact hwiLt), OProg.runSeq, ite_eq_left hq0,
        ite_eq_left hpowG]
      rfl
    · unfold valsOfNV4
      simp only [seg, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, toEv, NV4.val, layItems, List.append_nil]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · refine evm_k4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [hgetD_take_drop _ _ _ _ hb, hoffEq, Nat.add_assoc,
          pi_getD4 hplan hsz hwiLt (by rw [hget]) (by rw [hget]; dsimp only; omega)]
        congr 1; unfold laneW4; omega
      · refine evm_d4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [aOf_getD4 hplan hsz hwiLt (by omega), hans]
        congr 1; unfold laneW4; omega
    · intro v hv
      simp only [valsOfNV4, seg, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨_, rfl | rfl, rfl⟩ <;> (intro _ _ _; simp [NV4.val])
    · intro a g' hm
      simp only [layItems, List.append_nil, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        false_or, LEv.d.injEq] at hm
      obtain ⟨haEq, hgEq⟩ := hm
      rw [haEq, hgEq]
      have hp := hpow w.i hwiLt w.st g (by rw [hget])
      rw [hans] at hp hab
      have hidx : laneW4 P w + 1 + 2 = eLane6 P w.i + 1 + (32 + w.buf + 8) / 8 + 2 := by unfold laneW4; omega
      rw [hidx, lk, hM _ (by omega)]
      exact hp
    · simp only [layEnd, laneW4, stepPlan4, hsucc]; omega
  | D k =>
    simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨hbuf0, hk1⟩, hok'⟩ := hok
    cases k with
    | zero => omega
    | succ k' =>
      have hdropD : P.drop w.i =
          (⟨.fs w.st 0, 32⟩ :: (List.range k').map fun j => ⟨.fs (w.i + j) 0, 32⟩) ++
            (walkPlan4Sim L (stepPlan4 L w (.D (k' + 1))).2 R).1 := by
        simpa [walkPlan4Sim, stepPlan4, hbuf0] using hdrop
      have hent : ∀ j < k' + 1, w.i + j < P.length ∧
          P.getD (w.i + j) default = ⟨.fs (if j = 0 then w.st else w.i + j - 1) 0, 32⟩ := fun j hj => by
        obtain ⟨hlt, hg⟩ := drop_getD_eq hdropD (j := j) (by simp; omega)
        refine ⟨hlt, ?_⟩
        rw [hg]
        cases j with
        | zero => simp
        | succ j' =>
          simp only [List.getD_cons_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
          rfl
      have hel : ∀ j ≤ k' + 1, eLane6 P (w.i + j) = eLane6 P w.i + 9 * j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          obtain ⟨hlt, hg⟩ := hent j (by omega)
          rw [← Nat.add_assoc, eLane6_step4 h0len h2 hmod (by omega) hlt, ih (by omega), hg]
          dsimp only; omega
      have hbdLen : ∀ j ≤ k' + 1, (bodyTo4 tr P (w.i + j)).length = (bodyTo4 tr P w.i).length := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
          obtain ⟨hlt, hg⟩ := hent j (by omega)
          rw [← Nat.add_assoc, bodyTo4_succ, List.length_append, contrib4_fs_len hsz hlt (by rw [hg]), hg,
            ih (by omega)]; simp
      have hbufEmp : ns.buf = ByteArray.empty := by
        apply Lvm6.Q.ba_of_bl
        have : (Lvm.Replay.bl ns.buf).length = 0 := by rw [Lvm6.Q.bl_size, hbufSz, hbuf0]
        exact List.eq_nil_of_length_eq_zero this
      have hrepDraw : ∀ (m : ℕ) (i0 st0 : ℕ) (ns0 : NS4) (k : NS4 → OProg Bool),
          1 ≤ i0 → i0 + m ≤ P.length → ns0.st = Lvm.Replay.aOf tr st0 → ns0.buf = ByteArray.empty →
          (∀ j < m, P.getD (i0 + j) default = ⟨.fs (if j = 0 then st0 else i0 + j - 1) 0, 32⟩) →
          (repStep4 (drawStep4 Lvm6.V.tt Lvm6.V.keepPs) m ns0 k).runSeq (tr.drop i0) =
            (k { ns0 with
              st := Lvm.Replay.aOf tr (if m = 0 then st0 else i0 + m - 1)
              acc := ((List.range m).map fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + j))).reverse ++ ns0.acc }).runSeq
              (tr.drop (i0 + m)) := by
        intro m
        induction m with
        | zero =>
          intro i0 st0 ns0 k _ _ hst0 _ _
          cases ns0; simp only [repStep4, ↓reduceIte, List.range_zero, List.map_nil, List.reverse_nil,
            List.nil_append, Nat.add_zero] at hst0 ⊢; rw [hst0]
        | succ m ih =>
          intro i0 st0 ns0 k hi0 hle hst0 hb0 hfsM
          have h0m := hfsM 0 (by omega)
          simp only [Nat.add_zero, ↓reduceIte] at h0m
          have hq0 : Lvm.Replay.qOf tr i0 = Lvm.digestBytes ns0.st ++ ns0.buf := by
            have hq := qOf_fs_eq4 hplan hlink (i := i0) (by omega) (by rw [h0m])
            dsimp only at hq
            rw [h0m] at hq
            have hemp : π.extract (bodyTo4 tr P i0).length ((bodyTo4 tr P i0).length + ((PE6.mk (.fs st0 0) 32).len - 32)) = ByteArray.empty :=
              extract_zero_empty π (bodyTo4 tr P i0).length
            rw [hemp] at hq; rw [hq, hst0, hb0]
          conv_lhs => rw [repStep4, drawStep4]
          rw [ite_eq_left (by rw [hb0]; decide),
            trace_drop_cons (by rw [decode6_length]; omega), OProg.runSeq, ite_eq_left hq0]
          simp only [Lvm6.V.tt, Lvm6.V.keepPs, ↓reduceIte]
          set ns1 : NS4 := { ns0 with
            st := Lvm.Replay.aOf tr i0
            buf := ByteArray.empty
            acc := NV4.draw (Lvm.Replay.aOf tr i0) :: ns0.acc }
          have hih := ih (i0 + 1) i0 ns1 k (by omega) (by omega) rfl rfl fun j hj => by
            have hj1 := hfsM (j + 1) (by omega)
            rw [show i0 + 1 + j = i0 + (j + 1) by omega, hj1]
            cases j <;> simp
          rw [hih]
          have hstEqM : (if m = 0 then i0 else i0 + 1 + m - 1) = i0 + (m + 1) - 1 := by split_ifs <;> omega
          have haccM : ((List.range m).map fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + 1 + j))).reverse ++ ns1.acc =
              ((List.range (m + 1)).map fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + j))).reverse ++ ns0.acc := by
            have ef : (fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + 1 + j))) =
                (fun j => NV4.draw (Lvm.Replay.aOf tr (i0 + (j + 1)))) := by funext j; congr 2; omega
            rw [ef, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, List.append_assoc]
            simp only [Nat.add_zero, List.singleton_append, ns1]; rfl
          rw [hstEqM, haccM, show i0 + 1 + m = i0 + (m + 1) by omega]
          simp only [Nat.add_one_ne_zero, ↓reduceIte, ns1, hb0]
      have hemp : π.extract (bodyTo4 tr P (w.i + k' + 1)).length ((bodyTo4 tr P (w.i + k' + 1)).length + 0) = ByteArray.empty :=
        extract_zero_empty π (bodyTo4 tr P (w.i + k' + 1)).length
      set seg := ((List.range (k' + 1)).map fun j => NV4.draw (Lvm.Replay.aOf tr (w.i + j))).reverse
      set ns' : NS4 := { ns with st := Lvm.Replay.aOf tr (w.i + k'), buf := ByteArray.empty, acc := seg ++ ns.acc }
      refine ⟨seg, ns', rfl,
        ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp [stepPlan4],
         by simp only [ns', stepPlan4, hoffEq, hbuf0, Nat.add_zero,
              show w.i + k' + 1 = w.i + (k' + 1) by omega]; exact (hbdLen (k' + 1) le_rfl).symm,
         hoffLe, rfl, by simp only [ns', stepPlan4]; exact hemp.symm, hcapsLen,
         fun c hc => by
           obtain ⟨ce, hf, hce2, hce4, hg, hfe⟩ := hcaps c hc
           exact ⟨ce, hf, hce2, by simp only [stepPlan4]; omega, hg, hfe⟩,
         hpsInv, hdrop', hok'⟩,
        fun k => ?_, ?_, ?_, ?_, ?_⟩
      · have hr := hrepDraw (k' + 1) w.i w.st ns k (by omega) (by simp only [stepPlan4] at hwi'Le; omega) hstEq hbufEmp
          (fun j hj => (hent j hj).2)
        simpa [stepItem4, ns', seg, stepPlan4, hbufEmp, show w.i + (k' + 1) = w.i + k' + 1 by omega] using hr
      · unfold valsOfNV4
        simp only [seg, List.reverse_reverse, List.map_map, layItems, List.append_nil]
        refine hforall₂_range fun j hj => ?_
        obtain ⟨hlt, hg⟩ := hent j hj
        have hab := ansLane6_bound4 h0len h2 hmod hsz hlt
        have hans : ansLane6 P (w.i + j) = eLane6 P (w.i + j) + 5 := by
          simp only [ansLane6, show w.i + j ≠ 0 by omega, ↓reduceIte, hg]
        rw [hans, hel j hj.le] at hab
        simp only [Function.comp_def, toEv, NV4.val]
        refine evm_d4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [aOf_getD4 hplan hsz hlt (by omega), hans, hel j hj.le]
        congr 1; unfold laneW4; omega
      · intro v hv
        simp only [valsOfNV4, seg, List.reverse_reverse, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hv
        obtain ⟨j, -, rfl⟩ := hv; intro _ _ _ h; simp only [NV4.val, reduceCtorEq] at h
      · intro a g hm
        simp only [layItems, List.append_nil, List.mem_map, List.mem_range, LEv.d.injEq] at hm
        obtain ⟨_, -, -, rfl⟩ := hm
        exact (lk M _).toBitVec.isLt
      · simp only [layEnd, laneW4, stepPlan4, show w.i + k' + 1 = w.i + (k' + 1) by omega,
          hel (k' + 1) le_rfl, hbuf0]; omega
  | B =>
    have hok' : schedOk4B L os (stepPlan4 L w .B).2 capCnt openIdx lastPos R = true := hok
    have hdrop1 : P.drop w.i = [⟨.fs w.st 0, 32 + w.buf⟩] ++ (walkPlan4Sim L (stepPlan4 L w .B).2 R).1 := by
      simpa [walkPlan4Sim, stepPlan4] using hdrop
    obtain ⟨hwiLt, hget⟩ := drop_getD_eq hdrop1 (j := 0) (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hwiLt hget
    have hbody1 : (bodyTo4 tr P (w.i + 1)).length = ns.off := by
      rw [bodyTo4_succ, List.length_append, contrib4_fs_len hsz hwiLt (by rw [hget]), hget, hoffEq]
      dsimp only [tr]; omega
    have hq0 : Lvm.Replay.qOf tr w.i = Lvm.digestBytes ns.st ++ ns.buf := by
      have hq := qOf_fs_eq4 hplan hlink hwiLt (by rw [hget])
      dsimp only at hq
      rw [hget, show (PE6.mk (.fs w.st 0) (32 + w.buf)).len - 32 = w.buf by dsimp only; omega] at hq
      rw [hq, hstEq, hbufEq]
    have hcap : 32 + ns.buf.size ≤ queryCap := by
      have hlenCap := (htail w.i (by omega) hwiLt).2
      rw [hget] at hlenCap; dsimp only at hlenCap; omega
    have hemp : π.extract (bodyTo4 tr P (w.i + 1)).length ((bodyTo4 tr P (w.i + 1)).length + 0) = ByteArray.empty :=
      extract_zero_empty π (bodyTo4 tr P (w.i + 1)).length
    have hans : ansLane6 P w.i = eLane6 P w.i + 1 + (32 + w.buf) / 8 := by
      simp only [ansLane6, show w.i ≠ 0 by omega, ↓reduceIte, hget]
    have hab := ansLane6_bound4 h0len h2 hmod hsz hwiLt
    have hsucc := eLane6_step4 h0len h2 hmod (by omega) hwiLt
    rw [hget] at hsucc; dsimp only at hsucc
    set seg := [NV4.draw (Lvm.Replay.aOf tr w.i)]
    set ns' : NS4 := { ns with st := Lvm.Replay.aOf tr w.i, buf := ByteArray.empty, acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp [stepPlan4],
       by simp only [ns', stepPlan4, Nat.add_zero]; exact hbody1.symm, hoffLe, rfl, by simp [ns', stepPlan4, hemp],
       hcapsLen, fun c hc => by
         obtain ⟨ce, hf, hce2, hce4, hg, hfe⟩ := hcaps c hc
         exact ⟨ce, hf, hce2, by simp only [stepPlan4]; omega, hg, hfe⟩,
       hpsInv, hdrop', hok'⟩,
      fun k => ?_, ?_, ?_, ?_, ?_⟩
    · unfold stepItem4 drawStep4
      dsimp only
      rw [ite_eq_left hcap, trace_drop_cons (by rw [decode6_length]; exact hwiLt), OProg.runSeq, ite_eq_left hq0]
      rfl
    · unfold valsOfNV4
      simp only [seg, List.reverse_singleton, List.map_singleton, toEv, NV4.val, layItems, List.append_nil]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      refine evm_d4 hM (by unfold laneW4; omega) fun b hb => ?_
      rw [aOf_getD4 hplan hsz hwiLt (by omega), hans]
      congr 1; unfold laneW4; omega
    · intro v hv; simp only [valsOfNV4, seg, List.reverse_singleton, List.map_singleton, List.mem_singleton] at hv
      subst hv; intro _ _ _; simp [NV4.val]
    · intro a g' hm
      simp only [layItems, List.append_nil, List.mem_singleton, LEv.d.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm; exact (lk M _).toBitVec.isLt
    · simp only [layEnd, laneW4, stepPlan4, hsucc]; omega
  | pos idx g =>
    simp only [schedOk4B, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hg64, hd1, hperPos, hfit, hlo, hhi⟩, hok'⟩ := hok
    set l := L.getD idx default
    have hdropP : P.drop w.i =
        (⟨.fs w.st g, 32 + w.buf + 8⟩ :: (List.range (l.draws - 1)).map fun j => ⟨.fs (w.i + j) 0, 32⟩) ++
          (walkPlan4Sim L (stepPlan4 L w (.pos idx g)).2 R).1 := by
      simpa only [walkPlan4Sim, stepPlan4, List.cons_append, l] using hdrop
    have hent0 : w.i < P.length ∧ P.getD w.i default = ⟨.fs w.st g, 32 + w.buf + 8⟩ := by
      obtain ⟨hlt, hg⟩ := drop_getD_eq hdropP (j := 0) (by simp)
      exact ⟨by simpa using hlt, by simpa using hg⟩
    have hentRest : ∀ j < l.draws - 1, w.i + 1 + j < P.length ∧
        P.getD (w.i + 1 + j) default = ⟨.fs (w.i + j) 0, 32⟩ := fun j hj => by
      obtain ⟨hlt, hg⟩ := drop_getD_eq hdropP (j := j + 1) (by simp; omega)
      refine ⟨by omega, ?_⟩
      rw [show w.i + 1 + j = w.i + (j + 1) by omega, hg]
      simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
    have hbody1 : (bodyTo4 tr P (w.i + 1)).length = ns.off + 8 := by
      rw [bodyTo4_succ, List.length_append, contrib4_fs_len hsz hent0.1 (by rw [hent0.2]), hent0.2, hoffEq]
      dsimp only [tr]; omega
    have hbodyEnd : ∀ j ≤ l.draws - 1, (bodyTo4 tr P (w.i + 1 + j)).length = ns.off + 8 := by
      intro j hj
      induction j with
      | zero => exact hbody1
      | succ j ih =>
        obtain ⟨hlt, hg⟩ := hentRest j (by omega)
        rw [← Nat.add_assoc, bodyTo4_succ, List.length_append, contrib4_fs_len hsz hlt (by rw [hg]), hg,
          ih (by omega)]; simp
    have hsz8 : ns.off + 8 ≤ π.size := by rw [← hbody1]; exact bodyTo4_len_le_size tr P (by omega)
    have hq0 : Lvm.Replay.qOf tr w.i = Lvm.digestBytes ns.st ++ (ns.buf ++ π.extract ns.off (ns.off + 8)) := by
      have hq := qOf_fs_eq4 hplan hlink hent0.1 (by rw [hent0.2])
      dsimp only at hq
      rw [hent0.2, show (PE6.mk (.fs w.st g) (32 + w.buf + 8)).len - 32 = w.buf + 8 by dsimp only; omega] at hq
      rw [hq, hstEq, hbufEq, hoffEq, extract_append_extract π (by omega) (by omega) (by omega), Nat.add_assoc]
    have hcap0 : 32 + (ns.buf ++ π.extract ns.off (ns.off + 8)).size ≤ queryCap := by
      have hlenCap := (htail w.i (by omega) hent0.1).2
      rw [hent0.2] at hlenCap; dsimp only at hlenCap
      simp only [ByteArray.size_append, hbufSz, ByteArray.size_extract]; omega
    have hpowG : Lvm6.V.pw g (Lvm.answerBits (Lvm.Replay.aOf tr w.i)) = true := by
      rw [pw_answerBits_iff hg64, powLane_lanes4 hplan hsz hent0.1]
      exact hpow w.i hent0.1 w.st g (by rw [hent0.2])
    have hcntCons : cnts4 l = (cnts4 l).headD 0 :: (cnts4 l).tail := by
      cases hc : cnts4 l with
      | nil => have := cnts4_length l; rw [hc] at this; simp at this; omega
      | cons a as => rfl
    have htailLen : (cnts4 l).tail.length = l.draws - 1 := by
      have := cnts4_length l
      rw [hcntCons, List.length_cons] at this; omega
    have hpsEq : ((cnts4 l).tail.zipIdx).foldl
        (fun ps p => Lvm6.V.addPs l.ht p.1 ps (Lvm.answerBits (Lvm.Replay.aOf tr (w.i + 1 + p.2))))
        (Lvm6.V.addPs l.ht ((cnts4 l).headD 0) [] (Lvm.answerBits (Lvm.Replay.aOf tr w.i))) =
        (List.range l.nOpen).map fun j => posL6 P ws (w.i + j / l.per) (j % l.per * l.ht) l.ht := by
      have hfull := pos_foldl_eq_posL6 hplan hsz (l := l) (pd0 := w.i) (by simp only [stepPlan4] at hwi'Le; exact hwi'Le)
        hperPos hfit hlo hhi
      rw [← hfull]
      conv_rhs => rw [hcntCons, List.zipIdx_cons, List.foldl_cons, Nat.add_zero]
      rw [foldl_zipIdx_shift (fun ps x k => Lvm6.V.addPs l.ht x ps (Lvm.answerBits (Lvm.Replay.aOf tr (w.i + k))))
        (cnts4 l).tail 1 _]
      congr 1; funext ps p; congr 3; omega
    have hemp : π.extract (bodyTo4 tr P (w.i + l.draws)).length ((bodyTo4 tr P (w.i + l.draws)).length + 0) = ByteArray.empty :=
      extract_zero_empty π (bodyTo4 tr P (w.i + l.draws)).length
    set seg := ((List.range (l.draws - 1)).map fun j => NV4.draw (Lvm.Replay.aOf tr (w.i + 1 + j))).reverse ++
      [NV4.draw (Lvm.Replay.aOf tr w.i), NV4.rd ns.off 8]
    set ns' : NS4 := { ns with
      off := ns.off + 8
      st := Lvm.Replay.aOf tr (w.i + l.draws - 1)
      buf := ByteArray.empty
      ps := (List.range l.nOpen).map fun j => posL6 P ws (w.i + j / l.per) (j % l.per * l.ht) l.ht
      acc := seg ++ ns.acc }
    refine ⟨seg, ns', rfl,
      ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp [stepPlan4],
       by simp only [ns', stepPlan4, Nat.add_zero]; rw [show w.i + l.draws = w.i + 1 + (l.draws - 1) by omega]; exact (hbodyEnd (l.draws - 1) le_rfl).symm,
       hsz8, rfl, by simp only [ns', stepPlan4]; exact hemp.symm, hcapsLen,
       fun c hc => by
         obtain ⟨ce, hf, hce2, hce4, hg, hfe⟩ := hcaps c hc
         exact ⟨ce, hf, hce2, by simp only [stepPlan4]; omega, hg, hfe⟩,
       fun idx' hlp => by
         simp only [stepMeta4, Option.some.injEq] at hlp; subst hlp; rfl,
       hdrop', hok'⟩,
      fun k => ?_, ?_, ?_, ?_⟩
    · unfold stepItem4 rdStep4 drawStep4
      dsimp only
      rw [ite_eq_right (show ¬ π.size - ns.off < 8 by omega)]
      rw [ite_eq_left hcap0,
        trace_drop_cons (by rw [decode6_length]; exact hent0.1), OProg.runSeq, ite_eq_left hq0,
        ite_eq_left hpowG]
      set ns1 : NS4 := { ns with
        off := ns.off + 8
        st := Lvm.Replay.aOf tr w.i
        buf := ByteArray.empty
        ps := Lvm6.V.addPs l.ht ((cnts4 l).headD 0) [] (Lvm.answerBits (Lvm.Replay.aOf tr w.i))
        acc := NV4.draw (Lvm.Replay.aOf tr w.i) :: NV4.rd ns.off 8 :: ns.acc }
      have hpr := posRest4_runSeq hplan hlink l.ht (cnts4 l).tail (w.i + 1) w.i ns1 k
        (by rw [htailLen]; simp only [stepPlan4] at hwi'Le; dsimp only [l] at hwi'Le ⊢; omega) rfl rfl fun j hj => by
          rw [htailLen] at hj
          have h1 := (hentRest j hj).2
          rw [h1]; cases j <;> simp <;> omega
      dsimp only [tr, π, l] at hpr hpsEq htailLen hd1 ⊢
      rw [hpr]
      have hstEqP : (if (cnts4 (L.getD idx default)).tail.length = 0 then w.i else w.i + 1 + (cnts4 (L.getD idx default)).tail.length - 1) =
          w.i + (L.getD idx default).draws - 1 := by rw [htailLen]; split_ifs <;> omega
      rw [hstEqP, htailLen, hpsEq, show w.i + 1 + ((L.getD idx default).draws - 1) = w.i + (L.getD idx default).draws by omega]
      simp only [ns1, ns', seg, tr, List.append_assoc, List.cons_append, List.nil_append, stepPlan4, l]
    · -- EvMatch for `.pos idx g` = `[.G g, .D (l.draws - 1)]`
      have hans0 : ansLane6 P w.i = eLane6 P w.i + 1 + (32 + w.buf + 8) / 8 := by
        simp only [ansLane6, show w.i ≠ 0 by omega, ↓reduceIte, hent0.2]
      have hbd0 := eLane6_bound4 h0len h2 hmod hsz (by omega) hent0.1
      rw [hent0.2] at hbd0; dsimp only at hbd0
      have hab0 := ansLane6_bound4 h0len h2 hmod hsz hent0.1
      have hsucc0 := eLane6_step4 h0len h2 hmod (by omega) hent0.1
      rw [hent0.2] at hsucc0; dsimp only at hsucc0
      have helRest : ∀ j ≤ l.draws - 1, eLane6 P (w.i + 1 + j) = eLane6 P (w.i + 1) + 9 * j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          obtain ⟨hlt, hg⟩ := hentRest j (by omega)
          rw [← Nat.add_assoc, eLane6_step4 h0len h2 hmod (by omega) hlt, ih (by omega), hg]
          dsimp only; omega
      unfold valsOfNV4
      simp only [seg, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.map_cons, List.map_append, List.map_map,
        toEv, NV4.val, layItems, List.append_nil]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ ?_)
      · refine evm_k4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [hgetD_take_drop _ _ _ _ hb, hoffEq, Nat.add_assoc,
          pi_getD4 hplan hsz hent0.1 (by rw [hent0.2]) (by rw [hent0.2]; dsimp only; omega)]
        congr 1; unfold laneW4; omega
      · refine evm_d4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [aOf_getD4 hplan hsz hent0.1 (by omega), hans0]
        congr 1; unfold laneW4; omega
      · refine hforall₂_range fun j hj => ?_
        obtain ⟨hlt, hg⟩ := hentRest j hj
        have hab := ansLane6_bound4 h0len h2 hmod hsz hlt
        have hans : ansLane6 P (w.i + 1 + j) = eLane6 P (w.i + 1 + j) + 5 := by
          simp only [ansLane6, show w.i + 1 + j ≠ 0 by omega, ↓reduceIte, hg]
        rw [hans, helRest j hj.le, hsucc0] at hab
        simp only [Function.comp_def, toEv, NV4.val]
        refine evm_d4 hM (by unfold laneW4; omega) fun b hb => ?_
        rw [aOf_getD4 hplan hsz hlt (by omega), hans, helRest j hj.le, hsucc0]
        congr 1; unfold laneW4; omega
    · intro v hv
      simp only [valsOfNV4, seg, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.mem_map, List.mem_cons, List.mem_append, List.mem_range] at hv
      rcases hv with ⟨_, rfl | rfl | ⟨j, -, rfl⟩, rfl⟩ <;> (intro _ _ _ h; simp [NV4.val] at h)
    · intro a g' hm
      simp only [layItems, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
        List.mem_range, reduceCtorEq, false_or, LEv.d.injEq] at hm
      rcases hm with ⟨haEq, hgEq⟩ | ⟨j, -, -, rfl⟩
      · rw [haEq, hgEq]
        have hp := hpow w.i hent0.1 w.st g (by rw [hent0.2])
        have hans0 : ansLane6 P w.i = eLane6 P w.i + 1 + (32 + w.buf + 8) / 8 := by
          simp only [ansLane6, show w.i ≠ 0 by omega, ↓reduceIte, hent0.2]
        have hab0 := ansLane6_bound4 h0len h2 hmod hsz hent0.1
        rw [hans0] at hp hab0
        have hidx : laneW4 P w + 1 + 2 = eLane6 P w.i + 1 + (32 + w.buf + 8) / 8 + 2 := by unfold laneW4; omega
        rw [hidx, lk, hM _ (by omega)]
        exact hp
      · exact (lk M _).toBitVec.isLt
  | open4 idx =>
    simp only [schedOk4B, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hbuf0, hlpEq⟩, ⟨hidxCap, hoLt, hoEq, hp1, hhEq, hlvEq, hrow8, hpdLe, hperFit, hnOpenLe, hcapSome⟩⟩, hok'⟩ := hok
    set l := L.getD idx default
    set o := os.getD openIdx default
    have hoMem : o ∈ os := by
      have hgetO : o = os[openIdx] := by
        dsimp only [o]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoLt, Option.getD_some]
      rw [hgetO]; exact List.getElem_mem hoLt
    obtain ⟨ce, hceFind, hce2, hce4, hcapGet, hcapEnt⟩ := hcaps idx hidxCap
    have hceEq : ((w.caps.find? (·.1 == idx)).map Prod.snd).getD 0 = ce := by rw [hceFind]; rfl
    rw [hceEq] at hoEq
    have hdropO : P.drop w.i =
        ((List.range l.nOpen).flatMap fun j =>
          ⟨.leaf, l.leafB⟩ :: (List.range l.path4).map fun lvl =>
            ⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
              (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩) ++
        (walkPlan4Sim L (stepPlan4 L w (.open4 idx)).2 R).1 := by
      simpa only [walkPlan4Sim, stepPlan4, hceFind, Option.map_some, Option.getD_some, l] using hdrop
    -- Check `hopenEnt` from `hdropO`
    have hopenEnt : ∀ j < o.t,
        P.getD (o.i0 + j * (1 + o.path4)) default = ⟨.leaf, o.row⟩ ∧
        ∀ lvl < o.path4, P.getD (o.i0 + j * (1 + o.path4) + 1 + lvl) default =
          ⟨.node (o.pd0 + j / o.per) (j % o.per * o.h) o.h (2 * lvl)
            (if lvl + 1 = o.path4 then some (o.ce, 32, 2 * o.path4) else none), nodePayloadBytes4W⟩ := by
      have hfLen : ∀ j, (⟨.leaf, l.leafB⟩ :: (List.range l.path4).map fun lvl =>
          (⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
            (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩ : PE6)).length = 1 + l.path4 := by
        intro j; simp; omega
      have hflatGet : ∀ j < l.nOpen, ∀ u < 1 + l.path4,
          (((List.range l.nOpen).flatMap fun j' =>
            (⟨.leaf, l.leafB⟩ : PE6) :: (List.range l.path4).map fun lvl =>
              (⟨.node (w.pd0 + j' / l.per) (j' % l.per * l.ht) l.ht (2 * lvl)
                (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩ : PE6)).getD
            (j * (1 + l.path4) + u) default) =
          ((⟨.leaf, l.leafB⟩ : PE6) :: (List.range l.path4).map fun lvl =>
            (⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
              (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩ : PE6)).getD u default := by
        intro j hj u hu
        have hlenFlat : ∀ xs : List ℕ, ∀ f : ℕ → List PE6, (∀ a, (f a).length = 1 + l.path4) →
            ∀ i < xs.length, ∀ u < 1 + l.path4,
              (xs.flatMap f).getD (i * (1 + l.path4) + u) default = (f (xs.getD i default)).getD u default := by
          intro xs f hfl
          induction xs with
          | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
          | cons a as ih =>
            intro i hi u hu
            cases i with
            | zero =>
              simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
              rw [List.getD_append _ _ _ _ (by rw [hfl]; exact hu)]
            | succ i =>
              simp only [List.flatMap_cons, List.getD_cons_succ]
              rw [show (i + 1) * (1 + l.path4) + u = (f a).length + (i * (1 + l.path4) + u) by rw [hfl]; ring,
                List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              exact ih i (by simp at hi; omega) u hu
        have h1 := hlenFlat (List.range l.nOpen) _ hfLen j (by simpa using hj) u hu
        have hrg : (List.range l.nOpen).getD j default = j := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_range hj]; rfl
        rwa [hrg] at h1
      have htotLen : ((List.range l.nOpen).flatMap fun j =>
          (⟨.leaf, l.leafB⟩ : PE6) :: (List.range l.path4).map fun lvl =>
            (⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
              (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩ : PE6)).length =
          l.nOpen * (1 + l.path4) := by
        rw [List.length_flatMap]
        have : ((List.range l.nOpen).map fun j => ((⟨.leaf, l.leafB⟩ : PE6) :: (List.range l.path4).map fun lvl =>
            (⟨.node (w.pd0 + j / l.per) (j % l.per * l.ht) l.ht (2 * lvl)
              (if lvl + 1 = l.path4 then some (ce, 32, 2 * l.path4) else none), nodePayloadBytes4W⟩ : PE6)).length) =
            List.replicate l.nOpen (1 + l.path4) := by
          rw [List.map_congr_left (fun j _ => hfLen j), List.map_const', List.length_range]
        rw [this, List.sum_replicate, smul_eq_mul]
      intro j hj
      rw [hoEq] at hj ⊢
      dsimp only at hj ⊢
      have hjLt : j * (1 + l.path4) < l.nOpen * (1 + l.path4) := by
        have : (j + 1) * (1 + l.path4) ≤ l.nOpen * (1 + l.path4) := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      refine ⟨?_, fun lvl hlvl => ?_⟩
      · have h1 := (drop_getD_eq hdropO (j := j * (1 + l.path4)) (by rw [htotLen]; exact hjLt)).2
        have h2 := hflatGet j hj 0 (by omega)
        simp only [Nat.add_zero, List.getD_cons_zero] at h2
        rw [h1, h2]
      · have hidxLt : j * (1 + l.path4) + (1 + lvl) < l.nOpen * (1 + l.path4) := by
          have : (j + 1) * (1 + l.path4) ≤ l.nOpen * (1 + l.path4) := Nat.mul_le_mul_right _ hj
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have h1 := (drop_getD_eq hdropO (j := j * (1 + l.path4) + (1 + lvl)) (by rw [htotLen]; exact hidxLt)).2
        have h2 := hflatGet j hj (1 + lvl) (by omega)
        rw [show w.i + j * (1 + l.path4) + 1 + lvl = w.i + (j * (1 + l.path4) + (1 + lvl)) by omega, h1, h2]
        rw [show 1 + lvl = lvl + 1 by omega, List.getD_cons_succ, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hlvl]; rfl
    have hpdLt : ∀ j < o.t, o.pd0 + j / o.per < P.length := fun j hj => by
      have hdivLt : j / l.per < l.draws := by
        rw [hoEq] at hj; dsimp only at hj
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      rw [hoEq]; dsimp only; omega
    have hpsEq : ns.ps = (List.range o.t).map fun j => posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h) o.h := by
      have h1 := hpsInv idx hlpEq
      rw [hoEq]; exact h1
    obtain ⟨hseq, hrowsEq⟩ := open4Seq_of_laneLink4 hplan hlink hM hoMem (by rw [hoEq]; dsimp only; omega)
      hpdLt (by rw [hoEq]; exact hperFit) (by rw [hoEq]; exact hcapEnt) hopenEnt (by rw [hoEq]; exact hrow8)
    have hemp : π.extract (bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length
        ((bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length + 0) = ByteArray.empty :=
      extract_zero_empty π (bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length
    set offs := (List.range o.t).map fun j => (bodyTo4 tr P (o.i0 + j * (1 + o.path4))).length
    set seg := [NV4.rows4 idx ns.ps l.leafB offs]
    set ns' : NS4 := { ns with
      off := (bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length
      acc := seg ++ ns.acc }
    have hbufEmp : ns.buf = ByteArray.empty := by
      apply Lvm6.Q.ba_of_bl
      have : (Lvm.Replay.bl ns.buf).length = 0 := by rw [Lvm6.Q.bl_size, hbufSz, hbuf0]
      exact List.eq_nil_of_length_eq_zero this
    refine ⟨seg, ns', rfl,
      ⟨by simp only [stepPlan4]; omega, hwi'Le, by simp only [stepPlan4]; omega, by simp only [stepPlan4]; omega,
       by simp only [ns', stepPlan4, hbuf0, Nat.add_zero]; rfl, bodyTo4_len_le_size tr P hwi'Le, hstEq,
       by rw [hbufEmp]; simp only [stepPlan4, hbuf0]; exact hemp.symm, hcapsLen,
       fun c hc => by
         obtain ⟨ce', hf, hce2', hce4', hg, hfe⟩ := hcaps c hc
         exact ⟨ce', hf, hce2', by simp only [stepPlan4]; omega, hg, hfe⟩,
       fun idx' hlp' => by simpa [ns', stepPlan4] using hpsInv idx' hlp',
       hdrop', hok'⟩,
      fun k => ?_, ?_⟩
    · unfold stepItem4
      dsimp only
      rw [hcapGet]
      dsimp only
      have hcond : ns.ps.length ≤ l.nOpen ∧ l.ht = l.ht ∧ l.lv = l.lv ∧ l.leafB = l.leafB := by
        rw [hpsEq, hoEq]; simp
      dsimp only [l] at hcond ⊢
      rw [ite_eq_left hcond]
      have htrSplit : tr.drop w.i = (tr.drop o.i0).take (o.t * (1 + o.path4)) ++ tr.drop (w.i + l.nOpen * (1 + l.path4)) := by
        have hwiEq : o.i0 = w.i := by rw [hoEq]
        have hotEq : o.t * (1 + o.path4) = l.nOpen * (1 + l.path4) := by rw [hoEq]
        rw [hwiEq, hotEq]
        exact trace_split_drop (by rw [decode6_length]; exact hwi'Le)
      rw [htrSplit]
      have hseq' : Open4Seq π (bodyTo4 tr P ce).length l.ht l.lv l.leafB ns.ps ns.off
          ((tr.drop o.i0).take (o.t * (1 + o.path4)))
          (bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length offs := by
        have hco : (bodyTo4 tr P o.ce).length = (bodyTo4 tr P ce).length := by rw [hoEq]
        have hoi : (bodyTo4 tr P o.i0).length = ns.off := by rw [hoEq, hoffEq, hbuf0, Nat.add_zero]
        have hEnd : (bodyTo4 tr P (o.i0 + o.t * (1 + o.path4))).length =
            (bodyTo4 tr P (w.i + l.nOpen * (1 + l.path4))).length := by rw [hoEq]
        have hrow : o.row = l.leafB := by rw [hoEq]
        have hht : o.h = l.ht := by rw [hoEq]
        rw [← hpsEq, hco, hoi, hEnd, hrow, hht, ← hlvEq] at hseq
        exact hseq
      exact openN4W_runSeq_of_seq4 hseq'
    · unfold valsOfNV4
      simp only [seg, List.reverse_singleton, List.map_singleton, NV4.val]
      have hrow : o.row = l.leafB := by rw [hoEq]
      rw [← hrow, hrowsEq, hpsEq]

theorem walk4_append (π : ByteArray) (L : List Lev4) :
    ∀ (a b : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      walk4 π L (a ++ b) ns k = walk4 π L a ns fun ns' => walk4 π L b ns' k
  | [], _, _, _ => rfl
  | it :: a, b, ns, k => by
    simp only [List.cons_append, walk4]
    congr 1; funext ns'; exact walk4_append π L a b ns' k

/-- **Walk simulation over any plain `Item4` slice** (`.E`, `.K`, `.G`, `.D`, `.B`):
executes `walk4` on `tr.drop w.i`, preserves `Inv4`, and yields `EvMatch`, `NoRows`, `PowLay`, `layEnd`! -/
theorem sim_walk4_plain {P : List PE6} {os : List Open4Q} {L : List Lev4} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P ws) :
    ∀ (its : List Item4), (∀ it ∈ its, isPlain4 it = true) →
      ∀ {w : WS4Sim} {capCnt openIdx : ℕ} {lastPos : Option ℕ} {ns : NS4} {R : List Item4},
      Inv4 P os L ws w capCnt openIdx lastPos ns (its ++ R) →
      let tr := decode6 P ws
      let π := reassemble4 P tr
      let w' := (walkPlan4Sim L w its).2
      let lits := its.filterMap toItem6
      ∃ seg : List NV4, ∃ ns' : NS4,
        ns'.acc = seg ++ ns.acc ∧
        Inv4 P os L ws w' capCnt openIdx lastPos ns' R ∧
        (∀ k : NS4 → OProg Bool,
          (walk4 π L its ns k).runSeq (tr.drop w.i) = (k ns').runSeq (tr.drop w'.i)) ∧
        EvMatch M (layItems lits (laneW4 P w)) ((valsOfNV4 π seg).map toEv) ∧
        NoRows (valsOfNV4 π seg) ∧
        PowLay M (layItems lits (laneW4 P w)) ∧
        layEnd lits (laneW4 P w) = laneW4 P w'
  | [], _, w, capCnt, openIdx, lastPos, ns, R, hInv => by
    refine ⟨[], ns, rfl, hInv, fun _ => rfl, List.Forall₂.nil, ?_, ?_, rfl⟩
    · intro v hv; simp [valsOfNV4] at hv
    · intro a g hm; simp [layItems] at hm
  | it :: its, hpl, w, capCnt, openIdx, lastPos, ns, R, hInv => by
    have hpl0 := hpl it List.mem_cons_self
    have hplRest : ∀ x ∈ its, isPlain4 x = true := fun x hx => hpl x (List.mem_cons_of_mem _ hx)
    obtain ⟨seg1, ns1, hacc1, hInv1, hrun1, hspec1⟩ :=
      sim_stepItem4 hplan hlink hM hpow it (R := its ++ R) hInv
    have hm1 : stepMeta4 capCnt openIdx lastPos it = (capCnt, openIdx, lastPos) := by
      cases it <;> simp [isPlain4, stepMeta4] at hpl0 ⊢
    rw [hm1] at hInv1
    obtain ⟨seg2, ns2, hacc2, hInv2, hrun2, hev2, hnr2, hpw2, hle2⟩ :=
      sim_walk4_plain hplan hlink hM hpow its hplRest hInv1
    obtain ⟨x6, hx6⟩ := toItem6_of_plain hpl0
    have h1 : EvMatch M (layItems [x6] (laneW4 P w)) ((valsOfNV4 (reassemble4 P (decode6 P ws)) seg1).map toEv) ∧
        NoRows (valsOfNV4 (reassemble4 P (decode6 P ws)) seg1) ∧
        PowLay M (layItems [x6] (laneW4 P w)) ∧
        layEnd [x6] (laneW4 P w) = laneW4 P (stepPlan4 L w it).2 := by
      cases it <;> simp only [isPlain4, toItem6, Option.some.injEq, reduceCtorEq, Bool.false_eq_true] at hpl0 hx6
      all_goals subst hx6; exact hspec1
    have hfilt : (it :: its).filterMap toItem6 = x6 :: its.filterMap toItem6 := by
      simp [List.filterMap_cons, hx6]
    have hlayCons : layItems (x6 :: its.filterMap toItem6) (laneW4 P w) =
        layItems [x6] (laneW4 P w) ++ layItems (its.filterMap toItem6) (layEnd [x6] (laneW4 P w)) := by
      cases x6 <;> simp [layItems, layEnd]
    have hleCons : layEnd (x6 :: its.filterMap toItem6) (laneW4 P w) =
        layEnd (its.filterMap toItem6) (layEnd [x6] (laneW4 P w)) := by
      cases x6 <;> rfl
    have hvalsApp : valsOfNV4 (reassemble4 P (decode6 P ws)) (seg2 ++ seg1) =
        valsOfNV4 (reassemble4 P (decode6 P ws)) seg1 ++ valsOfNV4 (reassemble4 P (decode6 P ws)) seg2 := by
      simp [valsOfNV4]
    refine ⟨seg2 ++ seg1, ns2, by rw [hacc2, hacc1, List.append_assoc], hInv2,
      fun k => by rw [walk4, hrun1, hrun2]; rfl, ?_, ?_, ?_, ?_⟩
    · rw [hfilt, hlayCons, h1.2.2.2, hvalsApp, List.map_append]
      exact List.rel_append h1.1 hev2
    · rw [hvalsApp]; intro v hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · exact h1.2.1 v hv1
      · exact hnr2 v hv2
    · rw [hfilt, hlayCons, h1.2.2.2]; intro a g hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact h1.2.2.1 a g hm1
      · exact hpw2 a g hm2
    · rw [hfilt, hleCons, h1.2.2.2, hle2]; rfl

/-- **Top-level `VInner4Fast` `runSeq` bridge**:
reduces `(VInner4Fast F vk c (reassemble4 P (decode6 P ws))).runSeq (decode6 P ws) = some true`
to showing that `walk4` from `Inv4` at `w₀ = ⟨2, 1, 0, [], 0⟩` reaches a final `nsFin` with
`F π nsFin.acc = true`! -/
theorem VInner4Fast_runSeq_of_walk4 {F : ByteArray → List NV4 → Bool} {P : List PE6}
    {os : List Open4Q} {L : List Lev4} {s : List Item4} {isPure : Bool} {vk c : Digest} {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hP1 : P.getD 1 default = ⟨.fs 0 0, 32 + (if isPure then hdrLen4 44 else hdrLen4 43)⟩)
    (hHdr : ChildHdr4 isPure vk c (decode6 P ws))
    (hDrop2 : P.drop 2 = (walkPlan4Sim L ⟨2, 1, 0, [], 0⟩ s).1)
    (hSchOk : schedOk4B L os ⟨2, 1, 0, [], 0⟩ 0 0 none s = true)
    (hMode : if isPure then L = levsPure4_t7 ∧ s = schedPure4_t7 else L = PLeaf4_t8.levels ∧ s = schedLeaf4_t8)
    (hWalk : ∀ (ns0 : NS4),
      ns0 = ⟨if isPure then hdrLen4 44 else hdrLen4 43, ByteArray.empty, Lvm.Replay.aOf (decode6 P ws) 1, [], [], []⟩ →
      Inv4 P os L ws ⟨2, 1, 0, [], 0⟩ 0 0 none ns0 s →
      ∃ nsFin : NS4,
        (walk4 (reassemble4 P (decode6 P ws)) L s ns0
          (fun ns => .ret (F (reassemble4 P (decode6 P ws)) ns.acc &&
            decide ((reassemble4 P (decode6 P ws)).size ≤ ns.off)))).runSeq ((decode6 P ws).drop 2) =
          some true) :
    (VInner4Fast F vk c (reassemble4 P (decode6 P ws))).runSeq (decode6 P ws) = some true := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  set hdrB := if isPure then hdrLen4 44 else hdrLen4 43
  obtain ⟨hP2, h0, _, _, _, _⟩ := plan4OkB_full hplan
  have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrB := by
    rw [qOf_size6 P ws (by omega) (Lvm6.Q.hB6 hlink.size (by omega)), hP1]
  have hbody0 : (bodyTo4 tr P 0).length = 0 := rfl
  have hbody1 : (bodyTo4 tr P 1).length = 0 := by
    rw [bodyTo4_succ, h0]; simp [bodyTo4, Link4.contrib4]
  have hbody2 : (bodyTo4 tr P 2).length = hdrB := by
    rw [bodyTo4_succ, List.length_append, hbody1, Nat.zero_add,
      contrib4_fs_len hlink.size (by omega) (by rw [hP1]), hP1]; dsimp only; omega
  have hpiGe : hdrB ≤ π.size := by rw [← hbody2]; exact bodyTo4_len_le_size tr P hP2
  have h16 : 16 ≤ π.size := by
    have : 16 ≤ hdrB := by cases isPure <;> decide
    omega
  have hblHdr : Lvm.Replay.bl (π.extract 0 hdrB) = Lvm6.Q.hdrOf6 tr :=
    extract_hdr_reassemble4 hP2 h0 hP1 hsz1
  have hbEq : Lvm.u64At π 8 = le8 (Lvm6.Q.hdrOf6 tr) 8 := by
    obtain ⟨rest, hrest⟩ := bl_reassemble4_hdr tr P hP2 h0 ⟨hdrB, hP1⟩
    have hlenH : (Lvm6.Q.hdrOf6 tr).length = hdrB := by rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1]; omega
    have hu : Lvm.u64At π 8 = le8 (Lvm.Replay.bl π) 8 := by
      show (Lvm.laneAt π 8).toNat = _
      rw [Lvm.VEq.toNat_laneAt]
      simp only [le8, Fin.sum_univ_eight, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_append, List.sum_append, Lvm.Replay.get!_bl]
      norm_num
    rw [hu, hrest]
    unfold le8
    congr 1
    apply List.map_congr_left
    intro k hk
    have hk8 := List.mem_range.mp hk
    have h16h : 8 + k < (Lvm6.Q.hdrOf6 tr).length := by
      rw [hlenH]; dsimp only [hdrB]; cases isPure <;> (simp only [Bool.false_eq_true, ↓reduceIte, hdrLen4]; omega)
    rw [List.getD_append _ _ _ _ h16h]
  have hbCond : (if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44) = hdrB := by
    rw [hbEq]
    unfold ChildHdr4 at hHdr
    dsimp only [hdrB]
    cases isPure with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hHdr ⊢
      simp [hHdr.2.2.1]
    | true =>
      simp only [↓reduceIte] at hHdr ⊢
      rcases hHdr.2.2.1 with hb | hb <;> simp [hb]
  have hhdrOk : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 hdrB) = true :=
    hdrOkWith4_of_childHdr4 hP2 h0 hP1 hsz1 hHdr
  have htr01 : tr = (Lvm.Replay.qOf tr 0, Lvm.Replay.aOf tr 0) ::
      (Lvm.Replay.qOf tr 1, Lvm.Replay.aOf tr 1) :: tr.drop 2 := by
    have h0' := trace_drop_cons (tr := tr) (i := 0) (by rw [decode6_length]; omega)
    have h1' := trace_drop_cons (tr := tr) (i := 1) (by rw [decode6_length]; omega)
    simpa [List.drop_zero] using h0'.trans (congrArg _ h1')
  have hq0 : Lvm.Replay.qOf tr 0 = ⟨q0Inner4.toArray⟩ := qOf_zero_of_laneLink4 hplan hlink
  have hq1 : Lvm.Replay.qOf tr 1 = Lvm.digestBytes (Lvm.Replay.aOf tr 0) ++ π.extract 0 hdrB := by
    have h := qOf_fs_eq4 hplan hlink (i := 1) (by omega) (by rw [hP1])
    dsimp only at h
    rw [hP1, hbody1, Nat.zero_add, Nat.add_sub_cancel_left] at h
    exact h
  have hemp2 : π.extract (bodyTo4 tr P 2).length ((bodyTo4 tr P 2).length + 0) = ByteArray.empty :=
    extract_zero_empty π (bodyTo4 tr P 2).length
  have hInv0 : Inv4 P os L ws ⟨2, 1, 0, [], 0⟩ 0 0 none
      ⟨hdrB, ByteArray.empty, Lvm.Replay.aOf tr 1, [], [], []⟩ s := by
    refine ⟨le_rfl, hP2, by decide, by decide, by simp only [Nat.add_zero]; exact hbody2.symm, hpiGe, rfl,
      by exact hemp2.symm, rfl, fun c hc => absurd hc (Nat.not_lt_zero _),
      fun _ h => by simp at h, hDrop2, hSchOk⟩
  obtain ⟨_, hrunW⟩ := hWalk ⟨hdrB, ByteArray.empty, Lvm.Replay.aOf tr 1, [], [], []⟩ rfl hInv0
  unfold VInner4Fast
  dsimp only
  rw [ite_eq_right (Nat.not_lt.mpr h16), hbCond, ite_eq_right (Nat.not_lt.mpr hpiGe), hhdrOk]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [htr01, OProg.runSeq, ite_eq_left hq0, OProg.runSeq, ite_eq_left hq1]
  cases isPure with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hMode
    obtain ⟨rfl, rfl⟩ := hMode
    have hb0 : Lvm.u64At π 8 = 0 := by rw [hbEq]; exact hHdr.2.2.1
    rw [ite_eq_left (by simp [hb0])]
    exact hrunW
  | true =>
    simp only [↓reduceIte] at hMode
    obtain ⟨rfl, rfl⟩ := hMode
    have hb12 : Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2 := by rw [hbEq]; exact hHdr.2.2.1
    have hnot0 : (Lvm.u64At π 8 == 0) = false := by rcases hb12 with hb | hb <;> simp [hb]
    have h12b : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true := by rcases hb12 with hb | hb <;> simp [hb]
    rw [ite_eq_right (by simp [hnot0]), ite_eq_left h12b]
    exact hrunW

/-! ## 4. Circuit HARs & `afterV` Replay for `Leaf4` (`b = 0`) and `Pure4` (`b ∈ {1, 2}`) -/

/-! ### 4.1. Primitive `Runs` / `afterV` Bridges (`drawN`, `draws4E2`, `commit4`, `ring4`, `roundsPT`) -/

private theorem afterV_commit (ht wd : ℕ) :
    afterV (VerifierProgram.readCommitment ht wd) [.cap ht wd] = some (.ret ()) := by
  simp [afterV, VerifierProgram.readCommitment]

private theorem afterV_query (i : ℕ) (ps : List ℕ) (rows : List (List K)) :
    afterV (VerifierProgram.queryOpenings i ps) [.rows i ps rows] = some (.ret rows) := by
  simp [afterV, VerifierProgram.queryOpenings]

private theorem afterV_of_runsO_bl {β : Type} {M : Mem} {lay : List LEv} {p : VerifierProgram β} {P : β → Prop}
    (h : RunsO M (bl lay) p P) (hp : PowLay M lay) {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M lay (vs.map toEv)) : ∃ out, afterV p vs = some (.ret out) ∧ P out := by
  obtain ⟨out, h1, h2⟩ := h (powLayO_bl.mpr hp) _ (oevMatch_bl.mpr he)
  exact ⟨out, afterV_of_after p vs hn h1, h2⟩

/-- `drawN n (fun cs => .ret (cs.map e2OfE))` runs on `layItems [.D n] a` returning `draws M a n`. -/
theorem runs_drawN_ret (M : Mem) : ∀ (n a : ℕ),
    Runs M (layItems [.D n] a) (Lvm6.drawN n (fun cs => VerifierProgram.ret (cs.map e2OfE)))
      (· = draws M a n) := by
  have haux : ∀ (n a : ℕ) (pre : List E),
      Runs M (layItems [.D n] a) (Lvm6.drawN n (fun cs => VerifierProgram.ret ((pre ++ cs).map e2OfE)))
        (· = pre.map e2OfE ++ draws M a n) := by
    intro n
    induction n with
    | zero =>
      intro a pre _ evs he
      cases he
      exact ⟨(pre ++ []).map e2OfE, rfl, by simp [draws]⟩
    | succ n ih =>
      intro a pre hpw evs he
      simp only [layItems, List.append_nil, List.range_succ_eq_map, List.map_cons, List.map_map,
        Nat.mul_zero, Nat.add_zero] at he hpw
      cases he with
      | cons h0 hrest =>
        rename_i ev evs'
        cases ev with
        | sample c =>
          have hc : e2OfE c = ev2 M (ld2 a) := by
            show (⟨c.limb 0, c.limb 1⟩ : E2) = ⟨lk M a, lk M (a + 1)⟩
            rw [h0.1, h0.2.1]
          have hlay : (List.map ((fun j => LEv.d (a + 9 * j) 0) ∘ Nat.succ) (List.range n)) =
              layItems [.D n] (a + 9) := by
            simp only [layItems, List.append_nil, List.map_map, Function.comp_def]
            exact List.map_congr_left fun j _ => by congr 1; omega
          rw [hlay] at hrest
          have hpw' : PowLay M (layItems [.D n] (a + 9)) := fun x g hx => by
            rw [← hlay] at hx; exact hpw x g (List.mem_cons_of_mem _ hx)
          obtain ⟨out, hout, hEq⟩ := ih (a + 9) (pre ++ [c]) hpw' evs' hrest
          have heqF : (fun cs => VerifierProgram.ret (((pre ++ [c]) ++ cs).map e2OfE)) =
              (fun cs => VerifierProgram.ret ((pre ++ c :: cs).map e2OfE)) := by
            funext cs; simp [List.append_assoc]
          rw [heqF] at hout
          refine ⟨out, hout, ?_⟩
          rw [hEq, List.map_append, List.map_singleton, hc, List.append_assoc, List.singleton_append]
          congr 1
          simp only [draws, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero]
          congr 1
          exact List.map_congr_left fun j _ => by simp only [Function.comp_def]; congr 2; omega
        | _ => exact absurd h0 (by simp [EvM])
  intro n a
  simpa using haux n a []

theorem runs_draws4E2 (M : Mem) (k a : ℕ) :
    Runs M (layItems [.D (k + 1)] a) (draws4E2 k) (· = draws M a (k + 1)) := by
  rw [draws4E2_eq_drawN]
  exact runs_drawN_ret M (k + 1) a

theorem roundsPT_eq_roundsP4 (g : ℕ) (hg : g ≤ 64) : ∀ n,
    Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T (2 ^ (64 - g)) n =
      Lvm6.Whir.roundsP Lvm6.Whir.chalE2 g n
  | 0 => rfl
  | n + 1 => by
    unfold Lvm6.Whir.roundsPT Lvm6.Whir.roundsP
      Lvm6.Whir.roundPT Lvm6.Whir.roundP
    rw [roundsPT_eq_roundsP4 g hg n, Lvm6.Whir.chalE2T_toChal,
      show Lvm6.Whir.chalE2T.grpT (2 ^ (64 - g)) 1 = Lvm6.Whir.chalE2.grp g 1 from
        Lvm6.grp6T_two_pow hg 1]

/-- Commit phase `afterV`: `[.cap 22 wd]` + plain `[.D 42, .E 2]` -> `commit4 wd`. -/
theorem commit4_afterV {M : Mem} (wd a : ℕ) {vc1 : List V.Val}
    (hp : PowLay M (layItems [.D 42, .E 2] a)) (hn : NoRows vc1)
    (he : EvMatch M (layItems [.D 42, .E 2] a) (vc1.map toEv)) :
    afterV (commit4 wd) (.cap 22 wd :: vc1) =
      some (.ret [(fun pt => eqPt ((draws M a 42).take 21) pt, ev2 M (ld2 (a + 9 * 42))),
                  (fun pt => eqPt ((draws M a 42).drop 21) pt, ev2 M (ld2 (a + 9 * 42 + 2)))]) := by
  have hlay : layItems [.D 42, .E 2] a =
      layItems [.D 42] a ++ (layItems [.E 1] (a + 9 * 42) ++ (layItems [.E 1] (a + 9 * 42 + 2) ++ [])) := by
    simp only [layItems, List.append_nil, List.append_assoc, List.range_succ, List.range_zero,
      List.nil_append, List.map_append, List.map_singleton, List.cons_append]
    rfl
  have hR : Runs M (layItems [.D 42, .E 2] a)
      (draws4E2 41 >>= fun zv => e2Read >>= fun y1 => e2Read >>= fun y2 =>
        pure [(fun pt => eqPt (zv.take 21) pt, y1), (fun pt => eqPt (zv.drop 21) pt, y2)])
      (· = [(fun pt => eqPt ((draws M a 42).take 21) pt, ev2 M (ld2 (a + 9 * 42))),
            (fun pt => eqPt ((draws M a 42).drop 21) pt, ev2 M (ld2 (a + 9 * 42 + 2)))]) := by
    rw [hlay]
    refine runs_bind (runs_draws4E2 M 41 a) fun zv hzv =>
      runs_bind (runs_e2Read' M (a + 9 * 42)) fun y1 hy1 =>
        runs_bind (runs_e2Read' M (a + 9 * 42 + 2)) fun y2 hy2 =>
          runs_pure (by rw [hzv, hy1, hy2])
  obtain ⟨out, hout, hEq⟩ := afterV_of_runs hR hp hn he
  subst hEq
  have hcap : afterV (VerifierProgram.readCommitment 22 wd) [.cap 22 wd] = some (.ret ()) :=
    afterV_commit 22 wd
  unfold commit4
  rw [show V.Val.cap 22 wd :: vc1 = [.cap 22 wd] ++ vc1 from rfl, afterV_bind_append _ hcap vc1]
  exact hout

/-! ### 4.2. Single-Slice Ring HAR (`ringPhaseLeafGen_har`) & `ccPreL_ok` -/

theorem placeLeafC_map {α β : Type} (f : α → β) (rt : α) (st : List α) :
    (Lvm6.Leaf.Dep.placeLeafC rt st).map f = Lvm6.Leaf.Dep.placeLeafC (f rt) (st.map f) := by
  simp [Lvm6.Leaf.Dep.placeLeafC, List.map_append, List.map_take, List.map_drop]

theorem placeLeafC_eq_whir (rt : StackClaim6) (st : List StackClaim6) :
    Lvm6.Leaf.Dep.placeLeafC rt st = Whir4Ext.placeLeafC rt st := rfl

theorem runsO_ring4 (M : Mem) {g : ℕ} (hg : g ≤ 64) (sl : SliceClaim) (st : List StackClaim6)
    (sv vs : List C2) (a : ℕ) (v : C2)
    (hv : List.ofFn sl.s = sv.map (ev2 M) → st.map (·.2) = vs.map (ev2 M) →
      ev2 M v = (claimOf4 sl st
        (((Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).ft.map (ev2 M),
          (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).gt.map (ev2 M)),
         ev2 M (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).lam)).2) :
    RunsO M (bl (layItems [.B, .G g, .D 16] a)) (ring4 g sl st)
      (fun out => List.ofFn sl.s = sv.map (ev2 M) → st.map (·.2) = vs.map (ev2 M) →
        out = claimOf4 sl st
          (((Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).ft.map (ev2 M),
            (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).gt.map (ev2 M)),
           ev2 M (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).lam) ∧ ev2 M v = out.2) := by
  intro hpw
  have e : bl (layItems [.B, .G g, .D 16] a) =
      [.b (.d a 0)] ++ ([.b (.k (a + 9))] ++
        (([.b (.d (a + 9 + 1) g)] ++
          (bl ((List.range 16).map fun i => LEv.d (a + 9 + 10 + 9 * i) 0) ++ [])) ++ ([] ++ []))) := by
    simp [layItems, layEnd, bl]
  have hpow : kToNat (lk M (a + 9 + 1 + 2)) < 2 ^ (64 - g) :=
    hpw (a + 9 + 1) g (by rw [e]; simp)
  rw [e] at hpw ⊢
  have hS : RunsO M ([.b (.d (a + 9 + 1) g)] ++
      (bl ((List.range 16).map fun i => LEv.d (a + 9 + 10 + 9 * i) 0) ++ []))
      (VerifierProgram.sampleChallenges 17)
      (fun cs => cs.map e2OfE = ev2 M (ld2 (a + 9 + 1)) :: draws M (a + 9 + 10) 16 ∧
        powOK g (cs.headD 0)) := by
    show RunsO M _ (VerifierProgram.sampleChallenge >>= fun x =>
      VerifierProgram.sampleChallenges 16 >>= fun xs => pure (x :: xs)) _
    refine runsO_bind (runsO_sample M (a + 9 + 1) g) fun x hx =>
      runsO_bind (runsO_samples M 16 (a + 9 + 10)) fun xs hxs =>
        runsO_pure ⟨by rw [List.map_cons, hx.1, hxs], ?_⟩
    rw [List.headD_cons, powOK_iff_lane2 hg, hx.2]
    exact hpow
  unfold ring4 ringBody4
  refine runsO_bind (runsO_sep M a) (fun _ _ =>
    runsO_bind (p := VerifierProgram.readScalar) (runsO_readScalar M (a + 9)) fun _ _ =>
      runsO_bind (p := VerifierProgram.sampleChallenges 17) hS fun cs hcs =>
        runsO_bind (runsO_require hcs.2) fun _ _ => runsO_pure ?_) hpw
  intro h1 h2
  have hO : ringOut4 cs = (((Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).ft.map (ev2 M),
      (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).gt.map (ev2 M)),
      ev2 M (Lvm6.Leaf.Dep.ringLeafCells (a + 9) v).lam) := by
    have b0 := ans_slice hcs.1 0 8 (by omega)
    have b1 := ans_slice hcs.1 8 8 (by omega)
    simp only [List.drop_zero, Nat.zero_add] at b0
    simp only [ringOut4, Lvm6.Leaf.Dep.ringLeafCells, List.map_map, Function.comp_def, b0, b1]
    rw [ground_ansE hcs.1 (j := 16) (by omega)]
  rw [hO]
  exact ⟨rfl, hv h1 h2⟩

/-- **HAR of 1-slice `ringPhaseLeafGen`**: matches `ring4 g sl st` on `[.B, .G g, .D 16]`. -/
theorem ringPhaseLeafGen_har {c : Ctx} {M : Mem} {g : ℕ} (hg : g ≤ 64)
    (sl : SliceClaim) (st : List StackClaim6) (sv vs : List C2) (a : ℕ) (gate : Cell) :
    HsA c M (Lvm6.Leaf.Dep.ringPhaseLeafGen g sv vs a gate) fun rp =>
      RunsO M (bl (layItems [.B, .G g, .D 16] a)) (ring4 g sl st)
        (fun out => List.ofFn sl.s = sv.map (ev2 M) → st.map (·.2) = vs.map (ev2 M) →
          out = claimOf4 sl st ((rp.ft.map (ev2 M), rp.gt.map (ev2 M)), ev2 M rp.lam) ∧
            ev2 M rp.val = out.2) := by
  dsimp only [Lvm6.Leaf.Dep.ringPhaseLeafGen]
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Const (FE2.ofK FK.x) _) fun x hx =>
      hs_bind (tgt_ev2 hz hx sv _ _) fun tT hT =>
        hs_bind (hs_hornerG hz _ (Lvm6.Leaf.Dep.placeLeafC tT vs)) fun v hv => hs_pure ?_)
  refine runsO_ring4 M hg sl st sv vs a v fun h1 h2 => ?_
  simp only [claimOf4, Lvm6.Ring.batch]
  rw [← placeLeafC_eq_whir, placeLeafC_map, ← List.length_map (f := fun c : StackClaim6 => c.2),
    placeLeafC_map, dotF_powersF, h2]
  simp only [Lvm6.ringOf, Lvm6.Ring.ringClaim, h1]
  dsimp only [Lvm6.Leaf.Dep.ringLeafCells] at hT ⊢
  rw [← hT, ← placeLeafC_map]
  show FE2.toE2 (v.val M) = _
  rw [hv, toE2_polyEvalF, ← Lvm6.QC.map_ev2]
  rfl

/-- **`ccPreL` HAR**: computes `z = 0`, `one = 1`, and the 4 tree claim values `dd[m] + eqAtF ρ 0 * δ[m]`. -/
theorem hs_ccPreL {c : Ctx} {M : Mem} (t : TreeOutC) :
    Hs c M (Lvm6.Leaf.Dep.ccPreL t) fun pr =>
      pr.1.val M = 0 ∧ ev2 M pr.2.1 = 1 ∧
      pr.2.2.map (ev2 M) = (List.range 4).map fun m =>
        (t.dd.map (ev2 M)).getD m 0 + eqAtF (t.ρ.map (ev2 M)) 0 * kF (kv M (t.δ.getD m pr.1.re)) := by
  unfold Lvm6.Leaf.Dep.ccPreL
  refine hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Const 1 z) fun one hone => ?_
  have hz2 : ev2 M z = 0 := Lvm6.QC.ev2_of_zero hz
  have hone2 : ev2 M one = 1 := ev2_one' hone
  have hzk : kv M z.re = 0 := kv_re_zero hz2
  refine hs_bind (hs_eqAtG hz hone2 t.ρ 0) fun e he =>
    hs_bind (hs_mapB_eq (g := fun m => (t.dd.map (ev2 M)).getD m 0 +
        eqAtF (t.ρ.map (ev2 M)) 0 * kF (kv M (t.δ.getD m z.re))) (List.range 4) fun m _ =>
      hs_mono (hs2_mul e ⟨t.δ.getD m z.re, z.re⟩ (t.dd.getD m z)) fun r hr => by
        rw [hr, he, Lvm6.QC.ev2_getD hz2, ev2_mk, hzk, add_comm]; rfl) fun tv htv => hs_pure ⟨hz, hone2, htv⟩

/-! ### 4.3. 4-ary Level-0 Value Gadgets (`valsGenW128Tree96_ok`, `valsGenW128N98_ok`) & `fpGenHorner10_5_ok` -/

private theorem ev2_laneCN {M : Mem} {zk : Cell} (hzk : kv M zk = 0) (N : ℕ)
    (r : List (Option ℕ)) (s : ℕ) :
    ev2 M (laneCN N zk r s) = algebraMap K E2 ((r.map (lw M)).getD (N - 1 - s) 0) := by
  rw [laneCN, ev2_mk, kv_entC hzk, hzk, getD_rowsOf]; rfl

theorem hs_valAtW128Tree96 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (κ : ℕ) (hk : ConstsOK M z (max (κ + 1) 7) k)
    {rc : List RndC} {rs : List (Lvm6.Whir.Rnd E2)} (hrep : RndsRep M rc rs)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Hs c M (valAtW128Tree96 z one k κ rc hi pc r) fun o =>
      (ev2 M o.1, o.2.map (ev2 M)) =
        (foldN (algebraMap K E2 (kv M pc)) 7 rs (lane4KTree96 (r.map (lw M))) 0 -
            (Lvm6.Whir.highF κ 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M pc)),
         (List.range (max (κ + 1) 7)).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) 7 - 1) ≤ max (κ + 1) 7 := by omega
  unfold valAtW128Tree96
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi' => (hk i hi').1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws =>
    hs_bind (hs2_mapB _ (fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _
      fun i hi' => hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi')).2 (by
        have := List.mem_range.mp hi'; rw [hws i (by omega), zero_add])) fun nws hnws => ?_
  have hn : ∀ i < max (κ + 1) 7, ev2 M (nws.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi' => by
    rw [ev2_getDz hnws hz, Lvm6.QC.getD_range_map _ _ hi']
  refine hs_bind (hs2_mapB _ (fun s => algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc))) _
      fun s hs' => hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs') (le_max_right _ _)))
    fun novs hnovs => hs_bind (hs2_dot z _) fun d hd => hs_bind (hs2_mul _ d z) fun hv hhv =>
    hs_bind (hs_foldGTree96 hz _ rc rs hrep _ (lane4KTree96 (r.map (lw M)))
      (fun n hn' => by
        rw [Lvm6.QC.getD_range_map _ _ (by omega : n < 96), ev2_laneCN hzk]
        simp [lane4KTree96, leaf4LaneIdx, hn'])
      (fun q hq t ht => by
        rw [Lvm6.QC.getD_range_map _ _ (by omega : 64 + 8 * q + t < 96), ev2_laneCN hzk]
        have h1 : ¬ (64 + 16 * q + t < 64) := by omega
        have h2 : 64 + 16 * q + t < 128 := by omega
        have hdiv : (64 + 16 * q + t - 64) / 16 = q := by omega
        have hmod : (64 + 16 * q + t - 64) % 16 = t := by omega
        simp [lane4KTree96, leaf4LaneIdx, h1, h2, hdiv, hmod, ht])
      (fun q hq t ht => by
        have h1 : ¬ (64 + 16 * q + 8 + t < 64) := by omega
        have h2 : 64 + 16 * q + 8 + t < 128 := by omega
        have hmod : ¬ ((64 + 16 * q + 8 + t - 64) % 16 < 8) := by omega
        simp [lane4KTree96, leaf4LaneIdx, h1, h2, hmod]))
    fun fv hfv => hs_bind (hs2_add fv hv) fun o ho => hs_pure ?_
  have hL : ((List.range 7).map fun s => (hi.getD s z, novs.getD s z)).map
      (fun e => ev2 M e.1 * ev2 M e.2) = (List.range 7).map fun s =>
        (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun s hs' => ?_
    simp only [Function.comp_apply]
    rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, Lvm6.QC.getD_range_map _ _ (List.mem_range.mp hs')]
  refine Prod.ext ?_ hnws
  show ev2 M o = _
  rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL,
    Lvm6.QC.eval_highF, CharTwo.sub_eq_add]

theorem hs_valAtW128N98 {c : Ctx} {M : Mem} {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (k : List C2 × List C2) (κ : ℕ) (hk : ConstsOK M z (max (κ + 1) 7) k)
    {rc : List RndC} {rs : List (Lvm6.Whir.Rnd E2)} (hrep : RndsRep M rc rs)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Hs c M (valAtW128N98 z one k κ rc hi pc r) fun o =>
      (ev2 M o.1, o.2.map (ev2 M)) =
        (foldN (algebraMap K E2 (kv M pc)) 7 rs (lane4KContig 98 (r.map (lw M))) 0 -
            (Lvm6.Whir.highF κ 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M pc)),
         (List.range (max (κ + 1) 7)).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (LeanVM.Protocol.Whir.vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) 7 - 1) ≤ max (κ + 1) 7 := by omega
  unfold valAtW128N98
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi' => (hk i hi').1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws =>
    hs_bind (hs2_mapB _ (fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc))) _
      fun i hi' => hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi')).2 (by
        have := List.mem_range.mp hi'; rw [hws i (by omega), zero_add])) fun nws hnws => ?_
  have hn : ∀ i < max (κ + 1) 7, ev2 M (nws.getD i z) =
      algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M pc)) := fun i hi' => by
    rw [ev2_getDz hnws hz, Lvm6.QC.getD_range_map _ _ hi']
  refine hs_bind (hs2_mapB _ (fun s => algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc))) _
      fun s hs' => hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs') (le_max_right _ _)))
    fun novs hnovs => hs_bind (hs2_dot z _) fun d hd => hs_bind (hs2_mul _ d z) fun hv hhv =>
    hs_bind (hs_foldG98 hz _ rc rs hrep _ (lane4KContig 98 (r.map (lw M)))
      (fun n hn' => by
        rw [Lvm6.QC.getD_range_map _ _ hn', ev2_laneCN hzk]
        simp [lane4KContig, hn'])
      (fun n hn' => by simp [lane4KContig, show ¬ n < 98 by omega]))
    fun fv hfv => hs_bind (hs2_add fv hv) fun o ho => hs_pure ?_
  have hL : ((List.range 7).map fun s => (hi.getD s z, novs.getD s z)).map
      (fun e => ev2 M e.1 * ev2 M e.2) = (List.range 7).map fun s =>
        (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (LeanVM.Protocol.Whir.novelAt s (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun s hs' => ?_
    simp only [Function.comp_apply]
    rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, Lvm6.QC.getD_range_map _ _ (List.mem_range.mp hs')]
  refine Prod.ext ?_ hnws
  show ev2 M o = _
  rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL,
    Lvm6.QC.eval_highF, CharTwo.sub_eq_add]

private theorem vals4KStd_eq_foldN (laneFn : List K → ℕ → E2) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ}
    (rs : List (Lvm6.Whir.Rnd E2)) (hi : List E2) (ps : Fin t → Fin (2 ^ h))
    (rows : List (List K)) (k : Fin t) :
    vals4KStd laneFn h ℓ κ hh rs hi ps rows k =
      foldN (algebraMap K E2 (K.ofBits (ps k))) ℓ rs (laneFn (rows.getD k [])) 0 -
        (Lvm6.Whir.highF κ ℓ hi).eval (algebraMap K E2 (K.ofBits (ps k))) := by
  unfold vals4KStd
  rw [foldRowE_nat _ ℓ rs (laneFn (Lvm6.Whir.rowAt rows k)) Lvm6.Whir.lane0]
  rfl

theorem valsGenW128Tree96_ok (t : ℕ) (c : Ctx) (M : Mem)
    (rc : List RndC) (rs : List (Lvm6.Whir.Rnd E2)) (hrep : RndsRep M rc rs) :
    ValsWAt (t := t) c M (vals4KStd lane4KTree96 22 7 14 (by norm_num) rs) 15
      (valsGenW128Tree96 22 14 rc) := by
  intro hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre 14 7 gate) fun e ⟨hz, hone, hk⟩ => ?_)
  refine hs_bind (hs_mapB2 _
    (fun k => (foldN (algebraMap K E2 (kv M (ps.getD k gate))) 7 rs (lane4KTree96 ((rows.getD k []).map (lw M))) 0 -
        (Lvm6.Whir.highF 14 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))),
      (List.range 15).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M (ps.getD k gate)))))
    (fun o => (ev2 M o.1, o.2.map (ev2 M)))
    (fun k => hs_valAtW128Tree96 hz hone e.2.2 14 hk hrep hi _ _) _) fun prs hprs => hs_pure ⟨?_, ?_⟩
  · intro p hp
    have hcs : (prs.map Prod.fst).map (ev2 M) = (List.range ps.length).map fun k =>
        foldN (algebraMap K E2 (kv M (ps.getD k gate))) 7 rs (lane4KTree96 ((rows.getD k []).map (lw M))) 0 -
          (Lvm6.Whir.highF 14 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))) := by
      have := congrArg (List.map Prod.fst) hprs
      simp only [List.map_map] at this ⊢; exact this
    have hlen : ps.length = t := by simpa [Lvm6.QC.posOf] using congrArg List.length hp
    rw [hcs]
    apply List.ext_getElem (by simp [hlen])
    intro k h1 _
    have hk' : k < t := by simpa [hlen] using h1
    have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
      have e' := congrArg (fun l => l[k]?) hp
      simp only [Lvm6.QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
        List.getElem?_ofFn, Option.map_some, hk', ↓reduceDIte] at e'
      exact Option.some.inj e'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [vals4KStd_eq_foldN, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
    congr 3
    show (rows.getD k []).map (lw M) = (rows.map (·.map (lw M))).getD k []
    rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
  · show (prs.map Prod.snd).map (·.map (ev2 M)) = _
    have := congrArg (List.map Prod.snd) hprs
    simp only [List.map_map] at this ⊢
    rw [← map_range_getD _ ps gate]; exact this

theorem valsGenW128N98_ok (t : ℕ) (c : Ctx) (M : Mem)
    (rc : List RndC) (rs : List (Lvm6.Whir.Rnd E2)) (hrep : RndsRep M rc rs) :
    ValsWAt (t := t) c M (vals4KStd (lane4KContig 98) 22 7 14 (by norm_num) rs) 15
      (valsGenW128N98 22 14 rc) := by
  intro hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre 14 7 gate) fun e ⟨hz, hone, hk⟩ => ?_)
  refine hs_bind (hs_mapB2 _
    (fun k => (foldN (algebraMap K E2 (kv M (ps.getD k gate))) 7 rs (lane4KContig 98 ((rows.getD k []).map (lw M))) 0 -
        (Lvm6.Whir.highF 14 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))),
      (List.range 15).map fun i => algebraMap K E2 (LeanVM.Protocol.Whir.normVanishingAt i (kv M (ps.getD k gate)))))
    (fun o => (ev2 M o.1, o.2.map (ev2 M)))
    (fun k => hs_valAtW128N98 hz hone e.2.2 14 hk hrep hi _ _) _) fun prs hprs => hs_pure ⟨?_, ?_⟩
  · intro p hp
    have hcs : (prs.map Prod.fst).map (ev2 M) = (List.range ps.length).map fun k =>
        foldN (algebraMap K E2 (kv M (ps.getD k gate))) 7 rs (lane4KContig 98 ((rows.getD k []).map (lw M))) 0 -
          (Lvm6.Whir.highF 14 7 (hi.map (ev2 M))).eval (algebraMap K E2 (kv M (ps.getD k gate))) := by
      have := congrArg (List.map Prod.fst) hprs
      simp only [List.map_map] at this ⊢; exact this
    have hlen : ps.length = t := by simpa [Lvm6.QC.posOf] using congrArg List.length hp
    rw [hcs]
    apply List.ext_getElem (by simp [hlen])
    intro k h1 _
    have hk' : k < t := by simpa [hlen] using h1
    have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
      have e' := congrArg (fun l => l[k]?) hp
      simp only [Lvm6.QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
        List.getElem?_ofFn, Option.map_some, hk', ↓reduceDIte] at e'
      exact Option.some.inj e'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [vals4KStd_eq_foldN, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
    congr 3
    show (rows.getD k []).map (lw M) = (rows.map (·.map (lw M))).getD k []
    rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
  · show (prs.map Prod.snd).map (·.map (ev2 M)) = _
    have := congrArg (List.map Prod.snd) hprs
    simp only [List.map_map] at this ⊢
    rw [← map_range_getD _ ps gate]; exact this

theorem fpGenHorner10_5_ok : FpAt finLeaf4Std.Fv fpGenHorner10_5 := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPre10 gate) fun e ⟨hz, hone, hk⟩ => ?_)
  refine hs_mono (hs2_mapB _ (fun k => fpV 9 5 (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ => hs_fpAtHorner10_5 hz hone e.2.2 hk sc _) fun fs hfs p hp => ?_
  have hlen : ps.length = finLeaf4Std.Fv.t := by simpa [Lvm6.QC.posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem (by simp [hlen])
  intro k h1 _
  have hk' : k < finLeaf4Std.Fv.t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk'⟩ : ℕ) := by
    have e' := congrArg (fun l => l[k]?) hp
    simp only [Lvm6.QC.posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some, hk', ↓reduceDIte] at e'
    exact Option.some.inj e'
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV 9 5 (sc.map (ev2 M)) (kv M ps[k]) =
    (Lvm6.Whir.fpolyE 9 5 (sc.map (ev2 M)) Lvm6.Whir.lane0).eval (algebraMap K E2 (K.ofBits (p ⟨k, hk'⟩)))
  rw [eval_fpolyE, ← hpk, ofBits_kToNat]

theorem fv4KStd_eq_fvE20_5 (rs : List (Lvm6.Whir.Rnd E2)) :
    fv4KStd lane4E2 20 5 (by norm_num) (t := 20) rs =
      Lvm6.Whir.fvE false 20 5 (by norm_num) (t := 20) rs := by
  funext ps rows k
  rfl

/-! ### 4.4. Multi-Group Batch Weight (`wBatchGMulti`), 2-OOD Claim & Weight Glue (`claimGlue2G`, `glueGW2`) -/

theorem hs_eqTreeScaledG {c : Ctx} {M : Mem} {z : C2} (hz : ev2 M z = 0) :
    ∀ (vs : List C2) (base : C2),
      Hs c M (eqTreeScaledG z base vs) fun out =>
        out.map (ev2 M) = (List.range (2 ^ vs.length)).map fun i =>
          ev2 M base * eqAtF (vs.map (ev2 M)) i
  | [], base => hs_pure (by simp)
  | v :: vs, base => by
    unfold eqTreeScaledG
    refine hs_bind (hs_eqTreeScaledG hz vs base) fun rest hrest => ?_
    refine hs_bind (hs_mapB2 _
      (fun a => (ev2 M a * (1 + ev2 M v), ev2 M a * ev2 M v))
      (fun p => (ev2 M p.1, ev2 M p.2))
      (fun a => hs_bind (hs2_mul a v z) fun av hav =>
        hs_bind (hs2_add a av) fun a0 ha0 => hs_pure (by
          rw [ha0, hav, hz, add_zero]; exact Prod.ext (by ring) rfl))
      rest) fun prs hprs => hs_pure ?_
    have hflat : (prs.flatMap fun p => [p.1, p.2]).map (ev2 M) =
        (rest.map (ev2 M)).flatMap fun x => [x * (1 + ev2 M v), x * ev2 M v] := by
      have h1 : ∀ (l : List (C2 × C2)) (r : List C2),
          l.map (fun p => (ev2 M p.1, ev2 M p.2)) = r.map (fun a => (ev2 M a * (1 + ev2 M v), ev2 M a * ev2 M v)) →
          (l.flatMap fun p => [p.1, p.2]).map (ev2 M) =
            (r.map (ev2 M)).flatMap fun x => [x * (1 + ev2 M v), x * ev2 M v] := by
        intro l
        induction l with
        | nil => intro r hr; cases r <;> simp at hr ⊢
        | cons p ps ih =>
          intro r hr; cases r with
          | nil => simp at hr
          | cons a as =>
            simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hr
            simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
              hr.1.1, hr.1.2, ih as hr.2]
      exact h1 prs rest hprs
    rw [hflat, hrest]
    have hsumConst : ∀ {α : Type} (L : List α), (L.map (fun _ => (2 : ℕ))).sum = L.length * 2 := by
      intro α L; induction L with
      | nil => simp
      | cons _ xs ih => simp [ih]; omega
    have hlen : (((List.range (2 ^ vs.length)).map fun i => ev2 M base * eqAtF (vs.map (ev2 M)) i).flatMap
        fun x => [x * (1 + ev2 M v), x * ev2 M v]).length = 2 ^ (v :: vs).length := by
      rw [List.length_flatMap]
      have hsum := hsumConst ((List.range (2 ^ vs.length)).map fun i => ev2 M base * eqAtF (vs.map (ev2 M)) i)
      simpa [List.length_cons, pow_succ] using hsum
    apply List.ext_getElem (by simp [hlen])
    intro k hk _
    have hk' : k < 2 ^ (v :: vs).length := by simpa [hlen] using hk
    have hq : k / 2 < 2 ^ vs.length := by rw [List.length_cons, pow_succ] at hk'; omega
    have hr2 : k % 2 < 2 := Nat.mod_lt k (by decide)
    have hidx : k = (k / 2) * 2 + k % 2 := (Nat.div_add_mod' k 2).symm
    have hget : ∀ (L : List E2) (f : E2 → List E2) (hfl : ∀ x, (f x).length = 2),
        ∀ j (hj : j < L.length) b (hb : b < 2), (L.flatMap f)[j * 2 + b]'(by
          have hl : (L.flatMap f).length = L.length * 2 := by
            rw [List.length_flatMap]
            have hmap : L.map (fun x => (f x).length) = L.map (fun _ => 2) :=
              List.map_congr_left fun x _ => hfl x
            rw [hmap, hsumConst]
          omega) = (f L[j])[b]'(by rw [hfl]; exact hb) := by
      intro L f hfl j hj b hb
      induction L generalizing j with
      | nil => simp at hj
      | cons x xs ih =>
        cases j with
        | zero =>
          simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem_append_left (by rw [hfl]; exact hb)]
        | succ j =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [hfl]; omega)]
          have hsub : (j + 1) * 2 + b - (f x).length = j * 2 + b := by rw [hfl]; omega
          simpa [hsub] using ih j (by simpa using hj)
    have hgd := hget ((List.range (2 ^ vs.length)).map fun i => ev2 M base * eqAtF (vs.map (ev2 M)) i)
      (fun x => [x * (1 + ev2 M v), x * ev2 M v]) (fun _ => rfl) (k / 2) (by simpa using hq) (k % 2) hr2
    simp only [List.getElem_map, List.getElem_range] at hgd ⊢
    have hidxEq : ∀ {α : Type} {l : List α} {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
        i = j → l[i] = l[j] := fun _ _ h => by subst h; rfl
    have hgdK : (((List.range (2 ^ vs.length)).map fun i => ev2 M base * eqAtF (vs.map (ev2 M)) i).flatMap
        fun x => [x * (1 + ev2 M v), x * ev2 M v])[k] =
        ([ev2 M base * eqAtF (vs.map (ev2 M)) (k / 2) * (1 + ev2 M v),
          ev2 M base * eqAtF (vs.map (ev2 M)) (k / 2) * ev2 M v])[k % 2] :=
      (hidxEq _ _ hidx).trans hgd
    rw [hgdK]
    simp only [List.map_cons, Lvm.E2V.eqAtF]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hb0 | hb1
    · simp only [hb0, show ¬ (0 = 1) by decide, ↓reduceIte, List.getElem_cons_zero]; ring
    · simp only [hb1, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]; ring

/-- Multi-claim batch gadget predicate (generalizing `ClaimAt` to fans returning `List C2`). -/
def ClaimsAt (Pre : Mem → Prop) (cs : List Lvm6.Ring.Claim)
    (G : List C2 → Cell → BM (List C2)) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (x : List C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G x gate) fun os => os.map (ev2 M) = cs.map fun cl => cl.1 (x.map (ev2 M))

theorem wSingle_ok {Pre : Mem → Prop} {cl : Lvm6.Ring.Claim} {G : List C2 → Cell → BM C2}
    (h : ClaimAt Pre cl G) : ClaimsAt Pre [cl] (wSingle G) :=
  fun c M hP x gate hg => hsA_bind (h c M hP x gate hg) fun v hv =>
    hsA_pure (by simp [hv])

/-- `ClaimsAt` at fixed point length `n` (used for `M = 21` where `x.length = 21`). -/
def ClaimsAtN (n : ℕ) (Pre : Mem → Prop) (cs : List Lvm6.Ring.Claim)
    (G : List C2 → Cell → BM (List C2)) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (x : List C2), x.length = n → ∀ (gate : Cell), gate.val M = 1 →
    HsA c M (G x gate) fun os => os.map (ev2 M) = cs.map fun cl => cl.1 (x.map (ev2 M))

theorem wSingle_okN (n : ℕ) {Pre : Mem → Prop} {cl : Lvm6.Ring.Claim} {G : List C2 → Cell → BM C2}
    (h : ClaimAt Pre cl G) : ClaimsAtN n Pre [cl] (wSingle G) :=
  fun c M hP x _ gate hg => wSingle_ok h c M hP x gate hg

theorem eqBitsFanG_okN (n : ℕ) (Pre : Mem → Prop) (pre : List C2) (preV : List E2)
    (loLen hiVal hiLen count : ℕ) (hcnt : count ≤ 2 ^ loLen)
    (hfit : preV.length + loLen + hiLen ≤ n) (vs : ℕ → E2)
    (hpre : ∀ M, Pre M → pre.map (ev2 M) = preV) :
    ClaimsAtN n Pre
      ((List.range count).map fun m =>
        (fun pt => eqPt (preV ++ bitsF (hiVal * 2 ^ loLen + m) (loLen + hiLen)) pt, vs m))
      (eqBitsFanG pre loLen hiVal hiLen count) := by
  intro c M hP x hxlen gate _
  have hpreEq := hpre M hP
  have hpreLen : pre.length = preV.length := by rw [← hpreEq, List.length_map]
  have hloLen : ((x.drop pre.length).take loLen).length = loLen := by simp [hxlen, hpreLen]; omega
  unfold eqBitsFanG
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Const 1 z) fun one hone => ?_)
  have hz2 := Lvm6.QC.ev2_of_zero hz
  have hone2 := ev2_one' hone
  refine hs_bind (hs_eqPtG hz hone2 _ _) fun ePre hePre =>
    hs_bind (hs_eqAtG hz hone2 _ _) fun eHi heHi =>
      hs_bind (hs2_mul ePre eHi z) fun base hbase =>
        hs_bind (hs_eqTreeScaledG hz2 _ base) fun tree htree => hs_pure ?_
  rw [List.map_take, htree, ← List.map_take, hloLen, List.take_range, Nat.min_eq_left hcnt, List.map_map]
  refine List.map_congr_left fun m hm => ?_
  have hm' : m < 2 ^ loLen := lt_of_lt_of_le (List.mem_range.mp hm) hcnt
  simp only [Function.comp_def]
  rw [hbase, hz2, add_zero, hePre, heHi, hpreEq, eqPt_append, eqPt_comm (bitsF _ _), eqPt_bitsF]
  simp only [List.map_take, List.map_drop, hpreLen]
  have hsplit : ((x.map (ev2 M)).drop preV.length).take (loLen + hiLen) =
      ((x.map (ev2 M)).drop preV.length).take loLen ++
        (((x.map (ev2 M)).drop (preV.length + loLen)).take hiLen) := by
    rw [List.take_add, List.drop_drop]
  rw [hsplit, eqAtF_append, show (((x.map (ev2 M)).drop preV.length).take loLen).length = loLen by
      simp [hxlen]; omega,
    eqAtF_mod _ (hiVal * 2 ^ loLen + m), show (((x.map (ev2 M)).drop preV.length).take loLen).length = loLen by
      simp [hxlen]; omega,
    show (hiVal * 2 ^ loLen + m) % 2 ^ loLen = m by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm'],
    show (hiVal * 2 ^ loLen + m) / 2 ^ loLen = hiVal by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos loLen), Nat.div_eq_of_lt hm', Nat.zero_add]]
  ring

theorem eqBitsEvenFanG_okN (n : ℕ) (Pre : Mem → Prop) (pre : List C2) (preV : List E2)
    (loLen : ℕ) (hfit : preV.length + 1 + loLen ≤ n) (vs : ℕ → E2)
    (hpre : ∀ M, Pre M → pre.map (ev2 M) = preV) :
    ClaimsAtN n Pre
      ((List.range (2 ^ loLen)).map fun m =>
        (fun pt => eqPt (preV ++ [0] ++ bitsF m loLen) pt, vs m))
      (eqBitsEvenFanG pre loLen) := by
  intro c M hP x hxlen gate _
  have hpreEq := hpre M hP
  have hpreLen : pre.length = preV.length := by rw [← hpreEq, List.length_map]
  have hloLen : ((x.drop (pre.length + 1)).take loLen).length = loLen := by simp [hxlen, hpreLen]; omega
  unfold eqBitsEvenFanG
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Const 1 z) fun one hone => ?_)
  have hz2 := Lvm6.QC.ev2_of_zero hz
  have hone2 := ev2_one' hone
  refine hs_bind (hs_eqPtG hz hone2 _ _) fun ePre hePre =>
    hs_bind (hs2_add one (x.getD pre.length z)) fun e0 he0 =>
      hs_bind (hs2_mul ePre e0 z) fun base hbase =>
        hs_mono (hs_eqTreeScaledG hz2 _ base) fun tree htree => ?_
  rw [htree, hloLen, List.map_map]
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp_def]
  rw [hbase, hz2, add_zero, hePre, he0, hone2, Lvm6.QC.ev2_getD hz2, hpreEq, List.append_assoc,
    eqPt_append]
  simp only [List.map_take, List.map_drop, hpreLen]
  have hdrop : (x.map (ev2 M)).drop preV.length =
      (x.map (ev2 M)).getD preV.length 0 :: (x.map (ev2 M)).drop (preV.length + 1) := by
    have hlt : preV.length < (x.map (ev2 M)).length := by simp [hxlen]; omega
    rw [List.drop_eq_getElem_cons hlt, List.getD_eq_getElem _ _ hlt]
  rw [hdrop, List.singleton_append, eqPt_cons, eqPt_comm (bitsF m loLen), eqPt_bitsF]
  ring

theorem leaf4RootFan_okN (Pre : Mem → Prop) (vs : ℕ → E2) :
    ClaimsAtN 21 Pre
      ((List.range 4).map fun m =>
        (fun pt => eqPt (bitsF 0 18 ++ bitsF (4 + m) 3) pt, vs m))
      (fun x g => do
        let z' ← g2Zero ⟨g, g⟩
        let one' ← g2Const 1 z'
        let e0 ← eqAtG z' one' (x.take 18) 0
        let eTop ← g2Mul e0 (x.getD 20 z') z'
        eqTreeScaledG z' eTop ((x.drop 18).take 2)) := by
  intro c M _ x hxlen gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz =>
    hs_bind (hs_g2Const 1 z) fun one hone => ?_)
  have hz2 := Lvm6.QC.ev2_of_zero hz
  have hone2 := ev2_one' hone
  have hlen2 : ((x.drop 18).take 2).length = 2 := by simp [hxlen]
  refine hs_bind (hs_eqAtG hz hone2 _ _) fun e0 he0 =>
    hs_bind (hs2_mul e0 (x.getD 20 z) z) fun eTop heTop =>
      hs_mono (hs_eqTreeScaledG hz2 _ eTop) fun tree htree => ?_
  rw [htree, hlen2, List.map_map]
  refine List.map_congr_left fun m hm => ?_
  have hm4 : m < 4 := List.mem_range.mp hm
  simp only [Function.comp_def]
  rw [heTop, hz2, add_zero, he0, Lvm6.QC.ev2_getD hz2, List.map_take, List.map_take, List.map_drop,
    eqPt_append, eqPt_comm (bitsF 0 18), eqPt_bitsF, show (bitsF 0 18 : List E2).length = 18 by simp,
    eqPt_comm (bitsF (4 + m) 3), eqPt_bitsF]
  have h18 : (x.map (ev2 M)).take 18 = ((x.map (ev2 M)).take 18).take 18 := by simp
  have hd3 : ((x.map (ev2 M)).drop 18).take 3 =
      ((x.map (ev2 M)).drop 18).take 2 ++ [(x.map (ev2 M)).getD 20 0] := by
    have hlt : 20 < (x.map (ev2 M)).length := by simp [hxlen]
    rw [show (3 : ℕ) = 2 + 1 from rfl, List.take_add, List.drop_drop,
      List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero, List.getD_eq_getElem _ _ hlt]
  rw [hd3, eqAtF_append, show (((x.map (ev2 M)).drop 18).take 2).length = 2 by simp [hxlen],
    eqAtF_mod _ (4 + m), show (((x.map (ev2 M)).drop 18).take 2).length = 2 by simp [hxlen],
    show (4 + m) % 2 ^ 2 = m by omega, show (4 + m) / 2 ^ 2 = 1 by omega, List.take_take, Nat.min_self]
  simp only [Lvm.E2V.eqAtF, Nat.one_mod, ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide, mul_one]
  ring

theorem hsA_mapClaimsMulti {c : Ctx} {M : Mem} {n : ℕ} {Pre : Mem → Prop} (hP : Pre M)
    (x : List C2) (hx : x.length = n) {gate : Cell} (hg : gate.val M = 1) :
    ∀ {Gs : List (List C2 → Cell → BM (List C2))} {css : List (List Lvm6.Ring.Claim)},
      List.Forall₂ (fun G cs => ClaimsAtN n Pre cs G) Gs css →
      HsA c M (mapB (fun G => G x gate) Gs) fun wss =>
        wss.flatten.map (ev2 M) = css.flatten.map fun cl => cl.1 (x.map (ev2 M))
  | [], [], _ => hsA_pure rfl
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 =>
    hsA_bind (h1 c M hP x hx gate hg) fun w hw =>
      hsA_bind (hsA_mapClaimsMulti hP x hx hg h2) fun wss hwss =>
        hsA_pure (by simp only [List.flatten_cons, List.map_append, hw, hwss])

/-- **`wBatchGMulti` HAR for `M = 21` (`w₀4` with `ℓ = 7`, `κ = 14`)**:
gives `WAt Pre (w₀4 (Lvm6.Ring.batch lam css.flatten)) (wBatchGMulti Gs lc)`! -/
theorem wBatchGMulti_ok (css : List (List Lvm6.Ring.Claim)) (Gs : List (List C2 → Cell → BM (List C2)))
    (lam : E2) (lc : C2) (Pre : Mem → Prop)
    (hGs : List.Forall₂ (fun G cs => ClaimsAtN 21 Pre cs G) Gs css)
    (hlc : ∀ M, Pre M → ev2 M lc = lam)
    (hma : StackClaim6.Multiaffine 21 (Lvm6.Ring.batch lam css.flatten)) :
    WAt (ℓ := 7) Pre (w₀4 (Lvm6.Ring.batch lam css.flatten)) (wBatchGMulti Gs lc) := by
  intro c M hP rc rs hr hl τ hτ gate hgate
  have hxlen : (τ ++ rc.map (·.α)).length = 21 := by
    rw [List.length_append, List.length_map, List.Forall₂.length_eq hr, hl]
    exact by have : τ.length = 14 := hτ; omega
  unfold wBatchGMulti
  refine hsA_bind (hsA_mapClaimsMulti hP _ hxlen hgate hGs) fun wss hwss =>
    hsA_bind (hsA_of_hs (hs_g2Zero lc)) fun z hz =>
      hsA_of_hs (hs_mono (hs_hornerG hz lc wss.flatten) fun o ho => ?_)
  have hα : (rs.map (·.α)).length = 7 := by rw [List.length_map, hl]
  have hma' : Lvm6.Whir.MA ((rs.map (·.α)).length + 14)
      (w₀4 (Lvm6.Ring.batch lam css.flatten)).2 := by
    rw [hα]; exact MA_w₀4 _ hma
  rw [wFolds_snd 7 rs _ hl, foldsT_MA _ _ 14 hma']
  have hpad : Lvm6.Whir.padN 21 (rs.map (·.α) ++ τ.map (ev2 M)) = rs.map (·.α) ++ τ.map (ev2 M) := by
    have hl21 : (rs.map (·.α) ++ τ.map (ev2 M)).length = 21 := by
      rw [List.length_append, hα, List.length_map]; exact by have : τ.length = 14 := hτ; omega
    exact List.ext_getElem (by simp [Lvm6.Whir.padN, hl21]) fun i h1 h2 => by
      simp only [Lvm6.Whir.padN, List.getElem_ofFn]; rw [List.getD_eq_getElem _ _ h2]
  show ev2 M o = (Lvm6.Ring.batch lam css.flatten).1
    ((Lvm6.Whir.padN 21 (rs.map (·.α) ++ τ.map (ev2 M))).drop 7 ++
     (Lvm6.Whir.padN 21 (rs.map (·.α) ++ τ.map (ev2 M))).take 7)
  rw [hpad, List.drop_left' hα, List.take_left' hα]
  have hx : (τ ++ rc.map (·.α)).map (ev2 M) = τ.map (ev2 M) ++ rs.map (·.α) := by
    rw [List.map_append, rndsRep_alpha hr]
  have hd := dotF_powersF lam (css.flatten.map fun cl => cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [List.length_map] at hd
  show ev2 M o = dotF (powersF lam css.flatten.length)
    (css.flatten.map fun cl => cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [hd, ← hx, ← hwss, ← hlc M hP]
  show FE2.toE2 (o.val M) = _
  rw [ho, toE2_polyEvalF, List.map_map]
  rfl

/-- Representation of `TailOut2 E2 ko t (2^h)` by `TailOut2C` cells. -/
def Tail2Rep (M : Mem) {ko t n : ℕ} (oc : TailOut2C) (o : Lvm6.Whir.TailOut2 E2 ko t n) : Prop :=
  oc.hi.map (ev2 M) = o.hi ∧
  oc.z.map (ev2 M) = List.ofFn o.z ∧
  oc.z'.map (ev2 M) = List.ofFn o.z' ∧
  ev2 M oc.y = o.y ∧
  ev2 M oc.y' = o.y' ∧
  Lvm6.QC.posOf M oc.ps = List.ofFn (fun k => (o.ps k : ℕ)) ∧
  ev2 M oc.lam = o.lam ∧
  o.cSum = ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * (oc.c.map (ev2 M)).getD k 0 ∧
  oc.c.length = t

/-- **2-OOD `claimGlue2G` HAR**: computes `gluedCSum (foldsC 7 rs σ) o.y o.y' o.lam o.cSum`. -/
theorem claimGlue2G_ok {c : Ctx} {M : Mem} (σc : C2) (rc : List RndC)
    (rs : List (Lvm6.Whir.Rnd E2)) (oc : TailOut2C)
    {ko t n : ℕ} (o : Lvm6.Whir.TailOut2 E2 ko t n)
    (hr : RndsRep M rc rs) (hoc : Tail2Rep M oc o) :
    HsA c M (claimGlue2G σc rc oc) fun s =>
      ev2 M s = Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC rs.length rs (ev2 M σc))
        o.y o.y' o.lam o.cSum := by
  obtain ⟨_, _, _, hy, hy', _, hlam, hcsum, hclen⟩ := hoc
  unfold claimGlue2G
  refine hsA_of_hs (hs_bind (hs_foldsCG rc σc) fun σf hσf =>
    hs_bind (hs_g2Zero σc) fun z hz =>
      hs_bind (hs_g2Mul oc.lam oc.y σf) fun acc1 hacc1 =>
        hs_bind (hs_g2Mul oc.lam oc.lam z) fun lam2 hlam2 =>
          hs_bind (hs_g2Mul lam2 oc.y' acc1) fun acc2 hacc2 =>
            hs_mono (hs_psumG hz oc.lam oc.c 1 lam2 acc2 (by
              rw [ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero, pow_two])) fun s hs => ?_)
  have hof : oc.c.map (ev2 M) = List.ofFn fun k : Fin t => (oc.c.map (ev2 M)).getD k 0 := by
    apply List.ext_getElem (by simp [hclen])
    intro k hk _
    simp only [List.getElem_ofFn]
    exact (List.getD_eq_getElem _ 0 hk).symm
  rw [hs, ev2_mul hacc2, ev2_mul hacc1, ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero,
    hσf rs hr, hof, psV_ofFn, hy, hy', hlam, hcsum, Lvm6.Whir.gluedCSum]
  have hsum : ∑ k : Fin t, o.lam ^ (1 + (k : ℕ) + 2) * (oc.c.map (ev2 M)).getD k 0 =
      ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * (oc.c.map (ev2 M)).getD k 0 :=
    Finset.sum_congr rfl fun k _ => by rw [show 1 + (k : ℕ) + 2 = (k : ℕ) + 3 by omega]
  rw [hsum]; ring

/-- **2-OOD `glueGW2` HAR**: matches `wGlueE2Std_2L 9 5 13 27 22`! -/
theorem glueGW2_ok (w : Lvm6.Whir.WtE.Wt (0 + 7)) (Pre : Mem → Prop)
    (wGp : List RndC → List C2 → Cell → BM C2)
    (hwok : Lvm6.Whir.wokE 14 7 w) (hwp : WAt Pre w wGp)
    (rcP : List RndC) (rs : List (Lvm6.Whir.Rnd E2))
    (oc : TailOut2C) (o : Lvm6.Whir.TailOut2 E2 13 27 (2 ^ 22))
    (wss : List (List C2)) (hlenP : rs.length = 7) :
    WAt (ℓ := 5) (fun M => Pre M ∧ RndsRep M rcP rs ∧ Tail2Rep M oc o ∧ WsRep M oc.ps wss 15)
      (wGlueE2Std_2L 9 5 13 27 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs w) o)
      (glueGW2 wGp rcP oc wss) := by
  intro c M ⟨hP, hrP, hoc, hws⟩ rc rs' hr' hl' τ hτ gate hgate
  obtain ⟨_, hzs, hzs', _, _, hps, hlam, _, _⟩ := hoc
  have hν : oc.z.length = 14 := by simpa using congrArg List.length hzs
  have hν' : oc.z'.length = 14 := by simpa using congrArg List.length hzs'
  have hY : (rc.map (·.α) ++ τ).map (ev2 M) = rs'.map (·.α) ++ τ.map (ev2 M) := by
    rw [List.map_append, rndsRep_alpha hr']
  have hyl : (rc.map (·.α) ++ τ).length = w.1 := by
    have hτ' : τ.length = 9 := hτ
    rw [List.length_append, List.length_map, List.Forall₂.length_eq hr', hl', hτ', hwok.1]
  unfold glueGW2
  refine hsA_bind (hwp c M hP rcP rs hrP hlenP _ hyl gate hgate) fun pv hpv => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero oc.lam)) fun z hz => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone => ?_
  have hone' : ev2 M one = 1 := ev2_one' hone
  refine hsA_bind (hsA_prodFG hz hone' oc.z.length (eqFac z one oc.z)
    (fun i X => 1 + ((oc.z.map (ev2 M)).getD i 0 + X))
    (fun i x => hsA_of_hs (hs_eqFac hz hone' oc.z i x)) _) fun ev hev => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam ev pv)) fun acc1 hacc1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam oc.lam z)) fun lam2 hlam2 => ?_
  refine hsA_bind (hsA_prodFG hz hone' oc.z'.length (eqFac z one oc.z')
    (fun i X => 1 + ((oc.z'.map (ev2 M)).getD i 0 + X))
    (fun i x => hsA_of_hs (hs_eqFac hz hone' oc.z' i x)) _) fun ev' hev' => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul lam2 ev' acc1)) fun acc2 hacc2 => ?_
  refine hsA_mono (hsA_colsGW hz hone' oc.lam _ (by omega : oc.z.length ≤ 15) oc.ps wss 1 lam2 acc2 hws (by
    rw [ev2_mul hlam2, Lvm6.QC.ev2_of_zero hz, add_zero, pow_two])) fun r hr => ?_
  have hma : Lvm6.Whir.MA ((rs'.map (·.α)).length + 9)
      (wGlueE2Std_2L 9 5 13 27 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs w) o).2 := by
    rw [List.length_map, hl']
    exact (hglue_E2Std_2L (by norm_num) w hwok rs o).2
  rw [wFolds_snd 5 rs' _ hl', foldsT_MA _ _ 9 hma, hr, ev2_mul hacc2, ev2_mul hacc1, ev2_mul hlam2,
    Lvm6.QC.ev2_of_zero hz, add_zero, hev, hev', hpv, ← hY]
  have hps' : oc.ps.map (fun x => kToNat (kv M x)) = List.ofFn fun k => (o.ps k : ℕ) := hps
  rw [hps', colsV_ofFn, hν, hν', ← eqL_eq o.z _ hzs, ← eqL_eq o.z' _ hzs', hlam]
  have hsum : ∑ k : Fin 27, o.lam ^ (1 + (k : ℕ) + 2) *
        Lvm6.Whir.colL 14 (o.ps k) ((rc.map (·.α) ++ τ).map (ev2 M)) =
      ∑ k : Fin 27, o.lam ^ ((k : ℕ) + 3) *
        Lvm6.Whir.colL 14 (o.ps k) ((rc.map (·.α) ++ τ).map (ev2 M)) :=
    Finset.sum_congr rfl fun k _ => by rw [show 1 + (k : ℕ) + 2 = (k : ℕ) + 3 by omega]
  rw [hsum]
  show _ = _ + o.lam * _ + o.lam ^ 2 * _ + _
  ring

/-! ### 4.5. Position Equality (`posL6_eq_posE2`) & 2-Level 4-ary Opening `afterV` Replay -/

/-- The 4-ary driver's extracted positions `posL6` match WHIR's `posE2` on the same `.pos` draw cells! -/
theorem posL6_eq_posE2 {P : List PE6} {os : List Open4Q} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {h c kq t pd0 aPos : ℕ}
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hpd : pd0 + (kq + 1) ≤ P.length)
    (hans : ∀ j < kq + 1, ev2 M (ansAt aPos j) =
      e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + j)))) :
    (List.range t).map (fun j => posL6 P ws (pd0 + j / c) (j % c * h) h) =
      List.ofFn fun k : Fin t =>
        (Lvm6.Whir.posE2 h c (kq + 1) t hc ht (fun j => ev2 M (ansAt aPos j)) k : ℕ) := by
  apply List.ext_getElem (by simp)
  intro k hk _
  have hkt : k < t := by simpa using hk
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hdiv : k / c < kq + 1 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hkt (by rw [Nat.mul_comm]; exact ht))
  have hmodc : k % c < c := Nat.mod_lt k hc
  have hsh : k % c * h + h ≤ 128 := by
    have h1 : (k % c + 1) * h ≤ c * h := Nat.mul_le_mul_right h hmodc
    rw [Nat.add_mul, one_mul] at h1
    omega
  have he2 : Lvm6.Whir.e2Nat (ev2 M (ansAt aPos (k / c))) =
      Lvm6.Q.drawN (Lvm.Replay.aOf (decode6 P ws) (pd0 + k / c)) := by
    rw [hans (k / c) hdiv]
    have h1 := answerBits_mod_128 (Lvm.Replay.aOf (decode6 P ws) (pd0 + k / c))
    rw [Lvm.VEq.answerBits_eq] at h1
    rw [← h1]
    simp only [Lvm6.Whir.e2Nat, e2OfE, LeanVM.Protocol.Verifier.eToNat]
    have b0 := ((Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + k / c))).limb 0).toBitVec.isLt
    have b1 := ((Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + k / c))).limb 1).toBitVec.isLt
    simp only [LeanVM.Protocol.Verifier.kToNat] at *
    omega
  unfold Lvm6.Whir.posE2
  dsimp only
  rw [he2, ← Nat.pow_mul, Nat.mul_comm h (k % c), ← Nat.shiftRight_eq_div_pow]
  exact Lvm6.Q.posL6_eq P ws _ (pd0 + k / c) (k % c * h) h fun n hn1 hn2 =>
    (testBit_drawN4 hplan hsz (by omega) (by omega)).symm

private theorem qPos_midLeaf4Std (qv : List E2) (k : Fin 27) :
    (Lvm6.Whir.qPos midLeaf4Std.L qv k : ℕ) =
      (Lvm6.Whir.posE2 22 5 6 27 (by decide) (by decide) (fun j => qv.getD j 0) k : ℕ) := rfl

private theorem fPos_finLeaf4Std (qv : List E2) (k : Fin 20) :
    (Lvm6.Whir.fPos finLeaf4Std.Fv qv k : ℕ) =
      (Lvm6.Whir.posE2 20 6 4 20 (by decide) (by decide) (fun j => qv.getD j 0) k : ℕ) := rfl

private theorem hsA_of_ok {α : Type} {c : Ctx} {M : Mem} {m : BM α} {p : Ptr} {P : α → Prop}
    (h : HsA c M m P) (hok : Ok c M m p) : P (m p).1 := h p hok.1 hok.2

/-- Named `BM Unit` body of the 2-level 4-ary WHIR opening check (`levelGenW4_2` + `claimGlue2G` + `finGen4`). -/
def open4Prog (isPure : Bool) (B : ℕ) (gate : Cell) (σc : C2)
    (w0 : List RndC → List C2 → Cell → BM C2)
    (a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum : ℕ)
    (o0 o1 : Open4Q) (e0 e1 : ℕ) : BM Unit := do
  let (r0, c0, p0) ← levelGenW4_2 7 13 o0.t
    (posGen (bOf4 B 0) 22 5 5 o0.t)
    (if isPure then valsGenW128N98 22 14 else valsGenW128Tree96 22 14)
    a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam o0 e0 (if isPure then 98 else 96) gate
  let s1 ← claimGlue2G σc r0 c0
  let w1 := glueGW2 w0 r0 c0 p0
  let _ ← finGen4 517 9 5 (posGen (bOf4 B 1) 20 6 3 o1.t)
    (fvGen 20 5 9) fpGenHorner10_5 w1
    a1Rnd a1Sc a1Pos a1Sum o1 e1 64 s1 gate
  pure ()

/-- **Unified 2-level 4-ary WHIR opening `afterV` theorem**:
given the circuit assertions for `levelGenW4_2` (L0) + `claimGlue2G` + `finGen4` (L1) and the
transcript segments produced by `sim_walk4_plain` + `sim_stepItem4` along `openPart2`,
proves `afterV (lad4PStd mid fin (w₀4 cl) cl.2) vo = some (.ret true)`! -/
theorem open4_afterV_of_cc {c : Ctx} {M : Mem} {P : List PE6} {os : List Open4Q} {ws : List Word}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    (isPure : Bool) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (a0Rnd a0Hi a0B a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1B a1Pos a1Sum : ℕ)
    (o0 o1 : Open4Q) (ho0t : o0.t = 27) (ho0h : o0.h = 22) (ho0per : o0.per = 5) (ho0row : o0.row = if isPure then 784 else 768)
    (ho0pd : o0.pd0 + 6 ≤ P.length)
    (ho1t : o1.t = 20) (ho1h : o1.h = 20) (ho1per : o1.per = 6) (ho1row : o1.row = 512)
    (ho1pd : o1.pd0 + 4 ≤ P.length)
    (cl : StackClaim6) (hclMA : cl.Multiaffine 21) (σc : C2) (hσ : ev2 M σc = cl.2)
    (w0 : List RndC → List C2 → Cell → BM C2) (Pre : Mem → Prop) (hPre : Pre M)
    (hw0 : WAt (ℓ := 7) Pre (w₀4 cl) w0)
    -- Circuit satisfaction (`Ok`) for L0, claimGlue2G, and L1:
    (pL0 : Ptr)
    (hOk : Ok c M (open4Prog isPure B gate σc w0 a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum
      o0 o1 (eLane6 P o0.i0) (eLane6 P o1.i0)) pL0)
    -- Transcript segments matching `openPart2` (plain + `.cap4 1` + `.pos 0` + `.open4 0` + `.pos 1` + `.open4 1`):
    {v0Rnd v0HiB v0OodY v0Pos v0Lam v1Rnd v1ScB v1Pos v1Sum : List V.Val}
    (hp0Rnd : PowLay M (layItems (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd))
    (hn0Rnd : NoRows v0Rnd) (he0Rnd : EvMatch M (layItems (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd) (v0Rnd.map toEv))
    (hp0HiB : PowLay M (layItems [.E 7, .B] a0Hi))
    (hn0HiB : NoRows v0HiB) (he0HiB : EvMatch M (layItems [.E 7, .B] a0Hi) (v0HiB.map toEv))
    (ha0B : a0B = a0Hi + 14)
    (hp0OodY : PowLay M (layItems [.D 28, .E 2] a0Ood))
    (hn0OodY : NoRows v0OodY) (he0OodY : EvMatch M (layItems [.D 28, .E 2] a0Ood) (v0OodY.map toEv))
    (ha0Y : a0Y = a0Ood + 9 * 28)
    (hp0Pos : PowLay M (layItems [.G 21, .D 5] a0Pos))
    (hn0Pos : NoRows v0Pos) (he0Pos : EvMatch M (layItems [.G 21, .D 5] a0Pos) (v0Pos.map toEv))
    (hans0 : ∀ j < 6, ev2 M (ansAt a0Pos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (o0.pd0 + j))))
    (hp0Lam : PowLay M (layItems [.G 16] a0Lam))
    (hn0Lam : NoRows v0Lam) (he0Lam : EvMatch M (layItems [.G 16] a0Lam) (v0Lam.map toEv))
    (hp1Rnd : PowLay M (layItems (Lvm6.rep 5 [.E 4, .G 16, .D 1]) a1Rnd))
    (hn1Rnd : NoRows v1Rnd) (he1Rnd : EvMatch M (layItems (Lvm6.rep 5 [.E 4, .G 16, .D 1]) a1Rnd) (v1Rnd.map toEv))
    (hp1ScB : PowLay M (layItems [.E 517, .B] a1Sc))
    (hn1ScB : NoRows v1ScB) (he1ScB : EvMatch M (layItems [.E 517, .B] a1Sc) (v1ScB.map toEv))
    (ha1B : a1B = a1Sc + 2 * 517)
    (hp1Pos : PowLay M (layItems [.G 20, .D 3] a1Pos))
    (hn1Pos : NoRows v1Pos) (he1Pos : EvMatch M (layItems [.G 20, .D 3] a1Pos) (v1Pos.map toEv))
    (hans1 : ∀ j < 4, ev2 M (ansAt a1Pos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (o1.pd0 + j))))
    (hp1Sum : PowLay M (layItems (Lvm6.rep 9 (Lvm6.rnd 2 2)) a1Sum))
    (hn1Sum : NoRows v1Sum) (he1Sum : EvMatch M (layItems (Lvm6.rep 9 (Lvm6.rnd 2 2)) a1Sum) (v1Sum.map toEv)) :
    let v0Open := [V.Val.rows 0 ((List.range o0.t).map fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h)
      (rowsOf M (canonOpenRows4 o0 (o0.row / 8) (eLane6 P o0.i0 + 1)))]
    let v1Open := [V.Val.rows 1 ((List.range o1.t).map fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h)
      (rowsOf M (canonOpenRows4 o1 (o1.row / 8) (eLane6 P o1.i0 + 1)))]
    afterV (lad4PStd (if isPure then midPure4Std else midLeaf4Std) finLeaf4Std (w₀4 cl) cl.2)
      (v0Rnd ++ v0HiB ++ [.cap 20 64] ++ v0OodY ++ v0Pos ++ v0Lam ++ v0Open ++
       v1Rnd ++ v1ScB ++ v1Pos ++ v1Open ++ v1Sum) = some (.ret true) := by
  -- 1. Extract all round/draw/scalar/query values from the transcript segments via `afterV`
  have hRndLay : ∀ ℓ a, bl (layItems (Lvm6.rep ℓ [.E 4, .G 16, .D 1]) a) = layRounds 16 ℓ a := by
    intro ℓ
    induction ℓ with
    | zero => intro a; rfl
    | succ ℓ ih =>
      intro a
      rw [rep_succ, layItems_append, bl_append]
      have h1 : layEnd [.E 4, .G 16, .D 1] a = a + 27 := by simp [layEnd]
      rw [h1, ih (a + 27)]
      simp [layRounds, layRound, layItems, bl, List.range_succ]
  -- L0 rounds
  have hR0 : RunsO M (bl (layItems (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd))
      (Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 7) (RndsRep M (roundsCells 7 a0Rnd)) := by
    rw [hRndLay]; exact runsO_roundsP M (by decide) 7 a0Rnd
  obtain ⟨rs0, hrs0V, hrs0Rep⟩ := afterV_of_runsO_bl hR0 hp0Rnd hn0Rnd he0Rnd
  have hrs0Len : rs0.length = 7 := by rw [← hrs0Rep.length_eq]; simp [roundsCells]
  -- L0 hi + sep
  have hHiBLay : bl (layItems [.E 7, .B] a0Hi) = bl (layItems [.E 7] a0Hi) ++ [.b (.d a0B 0)] := by
    rw [ha0B]; simp [layItems, bl]
  have hHiB : RunsO M (bl (layItems [.E 7, .B] a0Hi))
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2 7 >>= fun hi => Lvm6.Whir.chalE2T.sep >>= fun _ => pure hi)
      (· = ((List.range 7).map fun j => ld2 (a0Hi + 2 * j)).map (ev2 M)) := by
    rw [hHiBLay]
    refine runsO_bind (runsO_readFs M 7 a0Hi) fun hi hhi =>
      runsO_bind (runsO_sep M a0B) fun _ _ => runsO_pure (by rw [hhi, List.map_map]; rfl)
  obtain ⟨hi0, hhi0V, hhi0Eq⟩ := afterV_of_runsO_bl hHiB hp0HiB hn0HiB he0HiB
  -- L0 OOD 28 draws + 2 E2 evals
  have hOodLay : layItems [.D 28, .E 2] a0Ood =
      layItems [.D 28] a0Ood ++ (layItems [.E 1] a0Y ++ (layItems [.E 1] (a0Y + 2) ++ [])) := by
    rw [ha0Y]
    simp only [layItems, List.append_nil, List.range_succ, List.range_zero,
      List.nil_append, List.map_singleton, List.cons_append]
    rfl
  have hOodR : Runs M (layItems [.D 28, .E 2] a0Ood)
      (draws4E2 27 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => pure (zv, y, y'))
      (· = (draws M a0Ood 28, ev2 M (ld2 a0Y), ev2 M (ld2 (a0Y + 2)))) := by
    rw [hOodLay]
    refine runs_bind (runs_draws4E2 M 27 a0Ood) fun zv hzv =>
      runs_bind (runs_e2Read' M a0Y) fun y hy =>
        runs_bind (runs_e2Read' M (a0Y + 2)) fun y' hy' => runs_pure (by rw [hzv, hy, hy'])
  obtain ⟨⟨zv0, y0, y0'⟩, hOodV, hOodEq⟩ := afterV_of_runs hOodR hp0OodY hn0OodY he0OodY
  have hzv0Eq : zv0 = draws M a0Ood 28 := congrArg Prod.fst hOodEq
  have hy0Eq : y0 = ev2 M (ld2 a0Y) := congrArg (fun p => p.2.1) hOodEq
  have hy0'Eq : y0' = ev2 M (ld2 (a0Y + 2)) := congrArg (fun p => p.2.2) hOodEq
  -- L0 pos group (`G 21, D 5`)
  have hPos0R : RunsO M (bl (layItems [.G 21, .D 5] a0Pos)) (Lvm6.Whir.chalE2.grp 21 5)
      (fun qv => qv = ev2 M (ld2 (a0Pos + 1)) :: draws M (a0Pos + 10) 5) :=
    runsO_ground M (by decide) 5 a0Pos
  obtain ⟨qv0, hqv0V, hqv0Eq⟩ := afterV_of_runsO_bl hPos0R hp0Pos hn0Pos he0Pos
  -- L0 lam group (`G 16, D 0`)
  have hLam0Lay : bl (layItems [.G 16] a0Lam) = bl (layItems [.G 16, .D 0] a0Lam) := by
    simp [layItems, layEnd, bl]
  have hLam0R : RunsO M (bl (layItems [.G 16] a0Lam)) (Lvm6.Whir.chalE2.grp 16 0)
      (fun lv => lv = [ev2 M (ld2 (a0Lam + 1))]) := by
    rw [hLam0Lay]; simpa [draws] using runsO_ground M (by decide) 0 a0Lam
  obtain ⟨lv0, hlv0V, hlv0Eq⟩ := afterV_of_runsO_bl hLam0R hp0Lam hn0Lam he0Lam
  -- L1 rounds
  have hR1 : RunsO M (bl (layItems (Lvm6.rep 5 [.E 4, .G 16, .D 1]) a1Rnd))
      (Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 5) (RndsRep M (roundsCells 5 a1Rnd)) := by
    rw [hRndLay]; exact runsO_roundsP M (by decide) 5 a1Rnd
  obtain ⟨rs1, hrs1V, hrs1Rep⟩ := afterV_of_runsO_bl hR1 hp1Rnd hn1Rnd he1Rnd
  have hrs1Len : rs1.length = 5 := by rw [← hrs1Rep.length_eq]; simp [roundsCells]
  -- L1 sc + sep
  have hScBLay : bl (layItems [.E 517, .B] a1Sc) = bl (layItems [.E 517] a1Sc) ++ [.b (.d a1B 0)] := by
    rw [ha1B]; simp [layItems, layEnd, bl]
  have hScB : RunsO M (bl (layItems [.E 517, .B] a1Sc))
      (Lvm6.Whir.readFs Lvm6.Whir.chalE2 517 >>= fun s => Lvm6.Whir.chalE2T.sep >>= fun _ => pure s)
      (· = ((List.range 517).map fun j => ld2 (a1Sc + 2 * j)).map (ev2 M)) := by
    rw [hScBLay]
    refine runsO_bind (runsO_readFs M 517 a1Sc) fun s hs =>
      runsO_bind (runsO_sep M a1B) fun _ _ => runsO_pure (by rw [hs, List.map_map]; rfl)
  obtain ⟨sc1, hsc1V, hsc1Eq⟩ := afterV_of_runsO_bl hScB hp1ScB hn1ScB he1ScB
  -- L1 pos group (`G 20, D 3`)
  have hPos1R : RunsO M (bl (layItems [.G 20, .D 3] a1Pos)) (Lvm6.Whir.chalE2.grp 20 3)
      (fun qv => qv = ev2 M (ld2 (a1Pos + 1)) :: draws M (a1Pos + 10) 3) :=
    runsO_ground M (by decide) 3 a1Pos
  obtain ⟨qv1, hqv1V, hqv1Eq⟩ := afterV_of_runsO_bl hPos1R hp1Pos hn1Pos he1Pos
  -- 2. Construct the exact L0 `TailOut2` and check circuit satisfaction via `HsA`
  have hPos0Map : (fun j : Fin 6 => ev2 M (ansAt a0Pos j)) = (fun j : Fin 6 => qv0.getD j 0) := by
    funext j; exact (ground_ans hqv0Eq (j := j) (by omega)).symm
  have hPos1Map : (fun j : Fin 4 => ev2 M (ansAt a1Pos j)) = (fun j : Fin 4 => qv1.getD j 0) := by
    funext j; exact (ground_ans hqv1Eq (j := j) (by omega)).symm
  have hps0Eq : (List.range o0.t).map (fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h) =
      List.ofFn fun k => (Lvm6.Whir.qPos midLeaf4Std.L qv0 k : ℕ) := by
    rw [ho0t, ho0h, ho0per]
    have h1 := posL6_eq_posE2 hplan hsz hM (h := 22) (c := 5) (kq := 5) (t := 27) (pd0 := o0.pd0) (aPos := a0Pos)
      (by decide) (by decide) (by decide) ho0pd hans0
    rw [h1]
    exact congrArg List.ofFn (funext fun k => by rw [qPos_midLeaf4Std, hPos0Map])
  have hps1Eq : (List.range o1.t).map (fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h) =
      List.ofFn fun k => (Lvm6.Whir.fPos finLeaf4Std.Fv qv1 k : ℕ) := by
    rw [ho1t, ho1h, ho1per]
    have h1 := posL6_eq_posE2 hplan hsz hM (h := 20) (c := 6) (kq := 3) (t := 20) (pd0 := o1.pd0) (aPos := a1Pos)
      (by decide) (by decide) (by decide) ho1pd hans1
    rw [h1]
    exact congrArg List.ofFn (funext fun k => by rw [fPos_finLeaf4Std, hPos1Map])
  set rows0 := rowsOf M (canonOpenRows4 o0 (if isPure then 98 else 96) (eLane6 P o0.i0 + 1))
  set rows1 := rowsOf M (canonOpenRows4 o1 64 (eLane6 P o1.i0 + 1))
  have hwd0 : o0.row / 8 = if isPure then 98 else 96 := by rw [ho0row]; cases isPure <;> decide
  have hwd1 : o1.row / 8 = 64 := by rw [ho1row]
  set lam0 : E2 := lv0.getD 0 0
  have hlam0Eq : lam0 = ev2 M (ansAt a0Lam 0) := by rw [show lam0 = lv0.getD 0 0 from rfl, hlv0Eq]; rfl
  set valsFn0 := vals4KStd (if isPure then lane4KContig 98 else lane4KTree96) 22 7 14 (by norm_num) rs0
  set o0Out : Lvm6.Whir.TailOut2 E2 13 27 (2 ^ 22) :=
    ⟨hi0, (Lvm6.Whir.ood2Split midLeaf4Std.L (Lvm6.Whir.gv zv0)).1,
      (Lvm6.Whir.ood2Split midLeaf4Std.L (Lvm6.Whir.gv zv0)).2, y0, y0',
      Lvm6.Whir.qPos midLeaf4Std.L qv0, lam0,
      ∑ k : Fin 27, lam0 ^ ((k : ℕ) + 3) * valsFn0 hi0 (Lvm6.Whir.qPos midLeaf4Std.L qv0) rows0 k⟩
  -- Run the `HsA` chain through `hOk`!
  have hMain :
      HsA c M
        (open4Prog isPure B gate σc w0 a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum
          o0 o1 (eLane6 P o0.i0) (eLane6 P o1.i0))
        (fun _ =>
          (∀ k : Fin 20, finLeaf4Std.fv rs1 (Lvm6.Whir.fPos finLeaf4Std.Fv qv1) rows1 k =
            (finLeaf4Std.Fv.fpoly sc1 Lvm6.Whir.lane0).eval
              (finLeaf4Std.Fv.dom (Lvm6.Whir.fPos finLeaf4Std.Fv qv1 k))) ∧
          afterV (finLeaf4Std.chk
            (Lvm6.Whir.wFolds Lvm6.Whir.WtE 5 rs1
              (wGlueE2Std_2L 9 5 13 27 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (w₀4 cl)) o0Out))
            (Lvm6.Whir.foldsC 5 rs1
              (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2)
                o0Out.y o0Out.y' o0Out.lam o0Out.cSum))
            sc1) v1Sum = some (.ret true)) := by
    unfold open4Prog
    have hL0Har :
        HsA c M
          (levelGenW4_2 7 13 o0.t (posGen (bOf4 B 0) 22 5 5 o0.t)
            (if isPure then valsGenW128N98 22 14 else valsGenW128Tree96 22 14)
            a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam o0 (eLane6 P o0.i0) (if isPure then 98 else 96) gate)
          (fun res => res.1 = roundsCells 7 a0Rnd ∧ Tail2Rep M res.2.1 o0Out ∧ WsRep M res.2.1.ps res.2.2 15) := by
      unfold levelGenW4_2
      rw [roundsGen_eq]
      refine hsA_bind (hsA_pure (P := fun rc => rc = roundsCells 7 a0Rnd) rfl) fun rc hrc => ?_
      subst hrc
      have hpos0 : HsA c M (posGen (bOf4 B 0) 22 5 5 o0.t (fun j => ansAt a0Pos j) gate)
          (fun ps => Lvm6.QC.posOf M ps = List.ofFn fun k : Fin 27 => (Lvm6.Whir.qPos midLeaf4Std.L qv0 k : ℕ)) := by
        rw [ho0t]
        refine hsA_mono (posE2Har (bOf4 B 0) 22 5 5 27 (by decide) (by decide) (by decide) (by decide)
            c M (fun j => ansAt a0Pos j) gate hg) fun ps hps => ?_
        rw [hps]
        exact congrArg List.ofFn (funext fun k => by rw [qPos_midLeaf4Std, hPos0Map])
      refine hsA_bind hpos0 fun ps hps => ?_
      have hvals0 : HsA c M ((if isPure then valsGenW128N98 22 14 else valsGenW128Tree96 22 14)
            (roundsCells 7 a0Rnd) ((List.range 7).map fun j => ld2 (a0Hi + 2 * j)) ps
            (canonOpenRows4 o0 (if isPure then 98 else 96) (eLane6 P o0.i0 + 1)) gate)
          (fun r => r.1.map (ev2 M) = List.ofFn (valsFn0 hi0 (Lvm6.Whir.qPos midLeaf4Std.L qv0) rows0) ∧
            WsRep M ps r.2 15) := by
        cases isPure with
        | false =>
          refine hsA_mono (valsGenW128Tree96_ok 27 c M _ rs0 hrs0Rep _ ps _ gate hg) fun r ⟨hr1, hr2⟩ =>
            ⟨by rw [hr1 _ hps, ← hhi0Eq]; rfl, hr2⟩
        | true =>
          refine hsA_mono (valsGenW128N98_ok 27 c M _ rs0 hrs0Rep _ ps _ gate hg) fun r ⟨hr1, hr2⟩ =>
            ⟨by rw [hr1 _ hps, ← hhi0Eq]; rfl, hr2⟩
      refine hsA_bind hvals0 fun r ⟨hr1, hr2⟩ => hsA_pure ⟨rfl, ?_, hr2⟩
      have hz1 : ((List.range 14).map fun j => ld2 (a0Ood + 9 * j)).map (ev2 M) = List.ofFn o0Out.z := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        have hj14 : j < 14 := by simpa using hj1
        rw [List.getElem_ofFn]
        simp only [List.getElem_map, List.getElem_range, o0Out, Lvm6.Whir.ood2Split, Lvm6.Whir.gv,
          Fin.appendEquiv, Equiv.coe_fn_symm_mk, Fin.val_castAdd, hzv0Eq, draws,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : j < 28),
          Option.map_some, Option.getD_some]
      have hz2 : ((List.range 14).map fun j => ld2 (a0Ood + 9 * (14 + j))).map (ev2 M) = List.ofFn o0Out.z' := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        have hj14 : j < 14 := by simpa using hj1
        rw [List.getElem_ofFn]
        simp only [List.getElem_map, List.getElem_range, o0Out, Lvm6.Whir.ood2Split, Lvm6.Whir.gv,
          Fin.appendEquiv, Equiv.coe_fn_symm_mk, Fin.val_natAdd, hzv0Eq, draws,
          List.getD_eq_getElem?_getD, List.getElem?_map, show midLeaf4Std.L.ko + 1 = 14 from rfl,
          List.getElem?_range (by omega : 14 + j < 28), Option.map_some, Option.getD_some]
      refine ⟨hhi0Eq.symm, hz1, hz2, hy0Eq.symm, hy0'Eq.symm, hps, hlam0Eq.symm, ?_, ?_⟩
      · show ∑ k : Fin 27, o0Out.lam ^ ((k : ℕ) + 3) * valsFn0 hi0 (Lvm6.Whir.qPos midLeaf4Std.L qv0) rows0 k = _
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hr1, List.getD_eq_getElem _ _ (by simp [show midLeaf4Std.L.t = 27 from rfl]), List.getElem_ofFn]
        rfl
      · have := congrArg List.length hr1
        simpa [show midLeaf4Std.L.t = 27 from rfl] using this
    refine hsA_bind hL0Har fun ⟨r0, c0, p0⟩ ⟨hr0Eq, hc0Rep, hp0Ws⟩ => ?_
    subst hr0Eq
    refine hsA_bind (claimGlue2G_ok σc _ rs0 c0 o0Out hrs0Rep hc0Rep) fun s1 hs1 => ?_
    rw [hrs0Len, hσ] at hs1
    set w1 := glueGW2 w0 (roundsCells 7 a0Rnd) c0 p0
    have hw1 : WAt (ℓ := 5) (fun M' => Pre M' ∧ RndsRep M' (roundsCells 7 a0Rnd) rs0 ∧
        Tail2Rep M' c0 o0Out ∧ WsRep M' c0.ps p0 15)
        (wGlueE2Std_2L 9 5 13 27 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (w₀4 cl)) o0Out) w1 :=
      glueGW2_ok (w₀4 cl) Pre w0 ⟨rfl, MA_w₀4 cl hclMA⟩ hw0 _ rs0 c0 o0Out p0 hrs0Len
    -- Now run `finGen4`!
    refine hsA_bind (P := fun _ => _) ?_ fun _ hfin => hsA_pure hfin
    unfold finGen4
    have hpos1 : HsA c M (posGen (bOf4 B 1) 20 6 3 o1.t (fun j => ansAt a1Pos j) gate)
        (fun ps => Lvm6.QC.posOf M ps = List.ofFn fun k : Fin 20 => (Lvm6.Whir.fPos finLeaf4Std.Fv qv1 k : ℕ)) := by
      rw [ho1t]
      refine hsA_mono (posE2Har (bOf4 B 1) 20 6 3 20 (by decide) (by decide) (by decide) (by decide)
          c M (fun j => ansAt a1Pos j) gate hg) fun ps hps => ?_
      rw [hps]
      exact congrArg List.ofFn (funext fun k => by rw [fPos_finLeaf4Std, hPos1Map])
    refine hsA_bind hpos1 fun ps1 hps1 => ?_
    refine hsA_bind (fvGen_ok 20 5 9 (by decide) (t := 20) c M _ rs1 hrs1Rep [] ps1 _ gate hg) fun fs hfs => ?_
    refine hsA_bind (fpGenHorner10_5_ok c M _ ps1 gate hg) fun es hes => ?_
    refine hsA_bind (hsA_chkEqsG hg fs es) fun _ hEq => ?_
    refine hsA_bind (hsA_of_hs (hs_foldsCG _ s1)) fun σf hσf => ?_
    refine hsA_bind (hsA_of_hs (sc2_runsSumL (M := M) (by decide : 2 ≤ 64) 9 a1Sum σf)) fun sr ⟨hsrl, hsr⟩ => ?_
    refine hsA_bind (hsA_of_hs (hs_g2Zero s1)) fun z hz => ?_
    refine hsA_bind (hsA_of_hs (hs_mleG hz 9 _ sr.1
      (fun j => (((List.range 517).map fun j => ld2 (a1Sc + 2 * j)).map (ev2 M)).getD j 0)
      fun j _ => Lvm6.QC.ev2_getD (Lvm6.QC.ev2_of_zero hz) _ j)) fun mv hmv => ?_
    refine hsA_bind (hw1 c M ⟨hPre, hrs0Rep, hc0Rep, hp0Ws⟩ _ rs1 hrs1Rep hrs1Len sr.1 hsrl gate hg) fun wv hwv => ?_
    refine hsA_bind (hsA_of_hs (hs_g2Mul wv mv sr.2)) fun e he => ?_
    refine hsA_bind (hsA_g2Assert e gate hg) fun _ hE => hsA_pure ?_
    have hf1 := hfs (Lvm6.Whir.fPos finLeaf4Std.Fv qv1) hps1
    have hf2 := hes (Lvm6.Whir.fPos finLeaf4Std.Fv qv1) hps1
    have hcond : ∀ k : Fin 20, finLeaf4Std.fv rs1 (Lvm6.Whir.fPos finLeaf4Std.Fv qv1) rows1 k =
        (finLeaf4Std.Fv.fpoly sc1 Lvm6.Whir.lane0).eval
          (finLeaf4Std.Fv.dom (Lvm6.Whir.fPos finLeaf4Std.Fv qv1 k)) := by
      have hl1 : fs.length = es.length := by
        have a1 := congrArg List.length hf1
        have a2 := congrArg List.length hf2
        simp only [List.length_map, List.length_ofFn, show finLeaf4Std.Fv.t = 20 from rfl] at a1 a2; omega
      have h := hEq hl1
      rw [hf1, hf2, ← hsc1Eq] at h
      have h' := List.ofFn_injective h
      intro k
      have hk := congrFun h' k
      exact hk
    refine ⟨hcond, ?_⟩
    have hσfEq : Lvm6.Whir.foldsC 5 rs1
        (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2)
          o0Out.y o0Out.y' o0Out.lam o0Out.cSum) = ev2 M σf := by
      rw [hσf rs1 hrs1Rep, hrs1Len, hs1]
    have hchk := hsr (Lvm6.Whir.wFolds Lvm6.Whir.WtE 5 rs1
        (wGlueE2Std_2L 9 5 13 27 22 (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (w₀4 cl)) o0Out)).2
      (Lvm6.Whir.mleL (Lvm6.Whir.msgOf 9 sc1)) []
      (Lvm6.Whir.foldsC 5 rs1
        (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2)
          o0Out.y o0Out.y' o0Out.lam o0Out.cSum))
    obtain ⟨b, hbV, hbEq⟩ := afterV_of_runsO_bl hchk hp1Sum hn1Sum he1Sum
    have hbTrue : b = true := by
      rw [hbEq hσfEq, List.nil_append, decide_eq_true_iff, ← hwv]
      have hm : Lvm6.Whir.mleL (Lvm6.Whir.msgOf 9 sc1) (sr.1.map (ev2 M)) = ev2 M mv := by
        rw [hmv, ← hsc1Eq]; rfl
      rw [hm]
      have h0 : ev2 M wv * ev2 M mv + ev2 M sr.2 = 0 := by
        rw [← ev2_mul he, Lvm6.QC.ev2_of_zero hE]
      linear_combination h0 - ev2 M sr.2 * Lvm6.QC.two_E2
    subst hbTrue
    exact hbV
  obtain ⟨hcond, hsumV⟩ := hsA_of_ok hMain hOk
  -- 3. Assemble `afterV` of `lad4PStd` step-by-step on the concatenated value list!
  set mid := if isPure then midPure4Std else midLeaf4Std
  have hL0Eq : mid.L = midLeaf4Std.L := by cases isPure <;> rfl
  have hps0Eq' : (List.range o0.t).map (fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h) =
      List.ofFn fun k => (Lvm6.Whir.qPos mid.L qv0 k : ℕ) := by
    rw [hL0Eq]; exact hps0Eq
  dsimp only
  rw [hwd0, hwd1]
  unfold lad4PStd
  have hrds0 : Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T mid.Tf 7 =
      Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 7 := by
    have : mid.Tf = 2 ^ (64 - 16) := by cases isPure <;> decide
    rw [this]; exact roundsPT_eq_roundsP4 16 (by decide) 7
  have hrds1 : Lvm6.Whir.roundsPT Lvm6.Whir.chalE2T finLeaf4Std.Tf 5 =
      Lvm6.Whir.roundsP Lvm6.Whir.chalE2 16 5 := by
    have : finLeaf4Std.Tf = 2 ^ (64 - 16) := by decide
    rw [this]; exact roundsPT_eq_roundsP4 16 (by decide) 5
  have hgrp0 : Lvm6.Whir.chalE2T.grpT mid.TQ mid.L.kq = Lvm6.Whir.chalE2.grp 21 5 := by
    have h1 : mid.TQ = 2 ^ (64 - 21) := by cases isPure <;> decide
    have h2 : mid.L.kq = 5 := by cases isPure <;> rfl
    rw [h1, h2]; exact Lvm6.grp6T_two_pow (by decide) 5
  have hlam0 : Lvm6.Whir.chalE2T.grpT mid.TLam 0 = Lvm6.Whir.chalE2.grp 16 0 := by
    have h1 : mid.TLam = 2 ^ (64 - 16) := by cases isPure <;> decide
    rw [h1]; exact Lvm6.grp6T_two_pow (by decide) 0
  have hgrp1 : Lvm6.Whir.chalE2T.grpT finLeaf4Std.Tq finLeaf4Std.Fv.kq = Lvm6.Whir.chalE2.grp 20 3 := by
    have h1 : finLeaf4Std.Tq = 2 ^ (64 - 20) := by decide
    have h2 : finLeaf4Std.Fv.kq = 3 := rfl
    rw [h1, h2]; exact Lvm6.grp6T_two_pow (by decide) 3
  have hMidHt : mid.ht = 20 := by cases isPure <;> rfl
  have hMidWd : mid.wd = 64 := by cases isPure <;> rfl
  have hMidI : mid.i = 0 := by cases isPure <;> rfl
  have hMidNh : mid.L.nh = 7 := by cases isPure <;> rfl
  have h27 : mid.L.ko + 1 + mid.L.ko = 27 := by cases isPure <;> rfl
  rw [hrds0]
  simp only [List.append_assoc]
  rw [afterV_bind_append _ hrs0V]
  unfold tailP2_4ary
  rw [hMidHt, hMidWd, hMidI, hMidNh, hgrp0, hlam0]
  have hbindA : ∀ {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ),
      ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := fun _ _ _ => bind_assoc ..
  have hHiB' : afterV (Lvm6.Whir.readFs Lvm6.Whir.chalE2 7 >>= fun hi =>
      Lvm6.Whir.chalE2T.sep >>= fun _ => pure hi) v0HiB = some (.ret hi0) := hhi0V
  have hHiB2 : afterV (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
      Lvm6.Whir.chalE2T.sep >>= fun _ => pure hi) v0HiB = some (.ret hi0) := by
    rw [Lvm6.Whir.chalE2T_toChal]; exact hHiB'
  -- Reassociate `tailP2_4ary` prefix `[readFs; sep]`
  have hStep1 : afterV
      ((Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
        Lvm6.Whir.chalE2T.sep >>= fun _ =>
        VerifierProgram.readCommitment 20 64 >>= fun _ =>
        draws4E2 (mid.L.ko + 1 + mid.L.ko) >>= fun zv =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y =>
        Lvm6.Whir.readF Lvm6.Whir.chalE2T.toChalIface >>= fun y' =>
        Lvm6.Whir.chalE2.grp 21 5 >>= fun qv =>
        Lvm6.Whir.chalE2.grp 16 0 >>= fun lv =>
        VerifierProgram.queryOpenings 0 (List.ofFn fun k => (Lvm6.Whir.qPos mid.L qv k : ℕ)) >>= fun rows =>
        VerifierProgram.ret
          (⟨hi, (Lvm6.Whir.ood2Split mid.L (Lvm6.Whir.gv zv)).1, (Lvm6.Whir.ood2Split mid.L (Lvm6.Whir.gv zv)).2,
            y, y', Lvm6.Whir.qPos mid.L qv, lv.getD 0 0,
            ∑ k : Fin mid.L.t, (lv.getD 0 0) ^ ((k : ℕ) + 3) * mid.vals rs0 hi (Lvm6.Whir.qPos mid.L qv) rows k⟩ :
            Lvm6.Whir.TailOut2 E2 mid.L.ko mid.L.t (2 ^ 22))) >>= fun o =>
        Lvm6.Whir.finPS Lvm6.Whir.WtE Lvm6.Whir.chalE2T finLeaf4Std.Fv finLeaf4Std.Tf
          finLeaf4Std.Tq finLeaf4Std.i 5 finLeaf4Std.fv finLeaf4Std.chk
          (mid.wGlue (Lvm6.Whir.wFolds Lvm6.Whir.WtE 7 rs0 (w₀4 cl)) o)
          (Lvm6.Whir.gluedCSum (Lvm6.Whir.foldsC 7 rs0 cl.2) o.y o.y' o.lam o.cSum))
      (v0HiB ++ [.cap 20 64] ++ v0OodY ++ v0Pos ++ v0Lam ++
        [V.Val.rows 0 ((List.range o0.t).map fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h) rows0] ++
        (v1Rnd ++ v1ScB ++ v1Pos ++
          [V.Val.rows 1 ((List.range o1.t).map fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h) rows1] ++
          v1Sum)) = some (.ret true) := by
    have hvp_assoc : ∀ {α β γ : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (g : β → VerifierProgram γ),
        (p >>= f) >>= g = p >>= fun x => f x >>= g := by
      intro α β γ p f g
      induction p with
      | ret a => rfl
      | fail => rfl
      | read k ih => exact congrArg VerifierProgram.read (funext ih)
      | sample k ih => exact congrArg VerifierProgram.sample (funext ih)
      | commit ht w k ih => exact congrArg (VerifierProgram.commit ht w) ih
      | query i ps k ih => exact congrArg (VerifierProgram.query i ps) (funext ih)
      | grind b k ih => exact congrArg (VerifierProgram.grind b) ih
    have hvp_pure : ∀ {α β : Type} (x : α) (f : α → VerifierProgram β),
        (pure x >>= f) = f x := fun _ _ => rfl
    have hre1 : ∀ (K : List E2 → VerifierProgram Bool),
        (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => K hi) =
        ((Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 7 >>= fun hi =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => pure hi) >>= K) := fun K => by
      simp only [hvp_assoc, hvp_pure]
    have hre2 : ∀ (K : List E2 → E2 → E2 → VerifierProgram Bool),
        (draws4E2 27 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => K zv y y') =
        ((draws4E2 27 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => pure (zv, y, y')) >>=
          fun p => K p.1 p.2.1 p.2.2) := fun K => by
      simp only [hvp_assoc, hvp_pure]
    simp only [hbindA, List.append_assoc]
    rw [hre1, afterV_bind_append _ hHiB2]
    rw [afterV_bind_append _ (afterV_commit 20 64)]
    rw [h27, Lvm6.Whir.chalE2T_toChal]
    show afterV (draws4E2 27 >>= fun zv => e2Read >>= fun y => e2Read >>= fun y' => _) _ = _
    rw [hre2, afterV_bind_append _ hOodV]
    rw [afterV_bind_append _ hqv0V, afterV_bind_append _ hlv0V, ← hps0Eq']
    rw [afterV_bind_append _ (afterV_query 0 _ rows0)]
    change afterV (Lvm6.Whir.finPS Lvm6.Whir.WtE Lvm6.Whir.chalE2T finLeaf4Std.Fv finLeaf4Std.Tf
      finLeaf4Std.Tq finLeaf4Std.i 5 finLeaf4Std.fv finLeaf4Std.chk _ _) _ = _
    unfold Lvm6.Whir.finPS
    rw [hrds1, hgrp1, afterV_bind_append _ hrs1V]
    have hScB2 : afterV (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 517 >>= fun s =>
        Lvm6.Whir.chalE2T.sep >>= fun _ => pure s) v1ScB = some (.ret sc1) := by
      rw [Lvm6.Whir.chalE2T_toChal]; exact hsc1V
    have hre3 : ∀ (K : List E2 → VerifierProgram Bool),
        (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 517 >>= fun s =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => K s) =
        ((Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 517 >>= fun s =>
          Lvm6.Whir.chalE2T.sep >>= fun _ => pure s) >>= K) := fun K => by
      simp only [hvp_assoc, hvp_pure]
    show afterV (Lvm6.Whir.readFs Lvm6.Whir.chalE2T.toChalIface 517 >>= fun s =>
        Lvm6.Whir.chalE2T.sep >>= fun _ => _) _ = _
    rw [hre3, afterV_bind_append _ hScB2, afterV_bind_append _ hqv1V, ← hps1Eq,
      show finLeaf4Std.i = 1 from rfl,
      afterV_bind_append _ (afterV_query 1 _ rows1)]
    rw [ite_eq_left (show ∀ k : Fin finLeaf4Std.Fv.t, _ from hcond)]
    cases isPure with
    | false => exact hsumV
    | true => exact hsumV
  simpa only [List.append_assoc] using hStep1

/-! ### 4.6. Common `ansAt` and `openPart2Inner4` Walk Bridge -/

/-- On a `.pos` draw block (`len = 40 + 8 * b0` followed by `d - 1` entries of `len = 32`), `ansAt aPos j` holds
exact challenge `aOf (decode6 P ws) (pd0 + j)` for every `j < d`! -/
theorem ev2_ansAt_of_pos {P : List PE6} {os : List Open4Q} {ws : List Word} {M : Mem}
    (hplan : plan4OkB P os = true) (hsz : hashedLen6 P ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {pd0 aPos d b0 : ℕ} (hpd : pd0 + d ≤ P.length) (h1 : 1 ≤ pd0)
    (h0len : (P.getD pd0 default).len = 40 + 8 * b0)
    (hrestLen : ∀ j, 1 ≤ j → j < d → (P.getD (pd0 + j) default).len = 32)
    (ha : aPos = eLane6 P pd0 + 5 + b0) :
    ∀ j < d, ev2 M (ansAt aPos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + j))) := by
  intro j hj
  obtain ⟨h2, h0, htail, _, _, _⟩ := plan4OkB_full hplan
  have h0' : (P.getD 0 default).len = 7 := by rw [h0]
  have hmod : ∀ i, 1 ≤ i → i < P.length → (P.getD i default).len % 8 = 0 := fun i hi1 hi2 => (htail i hi1 hi2).1
  have hsucc0 : eLane6 P (pd0 + 1) = eLane6 P pd0 + 10 + b0 := by
    have := eLane6_step4 h0' h2 hmod h1 (by omega)
    rw [h0len] at this; omega
  have helRest : ∀ k ≤ d - 1, eLane6 P (pd0 + 1 + k) = eLane6 P pd0 + 10 + b0 + 9 * k := by
    intro k hk
    induction k with
    | zero => simpa using hsucc0
    | succ k ih =>
      have hlt : pd0 + 1 + k < P.length := by omega
      have hst := eLane6_step4 h0' h2 hmod (by omega) hlt
      have hl := hrestLen (k + 1) (by omega) (by omega)
      rw [show pd0 + (k + 1) = pd0 + 1 + k by omega] at hl
      rw [← Nat.add_assoc, hst, ih (by omega), hl]; omega
  cases j with
  | zero =>
    have hab := ansLane6_bound4 h0' h2 hmod hsz (by omega : pd0 < P.length)
    have hans : ansLane6 P pd0 = aPos + 1 := by
      simp only [ansLane6, show pd0 ≠ 0 by omega, ↓reduceIte, h0len, ha]; omega
    have hev : EvM M (.d (aPos + 1) 0) (.sample (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) pd0))) :=
      evm_d4 hM (by omega) fun b hb => by rw [aOf_getD4 hplan hsz (by omega) (by omega : b < 32), hans]
    show (⟨lk M (aPos + 1), lk M (aPos + 1 + 1)⟩ : E2) =
      ⟨(Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + 0))).limb 0,
       (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + 0))).limb 1⟩
    simp only [Nat.add_zero]
    rw [hev.1, hev.2.1]
  | succ j =>
    have hlt : pd0 + (j + 1) < P.length := by omega
    have hab := ansLane6_bound4 h0' h2 hmod hsz hlt
    have hl := hrestLen (j + 1) (by omega) hj
    have hans : ansLane6 P (pd0 + (j + 1)) = aPos + 10 + 9 * j := by
      simp only [ansLane6, show pd0 + (j + 1) ≠ 0 by omega, ↓reduceIte, hl, ha]
      have h1' := helRest j (by omega)
      rw [show pd0 + (j + 1) = pd0 + 1 + j by omega, h1']; omega
    have hev : EvM M (.d (aPos + 10 + 9 * j) 0) (.sample (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + (j + 1))))) :=
      evm_d4 hM (by omega) fun b hb => by rw [aOf_getD4 hplan hsz hlt (by omega : b < 32), hans]
    show (⟨lk M (aPos + 10 + 9 * j), lk M (aPos + 10 + 9 * j + 1)⟩ : E2) =
      ⟨(Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + (j + 1)))).limb 0,
       (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (pd0 + (j + 1)))).limb 1⟩
    rw [hev.1, hev.2.1]

/-- Common 2-level 4-ary WHIR opening schedule (`openPart2` for BOTH `Leaf4` and `Pure4`!). -/
def openPart2Inner4 : List Item4 :=
  rep4 7 [.E 4, .G 16, .D 1] ++
  [.E 7, .B] ++
  [.cap4 1] ++
  [.D 28, .E 2] ++
  [.pos 0 21] ++
  [.G 16] ++
  [.open4 0] ++
  rep4 5 [.E 4, .G 16, .D 1] ++
  [.E 517, .B] ++
  [.pos 1 20] ++
  [.open4 1] ++
  rep4 9 (rnd4 2 2)

set_option maxHeartbeats 800000 in
/-- **Common `walk4` replay over `openPart2Inner4`** (reused verbatim by BOTH `Leaf4` and `Pure4`!):
advances `walk4` from `nsO` across all 12 sub-segments of `openPart2Inner4` to `nsFin`, proving
`afterV (lad4PStd mid fin (w₀4 cl) cl.2) vOpen = some (.ret true)` AND `π.size ≤ nsFin.off`! -/
theorem walk4_openPart2_afterV {c : Ctx} {M : Mem} {P : List PE6} {os : List Open4Q} {L : List Lev4}
    {ws : List Word}
    (hplan : plan4OkB P os = true) (hlink : LaneLink4 P os ws)
    (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P ws)
    (isPure : Bool) (B : ℕ) (gate : Cell) (hg : gate.val M = 1)
    {wO : WS4Sim} {nsO : NS4}
    (hInvO : Inv4 P os L ws wO 1 0 none nsO openPart2Inner4)
    (a0Rnd a0Hi a0B a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1B a1Pos a1Sum : ℕ)
    (o0 o1 : Open4Q) (ho0Eq : os.getD 0 default = o0) (ho1Eq : os.getD 1 default = o1)
    (ho0t : o0.t = 27) (ho0h : o0.h = 22) (ho0per : o0.per = 5) (ho0row : o0.row = if isPure then 784 else 768)
    (ho0pd : o0.pd0 + 6 ≤ P.length) (ho0pd1 : 1 ≤ o0.pd0)
    (ho0l0 : (P.getD o0.pd0 default).len = 72)
    (ho0lR : ∀ j, 1 ≤ j → j < 6 → (P.getD (o0.pd0 + j) default).len = 32)
    (ho1t : o1.t = 20) (ho1h : o1.h = 20) (ho1per : o1.per = 6) (ho1row : o1.row = 512)
    (ho1pd : o1.pd0 + 4 ≤ P.length) (ho1pd1 : 1 ≤ o1.pd0)
    (ho1l0 : (P.getD o1.pd0 default).len = 40)
    (ho1lR : ∀ j, 1 ≤ j → j < 4 → (P.getD (o1.pd0 + j) default).len = 32)
    -- Static lane/level alignment facts (incremental `w5..w11` so `decide +kernel` runs once in < 5s!):
    (hL0d : (L.getD 0 default).draws = 6)
    (hL1d : (L.getD 1 default).draws = 4)
    (hL1ht : (L.getD 1 default).ht = 20) (hL1lb : (L.getD 1 default).leafB / 8 = 64)
    (ha0Rnd : laneW4 P wO = a0Rnd)
    (ha0Hi : a0Rnd + 7 * 27 = a0Hi)
    (ha0B : a0B = a0Hi + 14)
    (ha0Ood : laneW4 P (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 = a0Ood)
    (ha0Y : a0Y = a0Ood + 9 * 28)
    (ha0Pos : laneW4 P (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 = a0Pos)
    (ha0PosE : a0Pos = eLane6 P o0.pd0 + 9)
    (ha0Lam : laneW4 P (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 [.pos 0 21]).2 = a0Lam)
    (ha1Rnd : laneW4 P (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 [.pos 0 21]).2 [.G 16, .open4 0]).2 = a1Rnd)
    (ha1Sc : a1Rnd + 5 * 27 = a1Sc)
    (ha1B : a1B = a1Sc + 2 * 517)
    (ha1Pos : laneW4 P (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 [.pos 0 21]).2 [.G 16, .open4 0]).2 (rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B])).2 = a1Pos)
    (ha1PosE : a1Pos = eLane6 P o1.pd0 + 5)
    (ha1Sum : laneW4 P (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 [.pos 0 21]).2 [.G 16, .open4 0]).2 (rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B])).2 [.pos 1 20, .open4 1]).2 = a1Sum)
    (hwEnd : (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2 [.D 28, .E 2]).2 [.pos 0 21]).2 [.G 16, .open4 0]).2 (rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B])).2 [.pos 1 20, .open4 1]).2 (rep4 9 (rnd4 2 2))).2.i = P.length)
    (cl : StackClaim6) (hclMA : cl.Multiaffine 21) (σc : C2) (hσ : ev2 M σc = cl.2)
    (w0 : List RndC → List C2 → Cell → BM C2) (Pre : Mem → Prop) (hPre : Pre M)
    (hw0 : WAt (ℓ := 7) Pre (w₀4 cl) w0)
    (pL0 : Ptr)
    (hOk : Ok c M (open4Prog isPure B gate σc w0 a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum
      o0 o1 (eLane6 P o0.i0) (eLane6 P o1.i0)) pL0) :
    let tr := decode6 P ws
    let π := reassemble4 P tr
    ∃ segOpen : List NV4, ∃ nsFin : NS4,
      nsFin.acc = segOpen ++ nsO.acc ∧
      π.size ≤ nsFin.off ∧
      (∀ k : NS4 → OProg Bool,
        (walk4 π L openPart2Inner4 nsO k).runSeq (tr.drop wO.i) = (k nsFin).runSeq []) ∧
      afterV (lad4PStd (if isPure then midPure4Std else midLeaf4Std) finLeaf4Std (w₀4 cl) cl.2)
        (valsOfNV4 π segOpen) = some (.ret true) := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  have hInv : Inv4 P os L ws wO 1 0 none nsO
      (rep4 7 [.E 4, .G 16, .D 1] ++ ([.E 7, .B] ++ ([.cap4 1] ++ ([.D 28, .E 2] ++
        ([.pos 0 21] ++ ([.G 16] ++ ([.open4 0] ++ (rep4 5 [.E 4, .G 16, .D 1] ++
          ([.E 517, .B] ++ ([.pos 1 20] ++ ([.open4 1] ++ rep4 9 (rnd4 2 2)))))))))))) := by
    simpa only [openPart2Inner4, List.append_assoc] using hInvO
  -- Step 1: L0 rounds (plain)
  obtain ⟨s1, ns1, ha1, hI1, hr1, he1, hn1, hp1, hl1⟩ :=
    sim_walk4_plain hplan hlink hM hpow (rep4 7 [.E 4, .G 16, .D 1]) (List.all_eq_true.mp (by decide)) hInv
  -- Step 2: L0 hi + B (plain)
  obtain ⟨s2, ns2, ha2, hI2, hr2, he2, hn2, hp2, hl2⟩ :=
    sim_walk4_plain hplan hlink hM hpow [.E 7, .B] (List.all_eq_true.mp (by decide)) hI1
  -- Step 3: cap4 1
  obtain ⟨s3, ns3, ha3, hI3, hr3, hv3⟩ := sim_stepItem4 hplan hlink hM hpow (.cap4 1) hI2
  dsimp only [stepMeta4] at hI3
  -- Step 4: L0 OOD + E 2 (plain)
  obtain ⟨s4, ns4, ha4, hI4, hr4, he4, hn4, hp4, hl4⟩ :=
    sim_walk4_plain hplan hlink hM hpow [.D 28, .E 2] (List.all_eq_true.mp (by decide)) hI3
  -- Step 5: pos 0 21
  obtain ⟨s5, ns5, ha5, hI5, hr5, he5, hn5, hp5⟩ := sim_stepItem4 hplan hlink hM hpow (.pos 0 21) hI4
  dsimp only [stepMeta4] at hI5
  -- Step 6: G 16 (plain)
  obtain ⟨s6, ns6, ha6, hI6, hr6, he6, hn6, hp6, hl6⟩ :=
    sim_walk4_plain hplan hlink hM hpow [.G 16] (List.all_eq_true.mp (by decide)) hI5
  -- Step 7: open4 0
  obtain ⟨s7, ns7, ha7, hI7, hr7, hv7⟩ := sim_stepItem4 hplan hlink hM hpow (.open4 0) hI6
  dsimp only [stepMeta4] at hI7
  -- Step 8: L1 rounds (plain)
  obtain ⟨s8, ns8, ha8, hI8, hr8, he8, hn8, hp8, hl8⟩ :=
    sim_walk4_plain hplan hlink hM hpow (rep4 5 [.E 4, .G 16, .D 1]) (List.all_eq_true.mp (by decide)) hI7
  -- Step 9: L1 sc + B (plain)
  obtain ⟨s9, ns9, ha9, hI9, hr9, he9, hn9, hp9, hl9⟩ :=
    sim_walk4_plain hplan hlink hM hpow [.E 517, .B] (List.all_eq_true.mp (by decide)) hI8
  -- Step 10: pos 1 20
  obtain ⟨s10, ns10, ha10, hI10, hr10, he10, hn10, hp10⟩ := sim_stepItem4 hplan hlink hM hpow (.pos 1 20) hI9
  dsimp only [stepMeta4] at hI10
  -- Step 11: open4 1
  obtain ⟨s11, ns11, ha11, hI11, hr11, hv11⟩ := sim_stepItem4 hplan hlink hM hpow (.open4 1) hI10
  dsimp only [stepMeta4] at hI11
  -- Step 12: L1 tail sumcheck (plain)
  obtain ⟨s12, ns12, ha12, hI12, hr12, he12, hn12, hp12, hl12⟩ :=
    sim_walk4_plain hplan hlink hM hpow (rep4 9 (rnd4 2 2)) (List.all_eq_true.mp (by decide)) hI11
  -- Lane alignments along the 12 steps
  have hf1 : (rep4 7 [.E 4, .G 16, .D 1]).filterMap toItem6 = Lvm6.rep 7 [.E 4, .G 16, .D 1] := by decide
  have hf2 : ([.E 7, .B] : List Item4).filterMap toItem6 = [.E 7, .B] := rfl
  have hf4 : ([.D 28, .E 2] : List Item4).filterMap toItem6 = [.D 28, .E 2] := rfl
  have hf6 : ([.G 16] : List Item4).filterMap toItem6 = [.G 16] := rfl
  have hf8 : (rep4 5 [.E 4, .G 16, .D 1]).filterMap toItem6 = Lvm6.rep 5 [.E 4, .G 16, .D 1] := by decide
  have hf9 : ([.E 517, .B] : List Item4).filterMap toItem6 = [.E 517, .B] := rfl
  have hf12 : (rep4 9 (rnd4 2 2)).filterMap toItem6 = Lvm6.rep 9 (Lvm6.rnd 2 2) := by decide
  have hle1 : layEnd (Lvm6.rep 7 [.E 4, .G 16, .D 1]) a0Rnd = a0Hi := by
    rw [← ha0Hi]; simp [Lvm6.rep, layEnd]
  have hle8 : layEnd (Lvm6.rep 5 [.E 4, .G 16, .D 1]) a1Rnd = a1Sc := by
    rw [← ha1Sc]; simp [Lvm6.rep, layEnd]
  have hwa : ∀ (a b : List Item4) (w : WS4Sim),
      (walkPlan4Sim L w (a ++ b)).2 = (walkPlan4Sim L (walkPlan4Sim L w a).2 b).2 :=
    fun a b w => by rw [walkPlan4Sim_append]
  have hws1 : ∀ (x : Item4) (w : WS4Sim), (walkPlan4Sim L w [x]).2 = (stepPlan4 L w x).2 :=
    fun _ _ => rfl
  have hws2 : ∀ (x y : Item4) (w : WS4Sim), (walkPlan4Sim L w [x, y]).2 = (stepPlan4 L (stepPlan4 L w x).2 y).2 :=
    fun _ _ _ => rfl
  have hwOodEq : laneW4 P (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 = a0Ood := by
    simpa only [hwa, hws1] using ha0Ood
  have hwPos0Eq : laneW4 P (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 = a0Pos := by
    simpa only [hwa, hws1] using ha0Pos
  have hwLamEq : laneW4 P (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 = a0Lam := by
    simpa only [hwa, hws1] using ha0Lam
  have hw1RndEq : laneW4 P (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16]).2 (.open4 0)).2 = a1Rnd := by
    have hsplit : (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16, .open4 0]).2 =
        (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16]).2 (.open4 0)).2 := rfl
    simpa only [hwa, hws1, hsplit] using ha1Rnd
  have hw1PosEq : laneW4 P (walkPlan4Sim L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16]).2 (.open4 0)).2 (rep4 5 [.E 4, .G 16, .D 1])).2 [.E 517, .B]).2 = a1Pos := by
    simpa only [hwa, hws1, hws2] using ha1Pos
  have hw1SumEq : laneW4 P (stepPlan4 L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16]).2 (.open4 0)).2 (rep4 5 [.E 4, .G 16, .D 1])).2 [.E 517, .B]).2 (.pos 1 20)).2 (.open4 1)).2 = a1Sum := by
    simpa only [hwa, hws1, hws2] using ha1Sum
  rw [hf1, ha0Rnd] at he1 hp1 hl1
  rw [hle1] at hl1
  rw [hf2, ← hl1] at he2 hp2
  simp only [stepMeta4, hL1ht, hL1lb] at hv3
  rw [hf4, hwOodEq] at he4 hp4
  rw [hL0d, hwPos0Eq] at he5 hp5
  rw [hf6, hwLamEq] at he6 hp6
  simp only [ho0Eq, ho1Eq] at hv7 hv11
  rw [hf8, hw1RndEq] at he8 hp8 hl8
  rw [hle8] at hl8
  rw [hf9, ← hl8] at he9 hp9
  rw [hL1d, hw1PosEq] at he10 hp10
  rw [hf12, hw1SumEq] at he12 hp12
  have hans0 : ∀ j < 6, ev2 M (ansAt a0Pos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (o0.pd0 + j))) :=
    ev2_ansAt_of_pos (b0 := 4) hplan hlink.size hM ho0pd ho0pd1 (by simpa using ho0l0) ho0lR (by omega)
  have hans1 : ∀ j < 4, ev2 M (ansAt a1Pos j) = e2OfE (Lvm.FS.chalOf (Lvm.Replay.aOf (decode6 P ws) (o1.pd0 + j))) :=
    ev2_ansAt_of_pos (b0 := 0) hplan hlink.size hM ho1pd ho1pd1 (by simpa using ho1l0) ho1lR (by omega)
  have hAfter := open4_afterV_of_cc hplan hlink.size hM isPure B gate hg
    a0Rnd a0Hi a0B a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1B a1Pos a1Sum
    o0 o1 ho0t ho0h ho0per ho0row ho0pd ho1t ho1h ho1per ho1row ho1pd
    cl hclMA σc hσ w0 Pre hPre hw0 pL0 hOk
    hp1 hn1 he1 hp2 hn2 he2 ha0B hp4 hn4 he4 ha0Y hp5 hn5 he5 hans0
    hp6 hn6 he6 hp8 hn8 he8 hp9 hn9 he9 ha1B hp10 hn10 he10 hans1 hp12 hn12 he12
  set segOpen := s12 ++ s11 ++ s10 ++ s9 ++ s8 ++ s7 ++ s6 ++ s5 ++ s4 ++ s3 ++ s2 ++ s1
  have hAcc : ns12.acc = segOpen ++ nsO.acc := by
    rw [ha12, ha11, ha10, ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1]
    simp only [segOpen, List.append_assoc]
  have hVals : valsOfNV4 π segOpen =
      valsOfNV4 π s1 ++ valsOfNV4 π s2 ++ [.cap 20 64] ++ valsOfNV4 π s4 ++ valsOfNV4 π s5 ++
      valsOfNV4 π s6 ++
      [V.Val.rows 0 ((List.range o0.t).map fun j => posL6 P ws (o0.pd0 + j / o0.per) (j % o0.per * o0.h) o0.h)
        (rowsOf M (canonOpenRows4 o0 (o0.row / 8) (eLane6 P o0.i0 + 1)))] ++
      valsOfNV4 π s8 ++ valsOfNV4 π s9 ++ valsOfNV4 π s10 ++
      [V.Val.rows 1 ((List.range o1.t).map fun j => posL6 P ws (o1.pd0 + j / o1.per) (j % o1.per * o1.h) o1.h)
        (rowsOf M (canonOpenRows4 o1 (o1.row / 8) (eLane6 P o1.i0 + 1)))] ++
      valsOfNV4 π s12 := by
    simp only [segOpen, valsOfNV4, List.reverse_append, List.map_append, List.append_assoc] at hv3 hv7 hv11 ⊢
    rw [hv3, hv7, hv11]
  have hwEnd12 : (walkPlan4Sim L (stepPlan4 L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (stepPlan4 L (walkPlan4Sim L (walkPlan4Sim L wO (rep4 7 [.E 4, .G 16, .D 1])).2 [.E 7, .B]).2 (.cap4 1)).2 [.D 28, .E 2]).2 (.pos 0 21)).2 [.G 16]).2 (.open4 0)).2 (rep4 5 [.E 4, .G 16, .D 1])).2 [.E 517, .B]).2 (.pos 1 20)).2 (.open4 1)).2 (rep4 9 (rnd4 2 2))).2.i = P.length := by
    simpa only [hwa, hws1, hws2] using hwEnd
  have hOffFin : π.size ≤ ns12.off := by
    have h1 := hI12.2.2.2.2.1
    rw [hwEnd12] at h1
    rw [h1]
    exact le_rfl
  refine ⟨segOpen, ns12, hAcc, hOffFin, fun k => ?_, ?_⟩
  · have hEqO : openPart2Inner4 =
        rep4 7 [.E 4, .G 16, .D 1] ++ ([.E 7, .B] ++ ([.cap4 1] ++ ([.D 28, .E 2] ++
          ([.pos 0 21] ++ ([.G 16] ++ ([.open4 0] ++ (rep4 5 [.E 4, .G 16, .D 1] ++
            ([.E 517, .B] ++ ([.pos 1 20] ++ ([.open4 1] ++ rep4 9 (rnd4 2 2))))))))))) := by
      simp only [openPart2Inner4, List.append_assoc]
    have hSing : ∀ (π' : Proof) (it : Item4) (ns : NS4) (f : NS4 → OProg Bool),
        walk4 π' L [it] ns f = stepItem4 π' L it ns f := fun _ _ _ _ => rfl
    rw [hEqO]
    simp only [walk4_append]
    dsimp only [π, tr]
    rw [hr1, hr2, hSing, hr3, hr4, hSing, hr5, hr6, hSing, hr7, hr8, hr9, hSing, hr10, hSing, hr11, hr12, hwEnd12,
      List.drop_eq_nil_of_le (by rw [decode6_length])]
  · rw [hVals]
    exact hAfter

/-! ## 4b. `Leaf4` (`b = 0`) Full Replay & `ChildOk4` Soundness -/

/-- Exact static lane/index alignment of `schedLeaf4_t8` against `geoLeaf4` and `opensLeaf4_t8` (single-pass incremental `decide +kernel`). -/
theorem leaf4_phase_lanes :
    let P := planLeaf4_t8
    let L := PLeaf4_t8.levels
    let os := opensLeaf4_t8
    let w0 : WS4Sim := ⟨2, 1, 0, [], 0⟩
    let w1 := (stepPlan4 L w0 (.cap4 0)).2
    let w2 := (walkPlan4Sim L w1 [.D 42, .E 2]).2
    let w3 := (walkPlan4Sim L w2 PLeaf4_t8.treePart).2
    let w4 := (walkPlan4Sim L w3 (PLeaf4_t8.ringPart false)).2
    let w5 := (walkPlan4Sim L w4 (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2
    let w6 := (walkPlan4Sim L w5 [.D 28, .E 2]).2
    let w7 := (walkPlan4Sim L w6 [.pos 0 21]).2
    let w8 := (walkPlan4Sim L w7 [.G 16, .open4 0]).2
    let w9 := (walkPlan4Sim L w8 (rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B])).2
    let w10 := (walkPlan4Sim L w9 [.pos 1 20, .open4 1]).2
    let w11 := (walkPlan4Sim L w10 (rep4 9 (rnd4 2 2))).2
    let o0 := os.getD 0 default
    let o1 := os.getD 1 default
    P.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 43⟩ ∧
    P.length ≤ Lvm.T.qVlvm ∧
    (L.getD 0 default).ht = 22 ∧ (L.getD 0 default).leafB / 8 = 96 ∧
    (L.getD 0 default).draws = 6 ∧ (L.getD 1 default).draws = 4 ∧
    (L.getD 1 default).ht = 20 ∧ (L.getD 1 default).leafB / 8 = 64 ∧
    o0.t = 27 ∧ o0.h = 22 ∧ o0.per = 5 ∧ o0.row = 768 ∧ o0.pd0 + 6 ≤ P.length ∧ 1 ≤ o0.pd0 ∧
    (P.getD o0.pd0 default).len = 72 ∧
    ([1, 2, 3, 4, 5].all fun j => (P.getD (o0.pd0 + j) default).len == 32) = true ∧
    o1.t = 20 ∧ o1.h = 20 ∧ o1.per = 6 ∧ o1.row = 512 ∧ o1.pd0 + 4 ≤ P.length ∧ 1 ≤ o1.pd0 ∧
    (P.getD o1.pd0 default).len = 40 ∧
    ([1, 2, 3].all fun j => (P.getD (o1.pd0 + j) default).len == 32) = true ∧
    PLeaf4_t8.treePart.all isPlain4 = true ∧
    PLeaf4_t8.treePart.filterMap toItem6 = Lvm6.QK.treeItems 18 ∧
    PLeaf4_t8.openPart2 = openPart2Inner4 ∧
    laneW4 P w1 = geoLeaf4.laneAt 1 ∧
    geoLeaf4.laneAt 1 + 9 * 42 = geoLeaf4.laneAt 2 ∧
    laneW4 P w2 = aTreeLeaf4 ∧
    laneW4 P w3 = geoLeaf4.laneAt iR_L4 ∧
    laneW4 P w4 = geoLeaf4.laneAt iO_L4 ∧
    geoLeaf4.laneAt iO_L4 + 7 * 27 = geoLeaf4.laneAt (iO_L4 + 21) ∧
    laneW4 P w5 = geoLeaf4.laneAt (iO_L4 + 24) ∧
    geoLeaf4.laneAt (iO_L4 + 25) = geoLeaf4.laneAt (iO_L4 + 24) + 9 * 28 ∧
    laneW4 P w6 = geoLeaf4.laneAt (iO_L4 + 26) ∧
    geoLeaf4.laneAt (iO_L4 + 26) = eLane6 P o0.pd0 + 9 ∧
    laneW4 P w7 = geoLeaf4.laneAt (iO_L4 + 27) ∧
    laneW4 P w8 = geoLeaf4.laneAt (iO_L4 + 29) ∧
    geoLeaf4.laneAt (iO_L4 + 29) + 5 * 27 = geoLeaf4.laneAt (iO_L4 + 44) ∧
    laneW4 P w9 = geoLeaf4.laneAt (iO_L4 + 46) ∧
    geoLeaf4.laneAt (iO_L4 + 46) = eLane6 P o1.pd0 + 5 ∧
    laneW4 P w10 = geoLeaf4.laneAt (iO_L4 + 48) ∧
    w11.i = P.length ∧
    geoLeaf4.drawsIn 1 2 = (List.range 42).map (fun j => ld2 (geoLeaf4.laneAt 1 + 9 * j)) ∧
    geoLeaf4.scalarsAt 2 = [ld2 (geoLeaf4.laneAt 2), ld2 (geoLeaf4.laneAt 2 + 2)] := by
  decide +kernel

/-- Helper: `treeCols4 x.h out` claims are all multiaffine in 21 variables. -/
theorem treeCols4_multiaffine (h : Digest) (out : Lvm6.K.TreeOut) (hρ : out.ρ.length = 17) :
    ∀ cl ∈ treeCols4 h out, cl.Multiaffine 21 := by
  intro cl hcl
  unfold treeCols4 at hcl
  rcases List.mem_append.mp hcl with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp h1
      exact multiaffine_eqPt21 _ (by simp [hρ]) _
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp h2
      exact multiaffine_eqPt21 _ (by simp [hρ]) _
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp h3
    exact multiaffine_eqPt21 _ (by simp) _

private theorem byteOf_laneAt4 (b : ByteArray) (o : ℕ) {k : ℕ} (hk : k < 8) :
    Lvm6.byteOf (Lvm.laneAt b o) k = b.get! (o + k) := by
  apply UInt8.toNat_inj.mp
  change (Lvm.laneAt b o >>> (8 * k).toUInt64).toUInt8.toNat = (b.get! (o + k)).toNat
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Lvm.VEq.toNat_laneAt]
  let f : ℕ → ℕ := fun i => (b.get! (o + i)).toNat
  have hsum : (∑ i : Fin 8, (b.get! (o + i.val)).toNat * 256 ^ (i : ℕ)) =
      f 0 + f 1 * 256 + f 2 * 256 ^ 2 + f 3 * 256 ^ 3 + f 4 * 256 ^ 4 +
      f 5 * 256 ^ 5 + f 6 * 256 ^ 6 + f 7 * 256 ^ 7 := by
    rw [Fin.sum_univ_eight]; dsimp only [f, Fin.isValue]; norm_num
  rw [hsum]
  have h0 : f 0 < 256 := (b.get! (o + 0)).toNat_lt
  have h1 : f 1 < 256 := (b.get! (o + 1)).toNat_lt
  have h2 : f 2 < 256 := (b.get! (o + 2)).toNat_lt
  have h3 : f 3 < 256 := (b.get! (o + 3)).toNat_lt
  have h4 : f 4 < 256 := (b.get! (o + 4)).toNat_lt
  have h5 : f 5 < 256 := (b.get! (o + 5)).toNat_lt
  have h6 : f 6 < 256 := (b.get! (o + 6)).toNat_lt
  have h7 : f 7 < 256 := (b.get! (o + 7)).toNat_lt
  change _ / 2 ^ ((8 * k).toUInt64.toNat % 64) % 256 = f k
  interval_cases k <;>
    simp only [UInt64.toNat_ofNat', Nat.reduceMul, Nat.reduceMod, Nat.reducePow] <;> omega

/-- Helper: `dLane` of a digest read from `M.k (sbC + hdrW (3 + m))` equals `kv M (hdrLaneC (3 + m))`! -/
private theorem kOfLane_dLane_hdr4 {P : List PE6} {ws : List Word} {M : Mem}
    (hP2 : 2 ≤ P.length) (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    {hdrB : ℕ} (hP1 : P.getD 1 default = ⟨.fs 0 0, 32 + hdrB⟩) (hhdrB : 56 ≤ hdrB)
    (hsz : hashedLen6 P ≤ 8 * ws.length) (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {m : ℕ} (hm : m < 4) :
    K.ofLane (dLane (Lvm.digestAt ((reassemble4 P (decode6 P ws)).extract 0 hdrB) 24) m) =
      kv M (hdrLaneC (3 + m)) := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrB := by
    rw [qOf_size6 P ws (by omega) (Lvm6.Q.hB6 hsz (by omega)), hP1]
  have hblHdr : Lvm.Replay.bl (π.extract 0 hdrB) = Lvm6.Q.hdrOf6 tr :=
    extract_hdr_reassemble4 hP2 h0 hP1 hsz1
  have hb1 : bOff6 P 1 = 48 := by
    cases P with
    | nil => simp at hP2
    | cons a r =>
      simp only [List.getD_cons_zero] at h0; subst h0; rfl
  have hb2 : bOff6 P 2 = 48 + (8 + (32 + hdrB) + 32) := by
    cases P with
    | nil => simp at hP2
    | cons a r => cases r with
      | nil => simp at hP2
      | cons b r' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 hP1
        subst h0; subst hP1
        simp only [bOff6, Lvm6.Q.lens6, Lvm.QLink.slenS, List.take_succ_cons, List.take_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
  have h1 : ∀ l < 4, Lvm.laneAt (π.extract 0 hdrB) (24 + 8 * l) = (M.k (sbC + Lvm6.Q.hdrW (3 + l))).val := by
    intro l hl
    have hcell : Lvm6.Q.hdrW (3 + l) < ws.length := by
      have hbd := bOff6_mono4 P (a := 2) (b := P.length) hP2
      rw [bOff6_end4, hb2] at hbd
      have := hsz
      simp only [Lvm6.Q.hdrW, Lvm6.Q.seedW]; omega
    have hM1 : M.k (sbC + Lvm6.Q.hdrW (3 + l)) = laneK ws (Lvm6.Q.hdrW (3 + l)) := by
      simpa [sbC] using hM (Lvm6.Q.hdrW (3 + l)) hcell
    have hlane : Lvm.laneAt (π.extract 0 hdrB) (24 + 8 * l) =
        Lvm.laneAt (Lvm.Replay.qOf tr 1) (32 + (24 + 8 * l)) := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (Lvm.laneAt (π.extract 0 hdrB) (24 + 8 * l)).toNat = (Lvm.laneAt (Lvm.Replay.qOf tr 1) (32 + (24 + 8 * l))).toNat
      rw [Lvm.VEq.toNat_laneAt, Lvm.VEq.toNat_laneAt]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ((π.extract 0 hdrB).get! (24 + 8 * l + k.val)) = ((Lvm.Replay.qOf tr 1).get! (32 + (24 + 8 * l) + k.val)) := by
        rw [Lvm.Replay.get!_bl, Lvm.Replay.get!_bl, hblHdr, Lvm6.Q.hdrOf6,
          List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
        congr 1; omega
      rw [hk]
    rw [hlane, hM1]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (Lvm.laneAt (Lvm.Replay.qOf tr 1) (32 + (24 + 8 * l))).toNat = (laneK ws (Lvm6.Q.hdrW (3 + l))).val.toNat
    have hq1 : Lvm.Replay.bl (Lvm.Replay.qOf tr 1) = ((wordsBytes ws).drop 56).take (32 + hdrB) := by
      have := bl_qOf6 P ws (by omega : 1 < P.length)
      rw [hP1, hb1] at this; exact this
    have hleEq : (Lvm.laneAt (Lvm.Replay.qOf tr 1) (32 + (24 + 8 * l))).toNat =
        Lvm.QLink.lw ws (Lvm6.Q.hdrW (3 + l)) := by
      rw [Lvm.VEq.toNat_laneAt, Lvm.QLink.lw]
      have hwb : ∀ b < 8, (((wordsBytes ws).drop 56).take (32 + hdrB)).getD (32 + (24 + 8 * l) + b) 0 =
          (wordsBytes ws).getD (8 * Lvm6.Q.hdrW (3 + l) + b) 0 := fun b hb => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          ← List.getD_eq_getElem?_getD, show 56 + (32 + (24 + 8 * l) + b) = 8 * Lvm6.Q.hdrW (3 + l) + b by
            simp only [Lvm6.Q.hdrW, Lvm6.Q.seedW]; omega]
      have hstep : ∀ b < 8, ((Lvm.Replay.qOf tr 1).get! (32 + (24 + 8 * l) + b)).toNat =
          Lvm.QLink.lw ws (Lvm6.Q.hdrW (3 + l)) / 256 ^ b % 256 := fun b hb => by
        rw [Lvm.Replay.get!_bl, hq1, hwb b hb, Lvm.QLink.byte_of_lane ws (Lvm6.Q.hdrW (3 + l)) b hb]
        simp [Nat.toUInt8]
      have hsum : ∑ i : Fin 8, ((Lvm.Replay.qOf tr 1).get! (32 + (24 + 8 * l) + i.val)).toNat * 256 ^ (i : ℕ) =
          ∑ i : Fin 8, (Lvm.QLink.lw ws (Lvm6.Q.hdrW (3 + l)) / 256 ^ (i : ℕ) % 256) * 256 ^ (i : ℕ) :=
        Finset.sum_congr rfl fun i _ => by rw [hstep i.val i.isLt]
      rw [hsum, Fin.sum_univ_eight]
      set xw := Lvm.QLink.lw ws (Lvm6.Q.hdrW (3 + l))
      have hlt : xw < 2 ^ 64 := (ws.getD (Lvm6.Q.hdrW (3 + l)) 0).isLt
      change (xw / 1 % 256) * 1 + (xw / 256 % 256) * 256 + (xw / 256 ^ 2 % 256) * 256 ^ 2 +
        (xw / 256 ^ 3 % 256) * 256 ^ 3 + (xw / 256 ^ 4 % 256) * 256 ^ 4 +
        (xw / 256 ^ 5 % 256) * 256 ^ 5 + (xw / 256 ^ 6 % 256) * 256 ^ 6 +
        (xw / 256 ^ 7 % 256) * 256 ^ 7 = xw
      omega
    rw [hleEq]
    rfl
  have hd : dLane (Lvm.digestAt (π.extract 0 hdrB) 24) m = Lvm.laneAt (π.extract 0 hdrB) (24 + 8 * m) := by
    refine Lvm6.word_ext fun k hk => ?_
    rw [Lvm6.byteOf_dLane _ _ hk, byteOf_laneAt4 _ _ hk]
    simp only [Lvm.digestAt, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray,
      Vector.getElem?_eq_getElem (by omega : 8 * m + k < 32), Vector.getElem_ofFn, Option.getD_some]
    rw [show 24 + (8 * m + k) = 24 + 8 * m + k by omega]
  rw [hd, h1 m hm]
  unfold kv hdrLaneC
  simp only [sbC, Lvm6.Q.hdrW, Lvm6.Q.seedW, Nat.zero_add]
  rfl

/-! ### Abstract `afterV` Output Length Lemmas (Zero Circuit Evaluation!) -/

private theorem afterV_bind_elim {α β : Type} :
    ∀ (vs : List V.Val) (p : VerifierProgram α) (f : α → VerifierProgram β) {b : β},
      afterV (p >>= f) vs = some (.ret b) →
      ∃ l₁ l₂ a, vs = l₁ ++ l₂ ∧ afterV p l₁ = some (.ret a) ∧ afterV (f a) l₂ = some (.ret b)
  | [], .ret a, _, _, h => ⟨[], [], a, rfl, rfl, h⟩
  | v :: vs, .ret a, _, _, h => ⟨[], v :: vs, a, rfl, rfl, h⟩
  | [], .fail, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | _ :: _, .fail, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | [], .read _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | [], .sample _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | [], .grind _ _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | _ :: _, .grind _ _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | [], .commit _ _ _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | [], .query _ _ _, _, _, h => by simp [Bind.bind, VerifierProgram.bind, afterV] at h
  | v :: vs, .read k, f, _, h => by
      cases v <;> simp only [Bind.bind, VerifierProgram.bind, afterV, reduceCtorEq] at h
      obtain ⟨l₁, l₂, a, rfl, h1, h2⟩ := afterV_bind_elim vs (k _) f h
      exact ⟨_ :: l₁, l₂, a, rfl, h1, h2⟩
  | v :: vs, .sample k, f, _, h => by
      cases v <;> simp only [Bind.bind, VerifierProgram.bind, afterV, reduceCtorEq] at h
      obtain ⟨l₁, l₂, a, rfl, h1, h2⟩ := afterV_bind_elim vs (k _) f h
      exact ⟨_ :: l₁, l₂, a, rfl, h1, h2⟩
  | v :: vs, .commit ht w k, f, _, h => by
      cases v <;> simp only [Bind.bind, VerifierProgram.bind, afterV, reduceCtorEq] at h
      split at h
      · rename_i hc
        obtain ⟨l₁, l₂, a, rfl, h1, h2⟩ := afterV_bind_elim vs k f h
        exact ⟨_ :: l₁, l₂, a, rfl, by simp [afterV, hc, h1], h2⟩
      · simp at h
  | v :: vs, .query i ps k, f, _, h => by
      cases v <;> simp only [Bind.bind, VerifierProgram.bind, afterV, reduceCtorEq] at h
      split at h
      · rename_i hc
        obtain ⟨l₁, l₂, a, rfl, h1, h2⟩ := afterV_bind_elim vs (k _) f h
        exact ⟨_ :: l₁, l₂, a, rfl, by simp [afterV, hc, h1], h2⟩
      · simp at h

private theorem afterV_pure_elim {α : Type} {a b : α} {vs : List V.Val}
    (h : afterV (pure a : VerifierProgram α) vs = some (.ret b)) : vs = [] ∧ a = b := by
  cases vs with
  | nil => simp [Pure.pure, afterV] at h; exact ⟨rfl, h⟩
  | cons _ _ => simp [Pure.pure, afterV] at h

private theorem afterV_e2Reads_len : ∀ (n : ℕ) (vs : List V.Val) (out : List E2),
    afterV (Lvm.E2V.e2Reads n) vs = some (.ret out) → out.length = n
  | 0, vs, out, h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | n + 1, vs, out, h => by
      unfold Lvm.E2V.e2Reads at h
      obtain ⟨_, l₂, x, _, _, h2⟩ := afterV_bind_elim vs _ _ h
      obtain ⟨l₃, l₄, xs, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
      obtain ⟨_, rfl⟩ := afterV_pure_elim h4
      simp [afterV_e2Reads_len n l₃ xs h3]

private theorem afterV_dDraws_len : ∀ (n : ℕ) (vs : List V.Val) (out : List E2),
    afterV (Lvm6.K.dDraws n) vs = some (.ret out) → out.length = n
  | 0, vs, out, h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | n + 1, vs, out, h => by
      unfold Lvm6.K.dDraws at h
      obtain ⟨_, l₂, x, _, _, h2⟩ := afterV_bind_elim vs _ _ h
      obtain ⟨l₃, l₄, xs, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
      obtain ⟨_, rfl⟩ := afterV_pure_elim h4
      simp [afterV_dDraws_len n l₃ xs h3]

private theorem afterV_gPoint_len (g n : ℕ) (vs : List V.Val) (out : List E2)
    (h : afterV (Lvm6.K.gPoint g n) vs = some (.ret out)) : out.length = n + 1 := by
  unfold Lvm6.K.gPoint at h
  obtain ⟨_, l₂, c, _, _, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨l₃, l₄, cs, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨_, rfl⟩ := afterV_pure_elim h4
  simp [afterV_dDraws_len n l₃ cs h3]

private theorem afterV_packRoundsN_len (g : ℕ) :
    ∀ (rs : List E2) (v : E2) (vs : List V.Val) (out : E2 × List E2),
      afterV (Lvm6.KPack.packRoundsN g rs v) vs = some (.ret out) → out.2.length = rs.length
  | [], _, vs, out, h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | r :: rs, v, vs, out, h => by
      unfold Lvm6.KPack.packRoundsN at h
      obtain ⟨_, l₂, _, _, _, h2⟩ := afterV_bind_elim vs _ _ h
      obtain ⟨_, l₃, _, _, _, h3⟩ := afterV_bind_elim l₂ _ _ h2
      obtain ⟨l₄, l₅, res, _, h4, h5⟩ := afterV_bind_elim l₃ _ _ h3
      obtain ⟨_, rfl⟩ := afterV_pure_elim h5
      simp [afterV_packRoundsN_len g rs _ l₄ res h4]

private theorem afterV_sumcheckE2_len (g count : ℕ) :
    ∀ (modes : List (Option E2)) (claim : E2) (vs : List V.Val) (out : List E2 × E2),
      afterV (Lvm.E2V.sumcheckE2 g claim count modes) vs = some (.ret out) → out.1.length = modes.length
  | [], _, vs, out, h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | m :: ms, cl, vs, out, h => by
      unfold Lvm.E2V.sumcheckE2 at h
      obtain ⟨_, l₂, _, _, _, h2⟩ := afterV_bind_elim vs _ _ h
      obtain ⟨_, l₃, _, _, _, h3⟩ := afterV_bind_elim l₂ _ _ h2
      obtain ⟨l₄, l₅, res, _, h4, h5⟩ := afterV_bind_elim l₃ _ _ h3
      obtain ⟨_, rfl⟩ := afterV_pure_elim h5
      simp [afterV_sumcheckE2_len g count ms _ l₄ res h4]

private theorem afterV_layer6_ptLen (κ step : ℕ) (cl : Lvm.E2V.KClaim E2) (vs : List V.Val)
    (cl' : Lvm.E2V.KClaim E2) (h : afterV (Lvm6.K.layer6 κ step cl) vs = some (.ret cl')) :
    cl'.point.length = cl.point.length := by
  unfold Lvm6.K.layer6 at h
  obtain ⟨_, l₂, _, _, _, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨_, l₃, _, _, _, h3⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨_, l₄, _, _, _, h4⟩ := afterV_bind_elim l₃ _ _ h3
  obtain ⟨l₅, l₆, vp, _, h5, h6⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, l₇, lv, _, _, h7⟩ := afterV_bind_elim l₆ _ _ h6
  unfold Lvm6.KPack.layerTailE2N at h7
  obtain ⟨_, l₈, _, _, _, h8⟩ := afterV_bind_elim l₇ _ _ h7
  obtain ⟨_, l₉, _, _, _, h9⟩ := afterV_bind_elim l₈ _ _ h8
  obtain ⟨_, l₁₀, _, _, _, h10⟩ := afterV_bind_elim l₉ _ _ h9
  obtain ⟨_, rfl⟩ := afterV_pure_elim h10
  exact afterV_packRoundsN_len _ _ _ l₅ vp h5

private theorem afterV_layers6_ptLen (κ : ℕ) :
    ∀ (steps : List ℕ) (cl : Lvm.E2V.KClaim E2) (vs : List V.Val)
      (cl' : Lvm.E2V.KClaim E2),
      afterV (Lvm6.K.layers6 κ steps cl) vs = some (.ret cl') → cl'.point.length = cl.point.length
  | [], _, vs, cl', h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | s :: ss, cl, vs, cl', h => by
      unfold Lvm6.K.layers6 at h
      obtain ⟨l₁, l₂, c1, _, h1, h2⟩ := afterV_bind_elim vs _ _ h
      exact (afterV_layers6_ptLen κ ss c1 l₂ cl' h2).trans (afterV_layer6_ptLen κ s cl l₁ c1 h1)

private theorem afterV_treeProg18_lens (vs : List V.Val) (outT : Lvm6.K.TreeOut)
    (h : afterV (Lvm6.K.treeProg 18) vs = some (.ret outT)) :
    outT.ρ.length = 17 ∧ outT.en.pt.length = 22 ∧ outT.en.s.length = 64 := by
  unfold Lvm6.K.treeProg at h
  obtain ⟨_, l₂, δ, _, _, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨l₃, l₄, ρ, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨_, l₅, dd, _, _, h5⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, l₆, u, _, _, h6⟩ := afterV_bind_elim l₅ _ _ h5
  obtain ⟨_, l₇, o', _, _, h7⟩ := afterV_bind_elim l₆ _ _ h6
  obtain ⟨l₈, l₉, hd, _, h8, h9⟩ := afterV_bind_elim l₇ _ _ h7
  obtain ⟨l₁₀, l₁₁, en, _, h10, h11⟩ := afterV_bind_elim l₉ _ _ h9
  obtain ⟨_, rfl⟩ := afterV_pure_elim h11
  have hρLen : ρ.length = 17 := afterV_gPoint_len _ _ l₃ ρ h3
  unfold Lvm6.K.kHead6 at h8
  obtain ⟨_, l₈b, lanes, _, _, h8b⟩ := afterV_bind_elim l₈ _ _ h8
  obtain ⟨l₈c, l₈d, cl, _, h8c, h8d⟩ := afterV_bind_elim l₈b _ _ h8b
  obtain ⟨_, rfl⟩ := afterV_pure_elim h8d
  have hclPt : cl.point.length = 14 := by
    rw [afterV_layers6_ptLen 18 _ _ l₈c cl h8c]
    simp [Lvm6.K.firstClaimT, hρLen]
  unfold Lvm6.K.treeEnd6 at h10
  obtain ⟨l₁₀a, l₁₀b, lv, _, h10a, h10b⟩ := afterV_bind_elim l₁₀ _ _ h10
  obtain ⟨l₁₀c, l₁₀d, s, _, h10c, h10d⟩ := afterV_bind_elim l₁₀b _ _ h10b
  obtain ⟨_, l₁₀e, _, _, _, h10e⟩ := afterV_bind_elim l₁₀d _ _ h10d
  obtain ⟨_, rfl⟩ := afterV_pure_elim h10e
  have hlvLen : lv.1.length = 8 := by
    simpa using afterV_sumcheckE2_len _ _ _ _ l₁₀a lv h10a
  have hsLen : s.length = 64 := afterV_e2Reads_len 64 l₁₀c s h10c
  refine ⟨hρLen, ?_, hsLen⟩
  simp [hlvLen, hclPt]

/-- Abstract `Leaf4` phase-replay helper: takes abstract `(tOut : TreeOutC)` and `(pC : Ptr)`
so `treeG6` / `progLeaf4` are NEVER unfolded during replay proof checking. -/
private theorem leaf4_replay_of_ok
    {cCtx : Ctx} {M : Mem} {ws : List Word} {vk c : Digest}
    (hGuard : guardInner4All = true)
    (hPlanL : plan4OkB planLeaf4_t8 opensLeaf4_t8 = true)
    (hLink : LaneLink4 planLeaf4_t8 opensLeaf4_t8 ws)
    (hMws0 : ∀ j < ws.length, M.k j = laneK ws j)
    (hPowLanes : PowLanes6 planLeaf4_t8 ws)
    (hGateC : gateC.val M = 1)
    (hHdr : ChildHdr4 false vk c (decode6 planLeaf4_t8 ws))
    (tOut : TreeOutC)
    (hTreeRuns : Runs M (layItems (Lvm6.QK.treeItems 18) aTreeLeaf4) (Lvm6.K.treeProg 18) (TreeRep M tOut))
    (pC : Ptr)
    (hCcOk : Ok cCtx M (ccGoLeaf4 tOut ccbC gateC) pC) :
    (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c
      (reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws))).runSeq (decode6 planLeaf4_t8 ws) = some true := by
  obtain ⟨hSLFull, hSPFull, _, _⟩ := guardInner4All_ok hGuard
  obtain ⟨hP1, hPLen, hL0ht, hL0lb, hL0d, hL1d, hL1ht, hL1lb,
    ho0t, ho0h, ho0per, ho0row, ho0pd, ho0pd1, ho0l0, ho0lRB,
    ho1t, ho1h, ho1per, ho1row, ho1pd, ho1pd1, ho1l0, ho1lRB,
    hTreePlain, hTreeFilt, hOpenEq, hLW1, hComE, hLW2, hLW3, hLW4,
    ha0Hi, ha0Ood, ha0Y, ha0Pos, ha0PosE, ha0Lam, ha1Rnd, ha1Sc, ha1Pos, ha1PosE, ha1Sum, hwEnd,
    hDrawsIn12, hScAt2⟩ := leaf4_phase_lanes
  have ho0lR : ∀ j, 1 ≤ j → j < 6 → (planLeaf4_t8.getD ((opensLeaf4_t8.getD 0 default).pd0 + j) default).len = 32 := by
    intro j hj1 hj6
    have hall := List.all_eq_true.mp ho0lRB
    have hmem : j ∈ ([1, 2, 3, 4, 5] : List ℕ) := by interval_cases j <;> decide
    exact beq_iff_eq.mp (hall j hmem)
  have ho1lR : ∀ j, 1 ≤ j → j < 4 → (planLeaf4_t8.getD ((opensLeaf4_t8.getD 1 default).pd0 + j) default).len = 32 := by
    intro j hj1 hj4
    have hall := List.all_eq_true.mp ho1lRB
    have hmem : j ∈ ([1, 2, 3] : List ℕ) := by interval_cases j <;> decide
    exact beq_iff_eq.mp (hall j hmem)
  refine VInner4Fast_runSeq_of_walk4 (isPure := false) hPlanL hLink hP1 hHdr
    plans4_sched_static.1 plans4_sched_static.2.1 ⟨rfl, rfl⟩ fun ns0 hns0 hInv0 => ?_
  set tr := decode6 planLeaf4_t8 ws
  set π := reassemble4 planLeaf4_t8 tr
  have hSchSplit : schedLeaf4_t8 =
      [.cap4 0] ++ ([.D 42, .E 2] ++ (PLeaf4_t8.treePart ++ (PLeaf4_t8.ringPart false ++ openPart2Inner4))) := by
    unfold schedLeaf4_t8 Shape4.commitPart2
    rw [hOpenEq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  rw [hSchSplit] at hInv0 ⊢
  -- Phase 1: commit (`.cap4 0` + `[.D 42, .E 2]`)
  obtain ⟨sC0, nsC0, haC0, hIC0, hrC0, hvC0⟩ :=
    sim_stepItem4 hPlanL hLink hMws0 hPowLanes (.cap4 0) hInv0
  dsimp only [stepMeta4] at hIC0
  obtain ⟨sC1, nsC1, haC1, hIC1, hrC1, heC1, hnC1, hpC1, _⟩ :=
    sim_walk4_plain hPlanL hLink hMws0 hPowLanes [.D 42, .E 2] (List.all_eq_true.mp (by decide)) hIC0
  simp only [hL0ht, hL0lb] at hvC0
  have hfC1 : ([.D 42, .E 2] : List Item4).filterMap toItem6 = [.D 42, .E 2] := rfl
  rw [hfC1, hLW1] at heC1 hpC1
  have hComV := commit4_afterV (M := M) 96 (geoLeaf4.laneAt 1) hpC1 hnC1 heC1
  -- Phase 2: tree (`treeG6 18` -> `tree4Leaf x`)
  obtain ⟨sT, nsT, haT, hIT, hrT, heT, hnT, hpT, _⟩ :=
    sim_walk4_plain hPlanL hLink hMws0 hPowLanes PLeaf4_t8.treePart (List.all_eq_true.mp hTreePlain) hIC1
  rw [hTreeFilt, hLW2] at heT hpT
  obtain ⟨outT, houtTV, hTreeRep⟩ := afterV_of_runs hTreeRuns hpT hnT heT
  obtain ⟨hδ, hρ, hdd, hu, hpt, hs⟩ := hTreeRep
  obtain ⟨hρLen, hptLen, hsLen⟩ := afterV_treeProg18_lens _ outT houtTV
  -- Phase 3: ring (`ringPhaseLeafGen 16` -> `ring4 16`)
  obtain ⟨sR, nsR, haR, hIR, hrR, heR, hnR, hpR, _⟩ :=
    sim_walk4_plain hPlanL hLink hMws0 hPowLanes (PLeaf4_t8.ringPart false) (List.all_eq_true.mp (by decide)) hIT
  have hfR : (PLeaf4_t8.ringPart false).filterMap toItem6 = [.B, .G 16, .D 16] := rfl
  rw [hfR, hLW3] at heR hpR
  -- Decompose `ccGoLeaf4` via `ok_bind'`!
  unfold ccGoLeaf4 at hCcOk
  obtain ⟨hPreOk, hCc1, _⟩ := Lvm.QSig.ok_bind' hCcOk
  obtain ⟨hRingOk, hOpenOk, _⟩ := Lvm.QSig.ok_bind' hCc1
  set pr := (Lvm6.Leaf.Dep.ccPreL tOut pC).1
  obtain ⟨hprZ, hprOne, hprTv⟩ := hsA_of_ok (hsA_of_hs (hs_ccPreL tOut)) hPreOk
  set xHdr := hdr4OfProof π
  have hb0 : Lvm.u64At π 8 = 0 := by
    obtain ⟨hP2, h0, _, _, _, _⟩ := plan4OkB_full hPlanL
    have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrLen4 43 := by
      rw [qOf_size6 planLeaf4_t8 ws (by omega) (Lvm6.Q.hB6 hLink.size (by omega)), hP1]
    obtain ⟨rest, hrest⟩ := bl_reassemble4_hdr tr planLeaf4_t8 hP2 h0 ⟨hdrLen4 43, hP1⟩
    have hlenH : (Lvm6.Q.hdrOf6 tr).length = hdrLen4 43 := by
      rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1, Nat.add_sub_cancel_left]
    have hu8 : Lvm.u64At π 8 = le8 (Lvm.Replay.bl π) 8 := by
      show (Lvm.laneAt π 8).toNat = _; rw [Lvm.VEq.toNat_laneAt]
      simp only [le8, Fin.sum_univ_eight, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_append, List.sum_append, Lvm.Replay.get!_bl]
      norm_num
    rw [hu8, hrest]
    have hle8 : le8 (Lvm6.Q.hdrOf6 tr ++ rest) 8 = le8 (Lvm6.Q.hdrOf6 tr) 8 := by
      unfold le8; apply congrArg List.sum; apply List.map_congr_left; intro k hk
      have hk8 := List.mem_range.mp hk
      have h8k : 8 + k < (Lvm6.Q.hdrOf6 tr).length := by rw [hlenH]; exact lt_of_lt_of_le (by omega) (by decide : 16 ≤ hdrLen4 43)
      rw [List.getD_append _ _ _ _ h8k]
    rw [hle8]; exact hHdr.2.2.1
  have hxH : xHdr.h = Lvm.digestAt (π.extract 0 (hdrLen4 43)) 24 := by
    unfold xHdr hdr4OfProof hdrView4 modeHdrLen4
    simp only [hb0, beq_self_eq_true, ↓reduceIte]
    apply Vector.ext; intro i hi
    simp only [Lvm6.rdD, Lvm.FS.dg, Lvm.digestAt, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, Lvm.Replay.get!_bl]
  set c0 : List StackClaim6 :=
    [(fun pt => eqPt ((draws M (geoLeaf4.laneAt 1) 42).take 21) pt, ev2 M (ld2 (geoLeaf4.laneAt 1 + 9 * 42))),
     (fun pt => eqPt ((draws M (geoLeaf4.laneAt 1) 42).drop 21) pt, ev2 M (ld2 (geoLeaf4.laneAt 1 + 9 * 42 + 2)))]
  set sl : SliceClaim := ⟨outT.en.pt.take 21, fun z => outT.en.s.getD z 0⟩
  set st : List StackClaim6 := c0 ++ treeCols4 xHdr.h outT
  have hSlS : List.ofFn sl.s = tOut.s.map (ev2 M) := by
    rw [hs]
    refine List.ext_getElem (by rw [List.length_ofFn, hsLen]) fun i hi _ => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem outT.en.s 0 (by rw [hsLen]; exact hi)
  have hStV : st.map (·.2) =
      (geoLeaf4.scalarsAt 2 ++ pr.2.2 ++ ((List.range 4).map fun m => tOut.dd.getD (4 + m) pr.1) ++
        ((List.range 4).map fun m => (⟨hdrLaneC (3 + m), pr.1.re⟩ : C2))).map (ev2 M) := by
    have hz2 : ev2 M pr.1 = 0 := Lvm6.QC.ev2_of_zero hprZ
    have hzk : kv M pr.1.re = 0 := kv_re_zero hz2
    have hC1 : c0.map (·.2) = (geoLeaf4.scalarsAt 2).map (ev2 M) := by
      simp only [c0, hScAt2, hComE, List.map_cons, List.map_nil]
    have hC2 : ((List.range 4).map fun m => outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0)) =
        pr.2.2.map (ev2 M) := by
      rw [hprTv]
      apply List.map_congr_left; intro m _
      have hδM : outT.δ.getD m 0 = kv M (tOut.δ.getD m pr.1.re) := by
        rw [← hδ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases tOut.δ[m]? <;> simp [hzk]
      rw [← hdd, hδM, ← hρ]
    have hC3 : ((List.range 4).map fun m => outT.dd.getD (4 + m) 0) =
        ((List.range 4).map fun m => tOut.dd.getD (4 + m) pr.1).map (ev2 M) := by
      rw [List.map_map]; apply List.map_congr_left; intro m _
      simp only [Function.comp_def, ← hdd, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases tOut.dd[4 + m]? <;> simp [hz2]
    have hC4 : ((List.range 4).map fun m => kF (K.ofLane (dLane xHdr.h m))) =
        ((List.range 4).map fun m => (⟨hdrLaneC (3 + m), pr.1.re⟩ : C2)).map (ev2 M) := by
      rw [List.map_map]; apply List.map_congr_left; intro m hm
      have hm4 := List.mem_range.mp hm
      simp only [Function.comp_def, ev2_mk]
      have hdl := kOfLane_dLane_hdr4 (plan4OkB_full hPlanL).1 (plan4OkB_full hPlanL).2.1
        hP1 (by decide : 56 ≤ hdrLen4 43) hLink.size hMws0 hm4
      rw [hxH, hdl, show kv M pr.1.re = 0 from hzk]; rfl
    have hTC : (treeCols4 xHdr.h outT).map (·.2) =
        ((List.range 4).map fun m => outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0)) ++
        ((List.range 4).map fun m => outT.dd.getD (4 + m) 0) ++
        ((List.range 4).map fun m => kF (K.ofLane (dLane xHdr.h m))) := by
      simp only [treeCols4, List.map_append, List.map_map, Function.comp_def]
    simp only [st, List.map_append, hTC, hC1, hC2, hC3, hC4, List.append_assoc]
  have hRingRuns := hsA_of_ok (ringPhaseLeafGen_har (by decide : 16 ≤ 64) sl st tOut.s _
    (geoLeaf4.laneAt iR_L4) gateC) hRingOk
  obtain ⟨clR, hRingV, hRingEq⟩ := afterV_of_runsO_bl hRingRuns hpR hnR heR
  obtain ⟨hclEq, hvalEq⟩ := hRingEq hSlS hStV
  set rp := (Lvm6.Leaf.Dep.ringPhaseLeafGen 16 tOut.s _ (geoLeaf4.laneAt iR_L4) gateC _).1
  -- Multiaffine & `WAt` for `wBatchGMulti` of the 15 `Leaf4` claims!
  have hSlLen : sl.pt.length = 21 := by simp [sl, hptLen]
  have hStMA : ∀ cl ∈ st, cl.Multiaffine 21 := fun cl hcl => by
    rcases List.mem_append.mp hcl with h1 | h2
    · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> exact multiaffine_eqPt21 _ (by simp [draws]) _
    · exact treeCols4_multiaffine xHdr.h outT hρLen cl h2
  have hclRMA : clR.Multiaffine 21 := by
    rw [hclEq]
    exact (Lvm6.multiaffine_iff_mle 21 _).mpr
      (claimOf4_mle sl st _ hSlLen fun cl hcl => (Lvm6.multiaffine_iff_mle 21 cl).mp (hStMA cl hcl))
  have hCssEq :
      ([[c0.getD 0 default],
        [Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))],
        [c0.getD 1 default],
        ((List.range 8).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
          if m < 4 then outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0) else outT.dd.getD m 0)),
        ((List.range 4).map fun m => (fun pt => eqPt (bitsF 0 18 ++ bitsF (4 + m) 3) pt,
          kF (K.ofLane (dLane xHdr.h m))))] : List (List Lvm6.Ring.Claim)).flatten =
      Lvm6.Inner4Ary.Whir4Ext.placeLeafC (Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))) st := by
    have h8 : ((List.range 8).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
        if m < 4 then outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0) else outT.dd.getD m 0)) =
        ((List.range 4).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
          outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0))) ++
        ((List.range 4).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF (4 + m) 3) pt,
          outT.dd.getD (4 + m) 0)) := by
      rw [show List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) by decide, List.map_append, List.map_map]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun m hm => by have hm4 := List.mem_range.mp hm; simp [hm4])
        (List.map_congr_left fun m _ => by simp only [Function.comp_def, show ¬ (4 + m < 4) by omega, ↓reduceIte])
    rw [h8]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
      Lvm6.Inner4Ary.Whir4Ext.placeLeafC, st, c0, treeCols4, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, List.append_assoc]
  have hPreEq : ∀ M', M' = M → ((geoLeaf4.drawsIn 1 2).take 21).map (ev2 M') = (draws M (geoLeaf4.laneAt 1) 42).take 21 := by
    intro M' hMM; rw [hMM, hDrawsIn12, List.map_take, List.map_map]; rfl
  have hPreEq' : ∀ M', M' = M → ((geoLeaf4.drawsIn 1 2).drop 21).map (ev2 M') = (draws M (geoLeaf4.laneAt 1) 42).drop 21 := by
    intro M' hMM; rw [hMM, hDrawsIn12, List.map_drop, List.map_map]; rfl
  set cGs : List (List C2 → Cell → BM (List C2)) :=
    [wSingle (eqClaimG ((geoLeaf4.drawsIn 1 2).take 21)),
     wSingle (ringClaimG 21 (tOut.pt.take 21) rp.ft rp.gt),
     wSingle (eqClaimG ((geoLeaf4.drawsIn 1 2).drop 21)),
     eqBitsEvenFanG tOut.ρ 3,
     fun x g => do
       let z' ← g2Zero ⟨g, g⟩; let one' ← g2Const 1 z'
       let e0 ← eqAtG z' one' (x.take 18) 0; let eTop ← g2Mul e0 (x.getD 20 z') z'
       eqTreeScaledG z' eTop ((x.drop 18).take 2)]
  have hGs : List.Forall₂ (fun G cs => ClaimsAtN 21 (fun M' => M' = M) cs G) cGs
      [[c0.getD 0 default],
       [Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))],
       [c0.getD 1 default],
       ((List.range 8).map fun m => (fun pt => eqPt (outT.ρ ++ [0] ++ bitsF m 3) pt,
         if m < 4 then outT.dd.getD m 0 + eqAtF outT.ρ 0 * kF (outT.δ.getD m 0) else outT.dd.getD m 0)),
       ((List.range 4).map fun m => (fun pt => eqPt (bitsF 0 18 ++ bitsF (4 + m) 3) pt,
         kF (K.ofLane (dLane xHdr.h m))))] := by
    refine List.Forall₂.cons (wSingle_okN 21 (eqClaim_ok _ _ _ _ hPreEq)) ?_
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · have hRO : Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) =
          Lvm6.Ring.ringClaim 21 sl.pt (List.ofFn sl.s) [] (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) := by
        unfold Lvm6.ringOf; rw [hSlLen]
      rw [hRO]
      exact ringClaim_ok _ 21 (tOut.pt.take 21) rp.ft rp.gt sl.pt (List.ofFn sl.s)
        (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) fun M' hMM => by
          rw [hMM]; exact ⟨by rw [List.map_take, hpt], rfl, rfl⟩
    refine List.Forall₂.cons (wSingle_okN 21 (eqClaim_ok _ _ _ _ hPreEq')) ?_
    refine List.Forall₂.cons ?_ ?_
    · exact eqBitsEvenFanG_okN 21 _ tOut.ρ outT.ρ 3 (by omega) _ fun M' hMM => by rw [hMM]; exact hρ
    refine List.Forall₂.cons (leaf4RootFan_okN _ _) List.Forall₂.nil
  have hw0 : WAt (ℓ := 7) (fun M' => M' = M) (w₀4 clR) (wBatchGMulti cGs rp.lam) := by
    have hMA0 := hclEq ▸ hclRMA
    unfold claimOf4 at hMA0
    rw [← hCssEq] at hMA0
    have hW := wBatchGMulti_ok _ cGs (ev2 M rp.lam) rp.lam (fun M' => M' = M) hGs
      (fun M' hMM => by rw [hMM]) hMA0
    rw [hclEq]; unfold claimOf4; rw [← hCssEq]; exact hW
  -- Phase 4: openPart2Inner4 via `walk4_openPart2_afterV`!
  obtain ⟨segOpen, nsFin, hAccOpen, hOffFin, hRunOpen, hOpenV⟩ :=
    walk4_openPart2_afterV hPlanL hLink hMws0 hPowLanes false ccbC gateC hGateC
      hIR (geoLeaf4.laneAt iO_L4) (geoLeaf4.laneAt (iO_L4 + 21)) (geoLeaf4.laneAt (iO_L4 + 21) + 14)
      (geoLeaf4.laneAt (iO_L4 + 24)) (geoLeaf4.laneAt (iO_L4 + 25)) (geoLeaf4.laneAt (iO_L4 + 26))
      (geoLeaf4.laneAt (iO_L4 + 27)) (geoLeaf4.laneAt (iO_L4 + 29)) (geoLeaf4.laneAt (iO_L4 + 44))
      (geoLeaf4.laneAt (iO_L4 + 44) + 2 * 517) (geoLeaf4.laneAt (iO_L4 + 46)) (geoLeaf4.laneAt (iO_L4 + 48))
      (opensLeaf4_t8.getD 0 default) (opensLeaf4_t8.getD 1 default) rfl rfl
      ho0t ho0h ho0per ho0row ho0pd ho0pd1 ho0l0 ho0lR
      ho1t ho1h ho1per ho1row ho1pd ho1pd1 ho1l0 ho1lR
      hL0d hL1d hL1ht hL1lb hLW4 ha0Hi rfl ha0Ood ha0Y ha0Pos ha0PosE ha0Lam
      ha1Rnd ha1Sc rfl ha1Pos ha1PosE ha1Sum hwEnd
      clR hclRMA rp.val hvalEq _ (fun M' => M' = M) rfl hw0 _ hOpenOk
  -- Combine all 4 phases into `afterV (progInner4 inner4Phases 0 xHdr) (valsOfNV4 π nsFin.acc) = some (.ret true)`!
  have hProgV : afterV (progInner4 inner4Phases 0 xHdr) (valsOfNV4 π nsFin.acc) = some (.ret true) := by
    have hTree4V : afterV (tree4Leaf xHdr) (valsOfNV4 π sT) = some (.ret (sl, treeCols4 xHdr.h outT)) := by
      unfold tree4Leaf
      rw [show valsOfNV4 π sT = valsOfNV4 π sT ++ [] by simp, afterV_bind_append _ houtTV]; rfl
    have hAllVals : valsOfNV4 π nsFin.acc =
        (.cap 22 96 :: valsOfNV4 π sC1) ++ valsOfNV4 π sT ++ valsOfNV4 π sR ++ valsOfNV4 π segOpen := by
      rw [hAccOpen, haR, haT, haC1, haC0, hns0]
      simp only [valsOfNV4, List.reverse_append, List.reverse_nil, List.nil_append,
        List.map_append, List.append_assoc] at hvC0 ⊢
      rw [hvC0, List.singleton_append, List.cons_append]
    rw [hAllVals]
    unfold progInner4 inner4Phases
    simp only [List.append_assoc]
    rw [afterV_bind_append _ hComV, afterV_bind_append _ hTree4V, afterV_bind_append _ hRingV]
    exact hOpenV
  have hFTrue : guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) π nsFin.acc = true := by
    unfold guardGate4
    rw [hGuard, Bool.true_and,
      FInner4_eq_spec twin4_leaf4 (twin4_pure4_step2 hSLFull hSPFull) (twin4_pure4_rec hSLFull hSPFull)]
    unfold FInner4Spec
    rw [hb0]
    exact Lvm6.Node.replay_of_afterV _ _ hProgV
  refine ⟨nsFin, ?_⟩
  have hSing : ∀ (π' : Proof) (it : Item4) (ns : NS4) (f : NS4 → OProg Bool),
      walk4 π' PLeaf4_t8.levels [it] ns f = stepItem4 π' PLeaf4_t8.levels it ns f := fun _ _ _ _ => rfl
  simp only [walk4_append, hSing]
  dsimp only [π, tr]
  rw [hrC0, hrC1, hrT, hrR, hRunOpen]
  simp only [OProg.runSeq]
  rw [decide_eq_true hOffFin, Bool.and_true]
  exact congrArg some hFTrue

/-- Explicit-witness `Leaf4` `ChildOk4` soundness at abstract `ly`: returns `ChildOk4` on the exact
concrete `(wsOfQ4 copy q, sigOfQ4 copy q)` read directly from stack `q`! -/
theorem leaf4_childOk_of_wiring_at_explicit {copy : ℕ} {isB2 : Bool} (hcopy : copy = 0 ∨ copy = 1)
    (hGuard : guardInner4All = true)
    {ly : Lay} (hSL : StaticOkLeaf4At ly)
    {vk c : Digest} {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 isB2 q)
    (hCopyB : copy = 0 → isB2 = false)
    (hpw1 : pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 11 + l) = digWordK vk l)
    (hW : WiringRelE (tiLeaf4Of ly).Q (tiLeaf4Of ly).lay (zViewOf4 (tiLeaf4At copy ly) pw q)) :
    ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planLeaf4_t8 false vk c
      (decode6 planLeaf4_t8 (wsOfQ4 copy q)) (sigOfQ4 copy q) := by
  set ti := tiLeaf4At copy ly
  set ti0 := tiLeaf4Of ly
  set z := zViewOf4 ti pw q
  set M := memOf ly z
  have hPub : PubCells ti := fun l hl => by
    obtain ⟨h1, h2, h3⟩ := hSL.pub l hl
    have hpb : Lvm6.QD.pubBase ti = Lvm6.QD.pubBase (tiLeaf4Of ly) := by unfold Lvm6.QD.pubBase; rfl
    refine ⟨h1, by rw [hpb]; exact h2, ?_⟩
    rw [Lvm6.Ty.src?_eq, hpb]
    exact (Lvm6.Ty.src?_eq (tiLeaf4Of ly) _).symm.trans h3
  have hStreamC : StreamCells ti (cellPar6 (regBase6 ly .sflat) (regBase6 ly .sigma)) :=
    fun j hj => hSL.grd.streamCells j hj
  have hKs : ksAliasPB (ksPInner4 copy false) ti = true := by
    rcases hcopy with rfl | rfl
    · exact hSL.ks0
    · exact hSL.ks1
  -- 1. Extract circuit segments + aux rows from `WiringRelE` (via `ti0 = tiLeaf4Of ly`, identical `.Q` and `.lay`!)
  have hTiOne : ti.src? ly.one = some .one := by
    rw [Lvm6.Ty.src?_eq]
    exact (Lvm6.Ty.src?_eq (tiLeaf4Of ly) ly.one).symm.trans hSL.one
  have hZOne : z ly.one = 1 := zViewOf4_one ti pw q hTiOne
  have hOkAll : Ok (ctxOf progLeaf4) M famLeaf4 ⟨nK, 0⟩ :=
    segs_of_wiringRelE famLeaf4 nK 0 ti0 z rfl hSL.lay hSL.grd.wf hSL.grd.twinsOk hSL.grd.noE3
      hSL.asm.readd hZOne hW
  have hAuxRow : ∀ b ∈ ly.aux, ∀ r ∈ b.rows, ARowHolds ly z 0 r :=
    fun b hb r hr => blkRows_of_wiringRelE ti0 z hSL.lay hSL.grd.noE3 hZOne hW hb r hr
  have hGateK : M.k (pbC + 1) = 1 := by
    have h := (pub_cell_zView4 hPub pw q (by decide : 1 < 2 ^ 10)).trans hpw1
    simpa only [M, z, ti, tiLeaf4At] using h
  have hGateC : gateC.val M = 1 := by
    show Lvm.FE.ofK (M.k (pbC + 1)) = 1; rw [hGateK]; rfl
  have hC : digAt M.k (pbC + 7) = c := digAt_of_digWordK fun l hl => by
    have h := pub_cell_zView4 hPub pw q (by omega : 7 + l < 2 ^ 10)
    rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwC l hl] at h
    simpa only [M, z, ti, tiLeaf4At, Nat.add_assoc] using h
  have hVk : digAt M.k (pbC + 11) = vk := digAt_of_digWordK fun l hl => by
    have h := pub_cell_zView4 hPub pw q (by omega : 11 + l < 2 ^ 10)
    rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwV l hl] at h
    simpa only [M, z, ti, tiLeaf4At, Nat.add_assoc] using h
  -- 2. Stream words `ws := wsOf M` (`2^16` words, matching `STREAM_{copy}` on `j < 2^15`!)
  set ws : List Word := wsOf M
  have hwsLen : ws.length = 2 ^ 16 := wsOf_length M
  have hMws : ∀ j < ws.length, M.k (sbC + j) = laneK ws j := fun j hj =>
    (laneK_wsOf M (by omega)).symm
  have hMws0 : ∀ j < ws.length, M.k j = laneK ws j := fun j hj => by simpa [sbC] using hMws j hj
  have hStreamQ : ∀ j < 2 ^ 15, M.k (sbC + j) = FK.ofBF64 (q (2 ^ 15 * (10 + copy) + j)) := fun j hj =>
    stream_cell_zView4 (ti := ti) hSL.disj hSL.sflat rfl hcopy hStreamC pw q hj
  -- 3. Decompose `famLeaf4` via `ok_bind'`
  unfold famLeaf4 at hOkAll
  obtain ⟨hTreeOk, hRest1, _⟩ := Lvm.QSig.ok_bind' hOkAll
  obtain ⟨hLinkOk, hRest2, _⟩ := Lvm.QSig.ok_bind' hRest1
  obtain ⟨hSigBindOk, hCcOk, _⟩ := Lvm.QSig.ok_bind' hRest2
  obtain ⟨hSigOk, _, _⟩ := Lvm.QSig.ok_bind' hSigBindOk
  -- 4. Extract `PowLanes6`, `PosBits`, `SigBits`, `LaneLink4`, `PadOkB`, `SigOk`, `ChildHdr4`
  have hPlanL : plan4OkB planLeaf4_t8 opensLeaf4_t8 = true := plans4_verified.2.2.2.2.1
  have hHashedL : hashedLen6 planLeaf4_t8 = 216192 := plans4_verified.2.1
  have hNBlkL : Lvm.KSponge.nBlk (hashedLen6 planLeaf4_t8) = 1590 := plans4_verified.2.2.1
  have hSzL : hashedLen6 planLeaf4_t8 ≤ 8 * ws.length := by rw [hHashedL, hwsLen]; decide
  have hBitsOut := bitsOuts4 hSL.bits hAuxRow
  have hPowLanes : PowLanes6 planLeaf4_t8 ws :=
    powLanes4_of_rows hPlanL plans4_static_facts.2.2.2.2.2.2.2.2.1 hSL.pow hAuxRow hSzL
  have hPosBits := posBits_of_outs4
    (fun S hS => List.mem_append_right _ hS) hBitsOut
  have hPerL : ∀ o ∈ opensLeaf4_t8, o.per * o.h ≤ 128 ∧ 0 < o.per := fun o ho => by
    have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.1 o ho
    simp only [decide_eq_true_eq] at h; exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  have hHi0L : ∀ o ∈ opensLeaf4_t8, 1 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ planLeaf4_t8.length := fun o ho => by
    have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.1 o ho
    simp only [decide_eq_true_eq] at h; exact ⟨h.1, h.2.2.2.2.2.2.2.1⟩
  have hPdBoundL : ∀ k < opensLeaf4_t8.length, ∀ qIdx < nDraws4 opensLeaf4_t8 k,
      ansLane6 planLeaf4_t8 ((opensLeaf4_t8.getD k default).pd0 + qIdx) + 2 ≤ 2 ^ 16 := by
    obtain ⟨hP2, hP0, hPtail, _, _, _⟩ := plan4OkB_full hPlanL
    have h0' : (planLeaf4_t8.getD 0 default).len = 7 := by rw [hP0]
    have hmod : ∀ i, 1 ≤ i → i < planLeaf4_t8.length → (planLeaf4_t8.getD i default).len % 8 = 0 :=
      fun i h1 hi => (hPtail i h1 hi).1
    intro k hk qIdx hqIdx
    have hlt : (opensLeaf4_t8.getD k default).pd0 + qIdx < planLeaf4_t8.length := by
      have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.2.2.1 k (List.mem_range.mpr hk)
      simp only [decide_eq_true_eq] at h; omega
    have hbd := ansLane6_bound4 h0' hP2 hmod hSzL hlt
    rw [hwsLen] at hbd; omega
  have hQIn : QIn4 planLeaf4_t8 opensLeaf4_t8 lay6Leaf4 ws M :=
    qIn4_of_bits4 rfl rfl rfl rfl hGateK hSL.cst hPerL hPdBoundL hPosBits
  have hOBL : ∀ o ∈ opensLeaf4_t8,
      eLane6 planLeaf4_t8 o.i0 + posStride4 o * o.t ≤ 2 ^ lay6Leaf4.m ∧
      eLane6 planLeaf4_t8 o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay6Leaf4.m := fun o ho =>
    of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : opensLeaf4_t8.all (fun o =>
      decide (eLane6 planLeaf4_t8 o.i0 + posStride4 o * o.t ≤ 2 ^ lay6Leaf4.m ∧
        eLane6 planLeaf4_t8 o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay6Leaf4.m)) = true) o ho)
  have hCellsLt : (ctxOf progLeaf4).cells .K < 2 ^ 64 - 1 := hSL.asm.cellsLt
  obtain ⟨hLink, hPad⟩ := linkProgram4_sound qOk4_leaf4 hQIn (by rw [hwsLen]; decide)
    (by rw [hHashedL]) hOBL (ginj4 (max_lt hCellsLt (by decide : lay6Leaf4.sb + 2 ^ lay6Leaf4.m < 2 ^ 64 - 1)))
    (le_max_left _ _) (le_max_right _ _) hLinkOk.1 hLinkOk.2
  obtain ⟨hSigKS, hMd⟩ := sigKSin_and_md_of_sGood4 hcopy hKs pw hS
  have hSigBits : SigBits sigI4 soRLeaf4 M.k :=
    sigBits_of_outs M.k sigI4 soRLeaf4 (fun _ => noPl) (bitsSpecsLeaf4 soRLeaf4)
      (fun B hB => List.mem_append_left _ hB) (by simp [sigI4, sigI]) hBitsOut
  change Ok (ctxOf progLeaf4) M (qsigLeaf4 sigI4 sbC) pSLeaf4 at hSigOk
  obtain ⟨hSigOkRaw, hChildS, hHdrPairs, hMagic, hMode0, hNStar⟩ :=
    qsigLeaf4_sound (so := soRLeaf4) (by simp [sigI4, sigI]) hSigOk hGateK hSigKS rfl hSigBits pow_inj1024
  have hTrDig : digAt M.k sigI4.md = traceDigest (decode6 planLeaf4_t8 ws) := by
    have hB : Lvm.KSponge.nBlk (hashedLen6 planLeaf4_t8) = if copy = 0 then B0Of isB2 else 1590 := by
      rw [hNBlkL]; rcases hcopy with rfl | rfl
      · simp [hCopyB rfl, B0Of]
      · simp
    have hBK : Lvm.KSponge.nBlk (hashedLen6 planLeaf4_t8) = if copy = 0 then (if false then 1163 else 1590) else 1590 := by
      rw [hNBlkL]; rcases hcopy with rfl | rfl <;> simp
    exact traceDigest_of_sGood4 hcopy hS hPlanL plans4_static_facts.1 plans4_static_facts.2.2.1
      hHi0L hLink hPad hB hBK hStreamQ hMd
  have hSigOk' : SigOk vk (traceDigest (decode6 planLeaf4_t8 ws)) (sigAt' M.k sigI4.sg) = true := by
    rw [← hVk, ← hTrDig]; exact hSigOkRaw
  have hP1 : planLeaf4_t8.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 43⟩ := leaf4_phase_lanes.1
  have hPLen : planLeaf4_t8.length ≤ Lvm.T.qVlvm := leaf4_phase_lanes.2.1
  have hHdr : ChildHdr4 false vk c (decode6 planLeaf4_t8 ws) := by
    obtain ⟨hP2, hP0, _, _, _, _⟩ := plan4OkB_full hPlanL
    have h152 : 152 ≤ (planLeaf4_t8.getD 1 default).len := by rw [hP1]; unfold hdrLen4; decide
    have hB1 : 56 + (planLeaf4_t8.getD 1 default).len ≤ (wordsBytes ws).length := by
      rw [hP1, wordsBytes_length, hwsLen]; unfold hdrLen4; decide
    have hch := childHdr4_leaf4 (by rw [hP0]) hP2 h152 hB1
      (fun j hj => hMws j (by rw [hwsLen]; omega)) hHdrPairs hMagic hMode0 hNStar hChildS
    rw [show digAt M.k sigI4.vk = vk from hVk, show digAt M.k sigI4.cL = c from hC] at hch
    exact hch
  have hTreeRuns : Runs M (layItems (Lvm6.QK.treeItems 18) aTreeLeaf4) (Lvm6.K.treeProg 18)
      (TreeRep M (treeG6 18 aTreeLeaf4 gateC ⟨nK, 0⟩).1) :=
    hsA_of_ok (Lvm6.QK.treeHar 18 (by decide) aTreeLeaf4 gateC (ctxOf progLeaf4) M hGateC) hTreeOk
  have hReplay := leaf4_replay_of_ok hGuard hPlanL hLink hMws0 hPowLanes hGateC hHdr
    _ hTreeRuns _ hCcOk
  have hCh : ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planLeaf4_t8 false vk c
      (decode6 planLeaf4_t8 ws) (sigAt' M.k sigI4.sg) :=
    ⟨hHdr, reassemble4_size_lt hLink.size (by rw [hHashedL]; decide),
      by rw [decode6_length]; exact hPLen, tr_caps_of_plan hPlanL hLink.size,
      hReplay, hSigOk'⟩
  have hdecEq : decode6 planLeaf4_t8 ws = decode6 planLeaf4_t8 (wsOfQ4 copy q) :=
    decode6_eq_wsOfQ4 (by rw [hHashedL]; decide) hStreamQ
  have hsigEq : sigAt' M.k sigI4.sg = sigOfQ4 copy q :=
    sigAt'_eq_sigOfQ4 fun j hj =>
      sigma_cell_zView4 (ti := ti) hSL.disj hSL.sigma rfl (fun k hk => hSL.grd.sigCells k hk) pw q (by omega)
  rwa [hdecEq, hsigEq] at hCh

theorem leaf4_childOk_of_wiring_at {copy : ℕ} {isB2 : Bool} (hcopy : copy = 0 ∨ copy = 1)
    (hGuard : guardInner4All = true)
    {ly : Lay} (hSL : StaticOkLeaf4At ly)
    {vk c : Digest} {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 isB2 q)
    (hCopyB : copy = 0 → isB2 = false)
    (hpw1 : pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy ly) + 11 + l) = digWordK vk l)
    (hW : WiringRelE (tiLeaf4Of ly).Q (tiLeaf4Of ly).lay (zViewOf4 (tiLeaf4At copy ly) pw q)) :
    ∃ (ws : List Word) (σ : Sig),
      ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planLeaf4_t8 false vk c
        (decode6 planLeaf4_t8 ws) σ :=
  ⟨wsOfQ4 copy q, sigOfQ4 copy q, leaf4_childOk_of_wiring_at_explicit hcopy hGuard hSL hS hCopyB hpw1 hpwC hpwV hW⟩

private theorem tiLeaf4_eq_of : tiLeaf4 = tiLeaf4Of layLeaf4 := rfl

/-- Deployed explicit-witness specialization of `leaf4_childOk_of_wiring_at_explicit` to `layLeaf4`. -/
theorem leaf4_childOk_of_wiring_explicit {copy : ℕ} {isB2 : Bool} (hcopy : copy = 0 ∨ copy = 1)
    (hGuard : guardInner4All = true)
    {vk c : Digest} {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 isB2 q)
    (hCopyB : copy = 0 → isB2 = false)
    (hpw1 : pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 11 + l) = digWordK vk l)
    (hW : WiringRelE tiLeaf4.Q tiLeaf4.lay (zViewOf4 (tiLeaf4At copy layLeaf4) pw q)) :
    ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planLeaf4_t8 false vk c
      (decode6 planLeaf4_t8 (wsOfQ4 copy q)) (sigOfQ4 copy q) := by
  rw [tiLeaf4_eq_of] at hW
  exact leaf4_childOk_of_wiring_at_explicit hcopy hGuard (guardInner4All_ok hGuard).1 hS hCopyB hpw1 hpwC hpwV hW

/-- Deployed specialization of `leaf4_childOk_of_wiring_at` to `layLeaf4`. -/
theorem leaf4_childOk_of_wiring {copy : ℕ} {isB2 : Bool} (hcopy : copy = 0 ∨ copy = 1)
    (hGuard : guardInner4All = true)
    {vk c : Digest} {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 isB2 q)
    (hCopyB : copy = 0 → isB2 = false)
    (hpw1 : pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiLeaf4At copy layLeaf4) + 11 + l) = digWordK vk l)
    (hW : WiringRelE tiLeaf4.Q tiLeaf4.lay (zViewOf4 (tiLeaf4At copy layLeaf4) pw q)) :
    ∃ (ws : List Word) (σ : Sig),
      ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planLeaf4_t8 false vk c
        (decode6 planLeaf4_t8 ws) σ := by
  rw [tiLeaf4_eq_of] at hW
  exact leaf4_childOk_of_wiring_at hcopy hGuard (guardInner4All_ok hGuard).1 hS hCopyB hpw1 hpwC hpwV hW

/-! ## 4c. Honest 2-Child `Pure4` (`b ∈ {1, 2}`) HARs, Claim Weights & `ChildOk4` Soundness -/

/-! ### 4c.1. Mode Selector `mkIsB2` HAR -/

theorem hs_mkIsB2 {c : Ctx} {M : Mem} {z : C2} (hz : z.val M = 0)
    (isB2 : Bool) (hb : M.k (sbC + Lvm6.Q.hdrW 1) = w64 (if isB2 then 2 else 1)) :
    Hs c M (mkIsB2 z) fun o => ev2 M o = if isB2 then 1 else 0 := by
  unfold mkIsB2
  have hlin : Hs c M (lin .K inv3K inv3K z.re (kc (sbC + Lvm6.Q.hdrW 1)))
      (fun cCell => cCell.val M = z.re.val M + FE.ofK inv3K * (kc (sbC + Lvm6.Q.hdrW 1)).val M + FE.ofK inv3K) :=
    fun p h => Lvm.Loop.Build.lin_spec (c := c) (M := M) (p := p) h
  refine hs_bind hlin fun cCell hc => hs_pure ?_
  have hre0 : (z.re.val M).c₀ = 0 := congrArg FE2.re hz
  have hkv : (kc (sbC + Lvm6.Q.hdrW 1)).val M = FE.ofK (w64 (if isB2 then 2 else 1)) := by
    change FE.ofK (M.k (sbC + Lvm6.Q.hdrW 1)) = _; rw [hb]
  have hadd0 : ∀ x y : FE, (x + y).c₀ = x.c₀ + y.c₀ := fun _ _ => rfl
  have hofK_mul : ∀ a b : FK, FE.ofK a * FE.ofK b = FE.ofK (a * b) := fun a b => (map_mul FE.ofKRingHom a b).symm
  have hofK_add : ∀ a b : FK, FE.ofK a + FE.ofK b = FE.ofK (a + b) := fun a b => (map_add FE.ofKRingHom a b).symm
  have hc0 : (cCell.val M).c₀ = inv3K * w64 (if isB2 then 2 else 1) + inv3K := by
    rw [hc, hkv, hofK_mul, add_assoc, hofK_add, hadd0, hre0, zero_add]; rfl
  have hsel : inv3K * w64 (if isB2 then 2 else 1) + inv3K = if isB2 then 1 else 0 := by
    cases isB2
    · simpa using inv3K_sel.1
    · simpa using inv3K_sel.2
  have hres : (⟨cCell, z.re⟩ : C2).val M = ⟨if isB2 then 1 else 0, 0⟩ := by
    change (⟨(cCell.val M).c₀, (z.re.val M).c₀⟩ : FE2) = _
    rw [hc0, hsel, hre0]
  show FE2.toE2 ((⟨cCell, z.re⟩ : C2).val M) = _
  rw [hres]
  cases isB2 <;> rfl

/-! ### 4c.2. `S = 3, D = 8` Multi-Segment Sponge Caller HAR (`spG6MultiD8_har`) -/

private def spHeadValsD8 (M : Mem) (h a : ℕ) : Lvm6.QK.SpHeadV :=
  let s1 := a + 10 * h
  let s2 := s1 + 50
  (Lvm6.QK.gdraws M a h, Lvm6.QK.scal M s1 25,
   ev2 M (ld2 (s2 + 1)) :: Lvm6.QK.draws M (s2 + 10) 6, ev2 M (ld2 (s2 + 64)))

private def spHeadProgD8 (h : ℕ) : VerifierProgram Lvm6.QK.SpHeadV :=
  Lvm.E2V.e2Samples Lvm.E2V.gC1 h >>= fun r =>
  Lvm.E2V.e2Reads 25 >>= fun v =>
  Lvm6.K.gPoint Lvm6.KB.gSegB 6 >>= fun sl =>
  Lvm.E2V.e2Read >>= fun cst =>
  pure (r, v, sl, cst)

private def midProgD8 (rseg rlane : List E2) (cst : E2) : VerifierProgram (List E2 × E2) :=
  Lvm.E2V.sumcheckE2 Lvm.E2V.gC2 cst 3 (List.replicate 7 none) >>= fun om =>
  Lvm.E2V.e2Read >>= fun cout =>
  VerifierProgram.require (midWtD8 rseg rlane om.1 * cout = om.2) >>= fun _ =>
  pure (om.1, cout)

private def spRestD8 (h : ℕ) (x : Lvm6.QK.SpHeadV) : VerifierProgram Lvm6.K.SpOut :=
  layers6D8 h (List.range 8)
    (firstClaimD8 x.1 (x.2.2.1.take 2) (x.2.2.1.drop 2) x.2.1 x.2.2.2) >>= fun claim =>
  midProgD8 (x.2.2.1.take 2) (x.2.2.1.drop 2) x.2.2.2 >>= fun r =>
  spongeEnd6D8 h claim >>= fun en =>
  pure (x.1, x.2.1, (⟨x.2.2.1, x.2.2.2, claim, r.1, r.2⟩, en))

private theorem spCaller6D8_head (h : ℕ) :
    spCaller6D8 h = (spHeadProgD8 h >>= spRestD8 h) := by
  unfold spCaller6D8 spongeCore6D8 kHead6D8 spHeadProgD8 spRestD8 midProgD8
  simp only [bind_assoc, pure_bind]

private theorem layEnd_repGD8 (g : ℕ) : ∀ (n a : ℕ), layEnd (Lvm6.rep n [.G g]) a = a + 10 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [show Lvm6.rep (n + 1) [.G g] = [.G g] ++ Lvm6.rep n [.G g] from rfl, layEnd_append, layEnd_repGD8 g n]
    simp only [layEnd]; omega

private theorem layEnd_repR2D8 (g : ℕ) : ∀ (n a : ℕ), layEnd (Lvm6.rep n (Lvm6.rnd 2 g)) a = a + 14 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [Lvm6.QK.rep_succ, layEnd_append, layEnd_repR2D8 g n]
    simp only [Lvm6.rnd, layEnd]; omega

private theorem runs_spHeadD8 (M : Mem) (h a : ℕ) :
    Runs M (layItems (spHeadItemsD8 h) a) (spHeadProgD8 h) (fun x => x = spHeadValsD8 M h a) := by
  unfold spHeadItemsD8 spHeadProgD8
  have hsplit : layItems (Lvm6.rep h [.G 1] ++ [.E 25, .G 4, .D 6, .E 1]) a =
      layItems (Lvm6.rep h [.G 1]) a ++
      (layItems [.E 25] (a + 10 * h) ++
        (layItems [.G 4, .D 6] (a + 10 * h + 50) ++
          (layItems [.E 1] (a + 10 * h + 50 + 64) ++ []))) := by
    rw [layItems_append, layEnd_repGD8]
    simp only [layItems, List.append_nil, List.cons_append, List.nil_append]
  rw [hsplit]
  refine Lvm6.QK.runs_bind (Lvm6.QK.runs_e2Samples M (by norm_num) h a) fun r hr =>
    Lvm6.QK.runs_bind (Lvm6.QK.runs_e2Reads' M 25 _) fun v hv =>
    Lvm6.QK.runs_bind (Lvm6.QK.runs_gPoint M (by norm_num) 6 _) fun sl hsl =>
    Lvm6.QK.runs_bind (Lvm6.QK.runs_e2Read' M _) fun cst hcst =>
    Lvm6.QK.runs_pure ?_
  rw [hr, hv, hsl, hcst]; rfl

private def SpHeadRepD8 (M : Mem) (o : Lvm6.QK.SpHeadC) (x : Lvm6.QK.SpHeadV) : Prop :=
  o.r.map (ev2 M) = x.1 ∧ o.v.map (ev2 M) = x.2.1 ∧ o.sl.map (ev2 M) = x.2.2.1 ∧ ev2 M o.cst = x.2.2.2 ∧
    o.lanes.map (ev2 M) = eqKernelF (x.2.2.1.drop 2) ∧
    o.mu.map (ev2 M) = (firstClaimD8 x.1 (x.2.2.1.take 2) (x.2.2.1.drop 2) x.2.1 x.2.2.2).mu ∧
    ev2 M o.value = (firstClaimD8 x.1 (x.2.2.1.take 2) (x.2.2.1.drop 2) x.2.1 x.2.2.2).value

private theorem spHeadMultiD8_runs {c : Ctx} {M : Mem} (h a : ℕ) :
    Hs c M (spHeadGMultiD8 h a) fun o =>
      Runs M (layItems (spHeadItemsD8 h) a) (spHeadProgD8 h) (SpHeadRepD8 M o) := by
  unfold spHeadGMultiD8
  refine hs_bind (hs_g2Zero _) fun z hz => hs_bind (hs_g2One z) fun one hone => ?_
  rw [hz, add_zero] at hone
  refine hs_bind (hs_g2EqTab hz [one] _) fun lanes hlanes =>
    hs_bind (hs_g2EqTab hz [one] _) fun segs hsegs =>
    hs_bind (hs_g2Dot _ _) fun dot hdot =>
    hs_bind (hs_g2Mul _ _ _) fun value hvalue =>
      hs_pure (Lvm6.QK.runs_mono (runs_spHeadD8 M h a) fun x hx => ?_)
  subst hx
  have hlan := Lvm6.QK.eqTab_ev2 hone _ hlanes
  have hseg := Lvm6.QK.eqTab_ev2 hone _ hsegs
  have hsl : (ld2 (a + 10 * h + 50 + 1) :: List.map (fun i => ld2 (a + 10 * h + 50 + 10 + 9 * i))
      (List.range 6)).map (ev2 M) = (spHeadValsD8 M h a).2.2.1 := by
    simp [spHeadValsD8, draws, List.map_map]
  have hv : (List.map (fun i => ld2 (a + 10 * h + 2 * i)) (List.range 25)).map (ev2 M) =
      Lvm6.QK.scal M (a + 10 * h) 25 := by simp [Lvm6.QK.scal, List.map_map]
  have hr : (List.map (fun i => ld2 (a + 1 + 10 * i)) (List.range h)).map (ev2 M) =
      Lvm6.QK.gdraws M a h := by simp [Lvm6.QK.gdraws, List.map_map]
  refine ⟨hr, hv, hsl, rfl, ?_, rfl, ?_⟩
  · rw [hlan, List.map_drop, hsl]
  · have hseg2 : ev2 M (segs.getD 2 z) = (eqKernelF ((spHeadValsD8 M h a).2.2.1.take 2)).getD 2 0 := by
      rw [← hsl, ← List.map_take, ← hseg, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map]
      cases segs[2]? <;> simp [ev2, hz]
    rw [ev2, hvalue, FE2.toE2_add, FE2.fe2_mul_eq, hdot, hz, zero_add, Lvm6.QK.ev2_sum, List.map_map]
    simp only [firstClaimD8, dotF]
    rw [Lvm6.QK.foldl_add_eq_sum, zero_add]
    have hm : (FE2.toE2 ∘ fun e : C2 × C2 => C2.val M e.1 * C2.val M e.2) =
        fun e => ev2 M e.1 * ev2 M e.2 := by
      funext e; simp [ev2, FE2.fe2_mul_eq]
    rw [hm, Lvm6.QK.zip_map_mul, List.map_take, hlan, List.map_drop, hsl, hv,
      show FE2.toE2 ((segs.getD 2 z).val M) = ev2 M (segs.getD 2 z) from rfl, hseg2]
    rw [add_comm]
    rfl

private theorem rcAtD8_mem {step seg : ℕ} (hs : step < 8) (hg : seg < 3) :
    rcAtD8 step seg ∈ Lvm.keccakRC := by
  unfold rcAtD8
  have hlt : 8 * (seg + 1) - step - 1 < Lvm.keccakRC.length := by
    have hlen : Lvm.keccakRC.length = 24 := by decide
    omega
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

private theorem hs_iotaSegD8 {c : Ctx} {M : Mem} {z : C2} (hz : z.val M = 0)
    (step seg : ℕ) (hs : step < 8) (hg : seg < 3) (fs : List C2) (W : List E2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i => W.getD (Lvm.Q1.iotaPos i) 0) :
    Hs c M (iotaSegD8 z step seg fs) (fun r => ev2 M r = Lvm.Q1.iotaFG (rcAtD8 step seg) W) := by
  have hz' := Lvm6.QK.ev2_zero hz
  refine hs_bind (Lvm6.QK.hs2_mapB _ (fun i => (Lvm.Q1.rcBitG (rcAtD8 step seg) i : E2)) _ fun i _ => Lvm6.QK.hs2_const _ z)
    fun rcs hrcs => hs_mono (Lvm6.QK.hs2_dot z _) fun r hr => ?_
  rw [hr, hz', zero_add, Lvm.Q1.iotaF_reduceG (rcAtD8_mem hs hg), sumF_eq_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  simp only [Function.comp_apply]
  rw [Lvm6.QK.ev2_getDz hrcs hz', Lvm6.QK.ev2_getDz hfs hz',
    Lvm6.QK.getD_map_range _ (List.mem_range.mp hi),
    Lvm6.QK.getD_map_range _ (List.mem_range.mp hi)]

private theorem hs_iotaMultiD8G {c : Ctx} {M : Mem} {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1)
    (P step : ℕ) (hs : step < 8) (pt fs : List C2) (cl : Lvm.E2V.KClaim E2)
    (hpt : pt.map (ev2 M) = cl.point)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i => cl.weights.getD (Lvm.Q1.iotaPos i) 0) :
    Hs c M (iotaMultiD8G z one P step pt fs) (fun r => ev2 M r = iotaSD8 P step cl) := by
  have hz' := Lvm6.QK.ev2_zero hz
  refine hs_bind (Lvm6.QK.hs_tab hz hone (pt.drop P)) fun segs hsegs =>
    hs_bind (Lvm6.QK.hs2_mapB _ (fun m => Lvm.Q1.iotaFG (rcAtD8 step m) cl.weights) _ fun m hm =>
      hs_iotaSegD8 hz step m hs (List.mem_range.mp hm) fs cl.weights hfs) fun iotas hiotas =>
    hs_mono (Lvm6.QK.hs2_dot z _) fun r hr => ?_
  rw [hr, hz', zero_add]
  unfold iotaSD8 iotaGD8
  rw [sumF_eq_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  simp only [Function.comp_apply]
  rw [Lvm6.QK.ev2_getDz hsegs hz', Lvm6.QK.ev2_getDz hiotas hz', List.map_drop, hpt,
    Lvm6.QK.getD_map_range _ (List.mem_range.mp hm)]
  rfl

private theorem runs_layer6D8 (M : Mem) (κ step q : ℕ) (cl : Lvm.E2V.KClaim E2)
    (v1 : E2) (pt' : List E2)
    (hpack : Runs M (layItems (Lvm6.rep (κ + 2) (Lvm6.rnd 2 2)) q)
      (Lvm6.KPack.packRoundsN Lvm.E2V.gC3 cl.point (cl.value + iotaSD8 κ step cl))
      (fun res => res.1 = v1 ∧ res.2 = pt'))
    (lpv : List E2) (fin : E2)
    (hsc : Runs M (layItems (Lvm6.rep 11 (Lvm6.rnd 3 2)) (lCD8 κ q))
      (Lvm.E2V.sumcheckE2 Lvm.E2V.gC3 v1 4 (List.replicate 11 none))
      (fun res => res.1 = lpv ∧ res.2 = fin))
    (hB : dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (ev2 M (ld2 (lDD8 κ q)) + (1 + ev2 M (ld2 (lDD8 κ q + 2))) * ev2 M (ld2 (lDD8 κ q + 4))) = fin) :
    Runs M (layItems (layerItemsD8 κ) q) (layer6D8 κ step cl) (fun cl' => cl' =
      ⟨ev2 M (ld2 (lDD8 κ q)) + ev2 M (ld2 (lED8 κ q + 1)) * (ev2 M (ld2 (lDD8 κ q + 2)) +
        ev2 M (ld2 (lED8 κ q + 1)) * ev2 M (ld2 (lDD8 κ q + 4))), [],
        pt', Lvm.E2V.linearTransposeF (Lvm.E2V.batchWF lpv (ev2 M (ld2 (lED8 κ q + 1))))⟩) := by
  have hsplit : layerItemsD8 κ = Lvm6.rep (κ + 2) (Lvm6.rnd 2 2) ++
      (Lvm6.rep 11 (Lvm6.rnd 3 2) ++ ([.E 3] ++ [.G 2])) := by
    simp only [layerItemsD8, List.append_assoc, List.cons_append, List.nil_append]
  rw [hsplit]
  simp only [layItems_append]
  unfold layer6D8
  refine Lvm6.QK.runs_bind hpack fun vp hvp => ?_
  rw [hvp.1, hvp.2]
  refine Lvm6.QK.runs_bind hsc fun lv hlv => ?_
  obtain rfl : lv = (lpv, fin) := Prod.ext hlv.1 hlv.2
  exact Lvm6.QK.runs_layerTailB M cl pt' lpv fin (lDD8 κ q) hB

private theorem layBodyMultiD8_har {c : Ctx} {M : Mem} (κ step : ℕ) (hstep : step < 8) (q : ℕ)
    (claim : Lvm6.QK.ClaimC) (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ + 2)
    (cl : Lvm.E2V.KClaim E2) (hrep : Lvm6.QK.ClaimRep M claim cl) {z one : C2}
    (hz : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i => cl.weights.getD (Lvm.Q1.iotaPos i) 0)
    (dotG : List C2 → BM C2)
    (hdot : ∀ lp : List C2, lp.length = 11 → Hs c M (dotG lp) fun d =>
      ev2 M d = dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights) :
    HsA c M (layBodyMultiD8 κ step q claim gate z one fs dotG) fun o =>
      Runs M (layItems (layerItemsD8 κ) q) (layer6D8 κ step cl)
        (fun cl' => Lvm6.QK.ClaimRep M o cl' ∧ o.point.length = κ + 2 ∧ Lvm6.QK.LtS o.w) := by
  obtain ⟨hv, -, hpt', -⟩ := hrep
  unfold layBodyMultiD8
  refine hsA_bind (hsA_of_hs (hs_iotaMultiD8G hz hone κ step hstep claim.point fs cl hpt' hfs))
    fun iota hiota => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QK.hs2_add _ _)) fun v0 hv0 => ?_
  have hv0' : ev2 M v0 = cl.value + iotaSD8 κ step cl := by rw [hv0, hv, hiota]
  refine hsA_bind (hsA_of_hs (Lvm6.QK.hs_and (Lvm6.QK.eqRounds6_runs (c := c) Lvm.E2V.gC3 (by norm_num) q v0 claim.point)
    (Lvm6.QK.hs_eqRounds6_len _ _ _))) fun vp ⟨hvp, hvpl⟩ => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QK.hs_and (Lvm6.QK.sc4_runs (c := c) Lvm.E2V.gC3 (by norm_num) 11 (lCD8 κ q) vp.1)
    (Lvm6.QK.hs_sc4_len _ _ _))) fun lc ⟨hlc, hlcl⟩ => ?_
  refine hsA_bind (hsA_of_hs (hdot lc.1 hlcl)) fun dot hdt => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QK.hs2_one _)) fun t1' ht1' =>
    hsA_bind (hsA_of_hs (Lvm6.QK.hs2_mul _ _ _)) fun m hm =>
    hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e2 he2 =>
    hsA_bind (hsA_g2Assert e2 gate hg) fun _ hE2 =>
    hsA_bind (hsA_of_hs (Lvm6.QK.hs2_mul _ _ _)) fun tt htt =>
    hsA_bind (hsA_of_hs (Lvm6.QK.hs2_mul _ _ _)) fun v' hv' => hsA_pure ?_
  have hB : dotF ((eqKernelF (lc.1.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (ev2 M (ld2 (lDD8 κ q)) + (1 + ev2 M (ld2 (lDD8 κ q + 2))) * ev2 M (ld2 (lDD8 κ q + 4))) = ev2 M lc.2 := by
    have h0 : dot.val M * m.val M = lc.2.val M := by
      rw [he2] at hE2
      linear_combination hE2 - lc.2.val M * CharTwo.two_eq_zero (R := FE2)
    have h1 : ev2 M dot * ev2 M m = ev2 M lc.2 := by simp only [ev2, ← FE2.fe2_mul_eq, h0]
    rw [← h1, hdt, hm, ht1']
    ring
  rw [hpt, hpt', hv0'] at hvp
  refine Lvm6.QK.runs_mono (runs_layer6D8 M κ step q cl _ _ hvp _ _ hlc hB) fun cl' hcl' => ?_
  subst hcl'
  refine ⟨⟨?_, rfl, rfl, rfl⟩, by show vp.2.length = κ + 2; rw [hvpl, hpt], lc.1, _, rfl, hlcl⟩
  show ev2 M v' = ev2 M (ld2 (lDD8 κ q)) + ev2 M (ld2 (lED8 κ q + 1)) *
    (ev2 M (ld2 (lDD8 κ q + 2)) + ev2 M (ld2 (lED8 κ q + 1)) * ev2 M (ld2 (lDD8 κ q + 4)))
  rw [hv', htt]
  ring

private theorem layer6MultiD8G_har' {c : Ctx} {M : Mem} (κ step : ℕ) (hstep : step < 8) (q : ℕ)
    (claim : Lvm6.QK.ClaimC) (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ + 2)
    (cl : Lvm.E2V.KClaim E2) (hrep : Lvm6.QK.ClaimRep M claim cl) :
    HsA c M (layer6MultiD8G κ step q claim gate) fun o =>
      Runs M (layItems (layerItemsD8 κ) q) (layer6D8 κ step cl)
        (fun cl' => Lvm6.QK.ClaimRep M o cl' ∧ o.point.length = κ + 2 ∧ Lvm6.QK.LtS o.w) := by
  unfold layer6MultiD8G
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone => ?_
  rw [hz, add_zero] at hone
  have hw := hrep.2.2.2
  cases hcw : claim.w with
  | first rl =>
    simp only [hcw, Lvm6.QK.wOf] at hw
    simp only [layWMultiD8]
    refine hsA_bind (hsA_of_hs (Lvm6.QK.hs_tab hz hone rl)) fun B hB =>
      hsA_bind (hsA_of_hs (Lvm6.QK.hs_firstIotaG hz B _ hB)) fun fs hfs => ?_
    refine layBodyMultiD8_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp =>
      hs_mono (Lvm6.QK.hs_firstDotG hz hone B _ hB lp hlp) fun d hd => ?_
    · rw [hfs, ← hw, Lvm6.QK.firstW_eq]
    · rw [hd, ← hw, Lvm6.QK.firstW_eq]
  | lt pos β =>
    simp only [hcw, Lvm6.QK.wOf] at hw
    simp only [layWMultiD8]
    split_ifs with hl
    · have hW : cl.weights = Lvm.E2V.linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG ((pos.map (ev2 M)).take 6))
          (Lvm6.QK.laneWB (pos.map (ev2 M)) (ev2 M β))) := by
        rw [← hw, Lvm6.QK.batchW_eq (p := pos.map (ev2 M)) (by simp [hl])]
      refine hsA_bind (hsA_of_hs (Lvm6.QK.hs_tab hz hone _)) fun eL heL =>
        hsA_bind (hsA_of_hs (Lvm6.QK.hs_laneWG hz β pos eL heL)) fun B hB =>
        hsA_bind (hsA_of_hs (Lvm6.QK.hs_tab hz hone _)) fun A hA =>
        hsA_bind (hsA_of_hs (Lvm6.QK.hs_ltIotaG hz B _ hB A _ hA)) fun fs hfs => ?_
      refine layBodyMultiD8_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp =>
        hs_mono (Lvm6.QK.hs_ltDotG hz hone B _ hB (pos.take 6) (by simp [hl]) lp hlp) fun d hd => ?_
      · rw [hfs, hW, List.map_take]
      · rw [hd, hW, List.map_take]
    · exact Lvm6.QK.hsA_failG hone hg

private theorem laysMultiD8G_runs {c : Ctx} {M : Mem} (κ : ℕ) :
    ∀ (steps : List ℕ) (q : ℕ) (claim : Lvm6.QK.ClaimC) (gate : Cell),
      (∀ s ∈ steps, s < 8) → gate.val M = 1 → claim.point.length = κ + 2 →
      ∀ cl : Lvm.E2V.KClaim E2, Lvm6.QK.ClaimRep M claim cl →
        HsA c M (laysMultiD8G κ steps q claim gate) fun o =>
          Runs M (layItems (Lvm6.rep steps.length (layerItemsD8 κ)) q) (layers6D8 κ steps cl)
            (fun cl' => Lvm6.QK.ClaimRep M o cl' ∧ o.point.length = κ + 2 ∧
              (Lvm6.QK.LtS claim.w ∨ steps ≠ [] → Lvm6.QK.LtS o.w))
  | [], _, _, _, _, _, hpt, _, hrep =>
    hsA_pure (Lvm6.QK.runs_pure ⟨hrep, hpt, fun h => h.elim id fun h' => absurd rfl h'⟩)
  | step :: steps, q, claim, gate, hs, hg, hpt, cl, hrep => by
    simp only [laysMultiD8G]
    refine hsA_bind (layer6MultiD8G_har' κ step (hs step (by simp)) q claim gate hg hpt cl hrep) fun o ho => ?_
    have hrest : HsA c M (laysMultiD8G κ steps (layEnd (layerItemsD8 κ) q) o gate) fun o2 =>
        ∀ cl', (Lvm6.QK.ClaimRep M o cl' ∧ o.point.length = κ + 2 ∧ Lvm6.QK.LtS o.w) →
          Runs M (layItems (Lvm6.rep steps.length (layerItemsD8 κ)) (layEnd (layerItemsD8 κ) q))
            (layers6D8 κ steps cl')
            (fun cl'' => Lvm6.QK.ClaimRep M o2 cl'' ∧ o2.point.length = κ + 2 ∧
              (Lvm6.QK.LtS claim.w ∨ step :: steps ≠ [] → Lvm6.QK.LtS o2.w)) := by
      intro p hh ha cl' ⟨h1, h2, h3⟩
      exact Lvm6.QK.runs_mono (laysMultiD8G_runs κ steps _ o gate (fun s hs' => hs s (List.mem_cons_of_mem _ hs'))
        hg h2 cl' h1 p hh ha) fun _ ⟨r1, r2, r3⟩ => ⟨r1, r2, fun _ => r3 (Or.inl h3)⟩
    refine hsA_mono hrest fun o2 h2 => ?_
    rw [List.length_cons, Lvm6.QK.rep_succ, layItems_append]
    simp only [layers6D8]
    exact Lvm6.QK.runs_bind ho fun cl' hcl' => h2 cl' hcl'

private theorem spMidMultiD8_har {c : Ctx} {M : Mem} (q : ℕ) (cst : C2) (rseg lanes : List C2)
    (rsegV rlane : List E2) (hrs : rsegV.length = 2) (hrseg : rseg.map (ev2 M) = rsegV)
    (hrl : rlane.length = 5) (hlan : lanes.map (ev2 M) = eqKernelF rlane)
    (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (spMidGMultiD8 q cst rseg lanes gate) fun o =>
      Runs M (layItems midItemsD8 q) (midProgD8 rsegV rlane (ev2 M cst))
        (fun r => r.1 = o.1.map (ev2 M) ∧ r.2 = ev2 M o.2) := by
  unfold spMidGMultiD8
  refine hsA_bind (hsA_of_hs (Lvm6.QK.hs_and (Lvm6.QK.sc2_runs (c := c) 2 (by norm_num) 7 q cst)
    (Lvm.Q2.hs_sc2 7 q cst))) fun om hh => ?_
  obtain ⟨hom, homs, -⟩ := hh
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone =>
    hsA_bind (hsA_of_hs (hs_g2EqTab hz [one] om.1)) fun tab htab =>
    hsA_bind (hsA_of_hs (hs_g2EqTab hz [one] rseg)) fun segs hsegs => ?_
  rw [hz, add_zero] at hone
  have htab' := Lvm6.QK.eqTab_ev2 hone _ htab
  have hsegs' := Lvm6.QK.eqTab_ev2 hone _ hsegs
  rw [hrseg] at hsegs'
  have hms : Hs c M (mapB (fun m => g2Dot z ((List.range 25).map fun l =>
      (tab.getD (25 * (m + 1) + l) default, lanes.getD l default))) (List.range 2))
      (fun ms => ms.map (ev2 M) = (List.range 2).map fun m =>
        ∑ l ∈ Finset.range 25, ev2 M (tab.getD (25 * (m + 1) + l) default) * ev2 M (lanes.getD l default)) :=
    Lvm6.QK.hsM_mapB _ _ _ fun m _ => hs_mono (hs_g2Dot z _) fun r hr => by
      rw [ev2, hr, hz, zero_add, Lvm6.QK.ev2_sum, List.map_map, List.map_map, ← Lvm6.QK.lsum_range']
      congr 1
      exact List.map_congr_left fun l _ => by simp [ev2, FE2.fe2_mul_eq]
  refine hsA_bind (hsA_of_hs hms) fun ms hms' =>
    hsA_bind (hsA_of_hs (hs_g2Dot _ _)) fun w hw =>
    hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he =>
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE => hsA_pure ?_
  have hchk : ev2 M w * ev2 M (ld2 (q + 98)) = ev2 M om.2 := by
    have h0 : w.val M * (ld2 (q + 98)).val M = om.2.val M := by
      rw [he] at hE
      linear_combination hE - om.2.val M * CharTwo.two_eq_zero (R := FE2)
    simp only [ev2, ← FE2.fe2_mul_eq, h0]
  have hlen : (om.1.map (ev2 M)).length = 7 := by
    rw [homs, List.map_map, List.length_map, Lvm.Q2.sc2Ans_length]
  have hw' : ev2 M w = midWtD8 rsegV rlane (om.1.map (ev2 M)) := by
    rw [ev2, hw, hz, zero_add, Lvm6.QK.ev2_sum, List.map_map, List.map_map, Lvm6.QK.lsum_range', midWtD8]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < 2 := Finset.mem_range.mp hm
    have h1 : ev2 M (segs.getD m default) = eqAtF rsegV m := by
      rw [Lvm6.QK.ev2_getD hsegs' (by rw [eqKernelF_length, hrs]; norm_num; omega), eqKernelF_getD]
      simp only [hrs, show m < 2 ^ 2 by omega, ↓reduceIte]
    have h2 : ev2 M (ms.getD m default) =
        ∑ l ∈ Finset.range 25, eqAtF (om.1.map (ev2 M)) (25 * (m + 1) + l) * eqAtF rlane l := by
      rw [Lvm6.QK.ev2_getD hms' (by simp [hm']), List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hm']
      simp only [Option.map_some, Option.getD_some]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l < 25 := Finset.mem_range.mp hl
      rw [Lvm6.QK.ev2_getD htab' (by rw [eqKernelF_length, hlen]; norm_num; omega),
        Lvm6.QK.ev2_getD hlan (by rw [eqKernelF_length, hrl]; norm_num; omega),
        eqKernelF_getD, eqKernelF_getD]
      simp only [hlen, hrl, show 25 * (m + 1) + l < 2 ^ 7 by omega, show l < 2 ^ 5 by omega, ↓reduceIte]
    simp only [Function.comp_apply, FE2.fe2_mul_eq]
    exact congrArg₂ (· * ·) h1 h2
  intro hpw evs hev
  rw [show layItems midItemsD8 q = layItems (Lvm6.rep 7 (Lvm6.rnd 2 2)) q ++
      (layItems [.E 1] (q + 98) ++ []) by
    rw [midItemsD8, layItems_append, layEnd_repR2D8, List.append_nil]] at hpw hev
  refine Lvm6.QK.runs_bind hom (fun omv homv => Lvm6.QK.runs_bind (Lvm6.QK.runs_e2Read' M (q + 98)) fun cout hcout =>
    Lvm6.QK.runs_bind' (l₁ := []) (l₂ := []) rfl (Lvm6.QK.runs_require ?_) fun _ _ =>
      Lvm6.QK.runs_pure ⟨homv.1, hcout⟩) hpw evs hev
  rw [homv.1, homv.2, hcout, ← hw']
  exact hchk

private theorem spSumD8_alg (A : ℕ → E2) (B : List E2) (rseg ϱs s : List E2)
    (hr : rseg.length = 2) (hϱ : ϱs.length = 7) :
    ∑ z ∈ Finset.range 64, spWtD8 rseg (Lvm.E2V.linearTransposeF (Lvm.Q1.prodWG A B)) ϱs z * s.getD z 0 =
      ∑ m ∈ Finset.range 3, (eqKernelF rseg).getD m 0 *
        ∑ l ∈ Finset.range 25, (eqKernelF ϱs).getD (25 * m + l) 0 *
          Lvm.Q1.laneFormF B (Lvm.Q1.rotSumG (Lvm6.QK.En.uS s) A) l := by
  have hz : ∀ z, spWtD8 rseg (Lvm.E2V.linearTransposeF (Lvm.Q1.prodWG A B)) ϱs z * s.getD z 0 =
      ∑ m ∈ Finset.range 3, ∑ l ∈ Finset.range 25, (eqKernelF rseg).getD m 0 *
        ((eqKernelF ϱs).getD (25 * m + l) 0 *
          (Lvm6.QK.En.uS s z * (Lvm.E2V.linearTransposeF (Lvm.Q1.prodWG A B)).getD (64 * l + z) 0)) := by
    intro z
    rw [spWtD8, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [Lvm6.QK.En.eqAt_kernelN hr (show m < 2 ^ 2 by omega),
      Lvm6.QK.En.eqAt_kernelN hϱ (show 25 * m + l < 2 ^ 7 by omega), Lvm6.QK.En.uS]
    ring
  rw [Finset.sum_congr rfl fun z _ => hz z, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  rw [← Finset.mul_sum, ← Finset.mul_sum, Lvm6.QK.En.ld A B (Lvm6.QK.En.uS s) hl']

private theorem hs_spTotMultiD8G {c : Ctx} {M : Mem} {z one : C2}
    (hz0 : z.val M = 0) (hone : one.val M = 1) (ta bc sl : List C2)
    (a B : List E2) (hta : ta.map (ev2 M) = eqKernelF a) (hbc : bc.map (ev2 M) = B)
    (rseg ϱ : List C2) (hr : rseg.length = 2) (hϱ : ϱ.length = 7) :
    Hs c M (spTotMultiD8G z one ta bc sl rseg ϱ) fun r => ev2 M r =
      ∑ x ∈ Finset.range 64, spWtD8 (rseg.map (ev2 M))
        (Lvm.E2V.linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG a) B))
        (ϱ.map (ev2 M)) x * (sl.map (ev2 M)).getD x 0 := by
  have hz := Lvm6.QK.En.ev2_of_zero hz0
  have hA : ∀ k, ev2 M (ta.getD k z) = Lvm.Q1.eqAtG a k := fun k => by rw [Lvm6.QK.En.ev2_getDz hz, hta]; rfl
  have hr' : (rseg.map (ev2 M)).length = 2 := by simp [hr]
  have hϱs : (ϱ.map (ev2 M)).length = 7 := by simp [hϱ]
  unfold spTotMultiD8G
  refine hs_bind (Lvm6.QK.En.hs_rotTabsG hz sl ta _ hA) fun R hR => ?_
  obtain ⟨-, -, h3⟩ := hR
  have hRs : ∀ k, ev2 M (R.2.2.getD (k % 64) z) =
      Lvm.Q1.rotSumG (Lvm6.QK.En.uS (sl.map (ev2 M))) (Lvm.Q1.eqAtG a) k := fun k => by
    rw [Lvm6.QK.En.ev2_getDz hz, h3, Lvm6.QK.En.getD_range_map _ _ (Nat.mod_lt k (by norm_num : (64 : ℕ) > 0)),
      Lvm6.QK.En.rotSum_mod']
  refine hs_bind (Lvm6.QK.En.hsE_eqTab hz0 hone _) fun te hte => ?_
  refine hs_bind (Lvm6.QK.En.hsE_eqTab hz0 hone _) fun segs hsegs => ?_
  set rsFn : ℕ → E2 := Lvm.Q1.rotSumG (Lvm6.QK.En.uS (sl.map (ev2 M))) (Lvm.Q1.eqAtG a)
  refine hs_bind (Lvm6.QK.En.hsE_mapB (Lvm6.QK.laneFormG z bc (fun k => R.2.2.getD (k % 64) z))
      (Lvm.Q1.laneFormF B rsFn) (List.range 25) fun l _ =>
      hs_mono (Lvm6.QK.hs_laneFormG hz0 bc B hbc (fun k => R.2.2.getD (k % 64) z) l)
        fun r hr => by rw [hr]; congr 1; funext k; exact hRs k) fun LS hLS => ?_
  refine hs_bind (Lvm6.QK.En.hsE_mapB _ (fun m => ∑ l ∈ Finset.range 25,
      (eqKernelF (ϱ.map (ev2 M))).getD (25 * m + l) 0 * Lvm.Q1.laneFormF B rsFn l) _ fun m _ =>
      hs_mono (Lvm6.QK.En.hsE_dot _ _) fun r hr' => by
        rw [hr', hz, zero_add, Lvm6.QK.En.ev2_dot_range]
        exact Finset.sum_congr rfl fun l hl => by
          rw [Lvm6.QK.En.ev2_getDz hz, Lvm6.QK.En.ev2_getDz hz, hte, hLS,
            Lvm6.QK.En.getD_range_map _ _ (Finset.mem_range.mp hl)])
    fun Sm hSm => hs_mono (Lvm6.QK.En.hsE_dot _ _) fun r hr'' => ?_
  rw [hr'', hz, zero_add, Lvm6.QK.En.ev2_dot_range, spSumD8_alg _ _ _ _ _ hr' hϱs]
  exact Finset.sum_congr rfl fun m hm => by
    rw [Lvm6.QK.En.ev2_getDz hz, Lvm6.QK.En.ev2_getDz hz, hsegs, hSm,
      Lvm6.QK.En.getD_range_map _ _ (Finset.mem_range.mp hm)]

private theorem spEndMultiD8_har {c : Ctx} {M : Mem} (h q : ℕ) (claim : Lvm6.QK.ClaimC) (gate : Cell)
    (hg : gate.val M = 1) (hpt : claim.point.length = h + 2) (hex : Lvm6.QK.LtS claim.w)
    (cl : Lvm.E2V.KClaim E2) (hrep : Lvm6.QK.ClaimRep M claim cl) :
    HsA c M (spEndMultiD8G h q claim gate) fun o =>
      Runs M (layItems spEndItemsD8 q) (spongeEnd6D8 h cl)
        (fun en => o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  obtain ⟨pos, β, hw, hpl⟩ := hex
  obtain ⟨hv, -, hpoint, hwts⟩ := hrep
  rw [hw, Lvm6.QK.wOf, Lvm6.QK.batchW_eq (by rw [List.length_map, hpl])] at hwts
  have hrseg : (claim.point.drop h).length = 2 := by simp [hpt]
  unfold spEndMultiD8G
  rw [hw]
  dsimp only
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 => ?_
  have hz := Lvm6.QK.En.ev2_of_zero hz0
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone => ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (Lvm6.QK.En.hs_wDataG hz0 hone pos β)) fun wd hwd => ?_
  obtain ⟨hta, hbc⟩ := hwd
  refine hsA_bind (hsA_of_hs (Lvm6.QK.hs_and (Lvm6.QK.sc2_runs (c := c) 2 (by norm_num) 7 q claim.value)
    (Lvm.Q2.hs_sc2 7 q claim.value))) fun lv hlv => ?_
  obtain ⟨hom, homs, -⟩ := hlv
  have hlen : lv.1.length = 7 := by rw [homs, List.length_map, Lvm.Q2.sc2Ans_length]
  refine hsA_bind (hsA_of_hs (hs_spTotMultiD8G hz0 hone wd.1 wd.2 (Lvm6.QK.En.slC 7 q) _ _ hta hbc _ lv.1
      hrseg hlen)) fun tot htot => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e he =>
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE => hsA_pure ?_
  have hchk := Lvm6.QK.En.chk_of_add_assert he hE
  rw [htot, List.map_drop, hpoint, hwts, Lvm6.QK.En.slC_ev2] at hchk
  intro hpw evs hev
  rw [show layItems spEndItemsD8 q = layItems (Lvm6.rep 7 (Lvm6.rnd 2 2)) q ++
      (layItems [.E 64] (q + 14 * 7) ++ []) by
    rw [spEndItemsD8, layItems_append, layEnd_repR2D8, List.append_nil]] at hpw hev
  rw [hv] at hom
  refine Lvm6.QK.runs_bind hom (fun lvv hlvv => Lvm6.QK.runs_bind (Lvm6.QK.runs_e2Reads' M 64 (q + 14 * 7)) fun s hs =>
    Lvm6.QK.runs_bind' (l₁ := []) (l₂ := []) rfl (Lvm6.QK.runs_require ?_) fun _ _ =>
      Lvm6.QK.runs_pure ⟨?_, ?_, ?_⟩) hpw evs hev
  · rw [hlvv.1, hlvv.2, hs]
    exact hchk
  · exact hlvv.1.symm
  · simp only [List.map_append, List.map_take, hpoint, hlvv.1]
  · exact (Lvm6.QK.En.slC_ev2 7 q).trans hs.symm

/-- **Full `S = 3, D = 8` multi-segment sponge caller HAR (`spG6MultiD8_har`)**:
`spG6MultiD8 h a gate` re-executes `spCaller6D8 h` on `layItems (spItemsD8 h) a`! -/
theorem spG6MultiD8_har {c : Ctx} {M : Mem} (h a : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (spG6MultiD8 h a gate) fun o =>
      Runs M (layItems (spItemsD8 h) a) (spCaller6D8 h) (Lvm6.QK.SpRep M o) := by
  have hsplit : spItemsD8 h = spHeadItemsD8 h ++ (Lvm6.rep 8 (layerItemsD8 h) ++ (midItemsD8 ++ spEndItemsD8)) := by
    simp only [spItemsD8, List.append_assoc]
  rw [hsplit, layItems_append, layItems_append, layItems_append, spCaller6D8_head]
  unfold spG6MultiD8
  refine hsA_bind (hsA_of_hs (spHeadMultiD8_runs (c := c) (M := M) h a)) fun hd hhd => ?_
  refine hsA_mono (Lvm6.QK.hsA_forall (R := fun x => SpHeadRepD8 M hd x ∧ x = spHeadValsD8 M h a) fun x hx => ?_)
    fun o hp => Lvm6.QK.runs_bind (Lvm6.QK.runs_and hhd (runs_spHeadD8 M h a)) hp
  obtain ⟨⟨hr, hv, hsl, hcst, hlan, hmu, hval⟩, hxx⟩ := hx
  have hsl7 : x.2.2.1.length = 7 := by rw [hxx]; simp [spHeadValsD8, draws]
  have hrl : x.1.length = h := by rw [hxx]; simp [spHeadValsD8, Lvm6.QK.gdraws]
  have hrep0 : Lvm6.QK.ClaimRep M (claim0MultiD8 hd.value hd.mu hd.r hd.sl)
      (firstClaimD8 x.1 (x.2.2.1.take 2) (x.2.2.1.drop 2) x.2.1 x.2.2.2) := by
    refine ⟨hval, hmu, ?_, ?_⟩
    · simp [claim0MultiD8, firstClaimD8, List.map_take, hr, hsl]
    · simp [claim0MultiD8, Lvm6.QK.wOf, firstClaimD8, hsl]
  have hpt0 : (claim0MultiD8 hd.value hd.mu hd.r hd.sl).point.length = h + 2 := by
    have h1 := congrArg List.length hr
    have h2 := congrArg List.length hsl
    simp only [List.length_map] at h1 h2
    simp only [claim0MultiD8, List.length_append, List.length_take]
    omega
  unfold spRestD8
  have h8 : HsA c M (laysMultiD8G h (List.range 8) (layEnd (spHeadItemsD8 h) a)
      (claim0MultiD8 hd.value hd.mu hd.r hd.sl) gate) fun o =>
      Runs M (layItems (Lvm6.rep 8 (layerItemsD8 h)) (layEnd (spHeadItemsD8 h) a))
        (layers6D8 h (List.range 8) (firstClaimD8 x.1 (x.2.2.1.take 2) (x.2.2.1.drop 2) x.2.1 x.2.2.2))
        (fun cl' => Lvm6.QK.ClaimRep M o cl' ∧ o.point.length = h + 2 ∧ Lvm6.QK.LtS o.w) :=
    hsA_mono (laysMultiD8G_runs h (List.range 8) _ _ gate (fun _ hs => List.mem_range.mp hs) hg hpt0 _ hrep0)
      fun _ h' => Lvm6.QK.runs_mono h' fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3 (Or.inr (by simp))⟩
  refine hsA_bind h8 fun cl hcl => ?_
  have hmid := spMidMultiD8_har (c := c) (M := M)
    (layEnd (Lvm6.rep 8 (layerItemsD8 h)) (layEnd (spHeadItemsD8 h) a))
    hd.cst (hd.sl.take 2) hd.lanes (x.2.2.1.take 2) (x.2.2.1.drop 2)
    (by simp [hsl7]) (by rw [List.map_take, hsl]) (by simp [hsl7]) hlan gate hg
  rw [hcst] at hmid
  refine hsA_bind hmid fun om hom => ?_
  refine hsA_bind (Lvm6.QK.hsA_forall (R := fun cl' => Lvm6.QK.ClaimRep M cl cl' ∧ cl.point.length = h + 2 ∧ Lvm6.QK.LtS cl.w)
    fun cl' hc => spEndMultiD8_har h _ cl gate hg hc.2.1 hc.2.2 cl' hc.1) fun en hen => hsA_pure ?_
  refine Lvm6.QK.runs_bind hcl fun cl' hcl' => Lvm6.QK.runs_bind hom fun r hr' =>
    Lvm6.QK.runs_bind' (List.append_nil _).symm (hen cl' hcl') fun e he => Lvm6.QK.runs_pure ?_
  exact ⟨hr, hv, hr'.1.symm, hr'.2.symm, he.2.1, he.2.2⟩

/-! ### 4c.3. 2-Half `ksLinkG6_2` HAR (`ksLinkG6_2_har`) -/

private def linkItems2 (hk : ℕ) : List Lvm6.Item :=
  Lvm6.rep (hk + 5) [.G 1] ++ Lvm6.rep hk (Lvm6.rnd 2 2) ++ [.E 6]

private def Link2Rep (M : Mem) (o : Lvm6.QK.LinkOutC) (out : Link2Out) : Prop :=
  o.kchal.map (ev2 M) = out.kchal ∧ o.shift.map (ev2 M) = out.shift ∧
    ev2 M o.final = out.val ∧ o.vals.map (ev2 M) = out.vals

private theorem preSumF_interval {F : Type} [Field F] [CharP F 2]
    (rho rho' : List F) (a n : ℕ) :
    (∑ i ∈ Finset.range n, eqAtF rho (a + 1 + i) * eqAtF rho' (a + 1 + i - 1)) =
      Lvm.Q2.preSumF rho rho' (a + n) + Lvm.Q2.preSumF rho rho' a := by
  have h1 : Lvm.Q2.preSumF rho rho' (a + n) = Lvm.Q2.preSumF rho rho' a +
      ∑ i ∈ Finset.range n, eqAtF rho (a + 1 + i) * eqAtF rho' (a + 1 + i - 1) := by
    unfold Lvm.Q2.preSumF
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [show a + 1 + k - 1 = a + k by omega, show a + k + 1 = a + 1 + k by omega]; ring
  rw [h1]
  linear_combination (-Lvm.Q2.preSumF rho rho' a) * CharTwo.two_eq_zero (R := F)

private theorem contShiftF_inner4 {F : Type} [Field F] [CharP F 2]
    (isB2 : Bool) (rho rho' : List F) :
    Lvm.E2V.contShiftF (contRowsInner4 isB2) rho rho' =
      Lvm.Q2.preSumF rho rho' (B0Of isB2 - 1) +
      Lvm.Q2.preSumF rho rho' 2026 + Lvm.Q2.preSumF rho rho' 1995 +
      Lvm.Q2.preSumF rho rho' 3637 + Lvm.Q2.preSumF rho rho' 2048 +
      Lvm.Q2.preSumF rho rho' 4074 + Lvm.Q2.preSumF rho rho' 4043 := by
  unfold Lvm.E2V.contShiftF contRowsInner4
  rw [sumF_eq_sum]
  simp only [List.map_append, List.sum_append, List.map_map, Lvm.Q2.lsum_range, Function.comp_apply]
  have h0 : ∑ i ∈ Finset.range (B0Of isB2 - 1), eqAtF rho (i + 1) * eqAtF rho' (i + 1 - 1) =
      Lvm.Q2.preSumF rho rho' (B0Of isB2 - 1) := by
    unfold Lvm.Q2.preSumF
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.add_sub_cancel]; ring
  have h1 := preSumF_interval rho rho' 1995 31
  have h2 := preSumF_interval rho rho' 2048 1589
  have h3 := preSumF_interval rho rho' 4043 31
  rw [h0, h1, h2, h3]
  ring

/-- **`ksLinkG6_2` HAR (`ksLinkG6_2_har`)**: under `ev2 M isB2C = if isB2 then 1 else 0`,
`ksLinkG6_2 nBlkLeaf4_t8 nBlkPure4_t7 a isB2C gate` re-executes `ksLinkProg2 isB2`! -/
theorem ksLinkG6_2_har {c : Ctx} {M : Mem} (isB2 : Bool) (a : ℕ) (isB2C : C2) (gate : Cell)
    (hg : gate.val M = 1) (hisB2 : ev2 M isB2C = if isB2 then 1 else 0) :
    HsA c M (ksLinkG6_2 nBlkLeaf4_t8 nBlkPure4_t7 a isB2C gate) fun o =>
      Runs M (layItems (linkItems2 12) a) (ksLinkProg2 isB2) (Link2Rep M o) := by
  unfold ksLinkG6_2
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => hsA_bind (hsA_of_hs (hs_g2One z)) fun one ho => ?_
  rw [hz, add_zero] at ho
  have hz2 : ev2 M z = 0 := by simp [ev2, hz]
  have ho2 : ev2 M one = 1 := by simp [ev2, ho]
  refine hsA_bind (hsA_of_hs (Lvm6.QK.hs_and' (Lvm6.QK.sc2_runs (c := c) Lvm.E2V.gC2 (by norm_num) 12 (Lvm.Q2.ksLinkQ1 12 (a + 1)) z)
    (Lvm.Q2.hs_sc2 12 (Lvm.Q2.ksLinkQ1 12 (a + 1)) z))) fun sh hsh => ?_
  obtain ⟨hrun, hs1, hs2⟩ := hsh
  have hlr : ((((List.range 17).map fun i => ld2 (a + 1 + 10 * i)).take 12).map (C2.val M)).length = 12 := by simp
  have hl' : (sh.1.map (C2.val M)).length = 12 := by rw [hs1, List.length_map, List.length_map, Lvm.Q2.sc2Ans_length]
  have h1590 : nBlkLeaf4_t8 = 1590 := plans4_static_facts.2.2.2.2.2.2.2.2.2.2.1
  have h1163 : nBlkPure4_t7 = 1163 := plans4_static_facts.2.2.2.2.2.2.2.2.2.2.2
  have hB1 : nBlkLeaf4_t8 - 1 < 2 ^ 12 := by rw [h1590]; norm_num
  have hB2 : nBlkPure4_t7 - 1 < 2 ^ 12 := by rw [h1163]; norm_num
  refine hsA_bind (hsA_of_hs (Lvm.Q2.hs_g2PreRec hz ho _ _ (nBlkLeaf4_t8 - 1))) fun pB1 hpB1 => ?_
  refine hsA_bind (hsA_of_hs (Lvm.Q2.hs_g2PreRec hz ho _ _ (nBlkPure4_t7 - 1))) fun pB2 hpB2 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun dB hdB => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun pB0 hpB0 => ?_
  refine hsA_bind (hsA_of_hs (Lvm.Q2.hs_g2PreRec hz ho _ _ 2026)) fun pK1e hpK1e => ?_
  refine hsA_bind (hsA_of_hs (Lvm.Q2.hs_g2PreRec hz ho _ _ 1995)) fun pK1s hpK1s => ?_
  refine hsA_bind (hsA_of_hs (Lvm.Q2.hs_g2PreRec hz ho _ _ 3637)) fun pH1e hpH1e => ?_
  refine hsA_bind (hsA_of_hs (Lvm.Q2.hs_g2PreRec hz ho _ _ 2048)) fun pH1s hpH1s => ?_
  refine hsA_bind (hsA_of_hs (Lvm.Q2.hs_g2PreRec hz ho _ _ 4074)) fun pK2e hpK2e => ?_
  refine hsA_bind (hsA_of_hs (Lvm.Q2.hs_g2PreRec hz ho _ _ 4043)) fun pK2s hpK2s => ?_
  rw [Lvm.Q2.preCFF_eq _ _ _ (by rw [hlr, hl']) (by rw [hlr]; exact hB1)] at hpB1
  rw [Lvm.Q2.preCFF_eq _ _ _ (by rw [hlr, hl']) (by rw [hlr]; exact hB2)] at hpB2
  rw [Lvm.Q2.preCFF_eq _ _ _ (by rw [hlr, hl']) (by rw [hlr]; norm_num)] at hpK1e hpK1s hpH1e hpH1s hpK2e hpK2s
  simp only [Prod.mk.injEq] at hpB1 hpB2 hpK1e hpK1s hpH1e hpH1s hpK2e hpK2s
  refine hsA_bind (hsA_of_hs (hs_g2Sum z _)) fun cs hcs => ?_
  refine hsA_bind (hsA_of_hs (Lvm.Q2.hs_g2EqEval hz one _ _ (by rw [hs1, List.length_map, Lvm.Q2.sc2Ans_length]; simp))) fun ee hee => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun selX hselX => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QC.hs_eqAtG hz ho2 _ 0)) fun selLo64 hselLo => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QC.hs_eqAtG hz ho2 _ 15)) fun sel60 hsel60 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun xMid hxMid => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun xNet hxNet => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun im him => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun inner hinner => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t1 ht1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun rhs hrhs => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e he => ?_
  refine hsA_bind (hsA_g2Assert e gate hg) fun _ hE => hsA_pure ?_
  set rho := ((List.range 17).map fun i => ld2 (a + 1 + 10 * i)).take 12 with hrho
  set vals := (List.range 6).map fun k => ld2 (Lvm.Q2.ksLinkQV 12 (a + 1) + 2 * k) with hvals
  have hpreE : ∀ {x : C2} {n : ℕ}, x.val M = Lvm.Q2.preSumF (rho.map (C2.val M)) (sh.1.map (C2.val M)) n →
      ev2 M x = Lvm.Q2.preSumF (rho.map (ev2 M)) (sh.1.map (ev2 M)) n := by
    intro x n hx
    have h := congrArg FE2.toE2 hx
    rw [show FE2.toE2 (x.val M) = ev2 M x from rfl] at h
    rw [h]; unfold Lvm.Q2.preSumF
    change Lvm6.QD.toE2Hom (∑ _ ∈ _, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Lvm6.QD.toE2Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_mul,
      Lvm6.QK.toE2_eqAtF, List.map_map]; rfl
  have hpB0' : ev2 M pB0 = Lvm.Q2.preSumF (rho.map (ev2 M)) (sh.1.map (ev2 M)) (B0Of isB2 - 1) := by
    have hpre1 := hpreE hpB1.1
    have hpre2 := hpreE hpB2.1
    rw [ev2_mul hpB0, ev2_add hdB, hisB2, hpre1, hpre2, h1590, h1163]
    cases isB2
    · simp [B0Of]
    · simp only [↓reduceIte, one_mul, B0Of]
      linear_combination Lvm.Q2.preSumF (rho.map (ev2 M)) (sh.1.map (ev2 M)) 1589 * CharTwo.two_eq_zero (R := E2)
  have hcs' : ev2 M cs = Lvm.E2V.contShiftF (contRowsInner4 isB2) (rho.map (ev2 M)) (sh.1.map (ev2 M)) := by
    rw [contShiftF_inner4, ← hpB0', ← hpreE hpK1e.1, ← hpreE hpK1s.1, ← hpreE hpH1e.1,
      ← hpreE hpH1s.1, ← hpreE hpK2e.1, ← hpreE hpK2s.1]
    simp only [ev2, hcs, hz, zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      FE2.toE2_add, add_zero]
    ring
  have hee' : ev2 M ee = Lvm.E2V.eqEvalF (rho.map (ev2 M)) (sh.1.map (ev2 M)) := by
    have h := congrArg FE2.toE2 hee
    rw [ho, one_mul] at h
    simp only [ev2, Lvm6.QK.toE2_eqEvalF, List.map_map] at h ⊢
    exact h
  have hfin : ev2 M sh.2 =
      Lvm.E2V.contShiftF (contRowsInner4 isB2) (rho.map (ev2 M)) (sh.1.map (ev2 M)) * ev2 M (vals.getD 0 z) +
      Lvm.E2V.eqEvalF (rho.map (ev2 M)) (sh.1.map (ev2 M)) *
        (ev2 M (vals.getD 1 z) + ev2 M (vals.getD 2 z) +
          ((sh.1.map (ev2 M)).getD 9 0 * (sh.1.map (ev2 M)).getD 10 0) *
            (ev2 M (vals.getD 3 z) +
              eqAtF (((sh.1.map (ev2 M)).drop 6).take 3) 0 * ev2 M (vals.getD 4 z) +
              eqAtF (((sh.1.map (ev2 M)).drop 2).take 7) 15 * ev2 M (vals.getD 5 z))) := by
    have hE' : ev2 M sh.2 = ev2 M rhs := Lvm6.QD.ev2_eq_of_add (he.symm.trans hE)
    rw [hE', ev2_mul hrhs, ev2_mul ht1, ev2_mul hinner, ev2_add him, ev2_mul hxNet, ev2_mul hxMid,
      ev2_mul hselX, hz2, add_zero, hcs', hee', hselLo, hsel60,
      Lvm6.QC.ev2_getD (l := sh.1) hz2, Lvm6.QC.ev2_getD (l := sh.1) hz2]
    simp only [List.map_take, List.map_drop]
    ring
  intro hpw evs hev
  have hlay : layItems (linkItems2 12) a = layItems (Lvm6.rep 17 [.G 1]) a ++
      (layItems (Lvm6.rep 12 (Lvm6.rnd 2 2)) (Lvm.Q2.ksLinkQ1 12 (a + 1)) ++
        layItems [.E 6] (Lvm.Q2.ksLinkQV 12 (a + 1))) := by
    rw [linkItems2, layItems_append, layItems_append, layEnd_append, layEnd_repGD8, layEnd_repR2D8]
    simp only [List.append_assoc, Lvm.Q2.ksLinkQ1, Lvm.Q2.ksLinkQV, Lvm.Q2.roundLanes2]
  rw [hlay] at hpw hev
  rw [hz2] at hrun
  refine Lvm6.QK.runs_bind (Lvm6.QK.runs_e2Samples M (by norm_num) 17 a) (fun kc hkc =>
    Lvm6.QK.runs_bind hrun fun ks hks =>
    Lvm6.QK.runs_bind (Lvm6.QK.runs_e2Reads' M 6 _) fun vs hvs =>
    Lvm6.QK.runs_bind' (l₁ := []) (l₂ := []) rfl (Lvm6.QK.runs_require ?_) fun _ _ =>
      Lvm6.QK.runs_pure ?_) hpw evs hev
  · rw [hkc, hks.1, hks.2, hvs]
    have hk' : (Lvm6.QK.gdraws M a 17).take 12 = rho.map (ev2 M) := by
      simp [Lvm6.QK.gdraws, hrho, List.map_take, List.map_map]; rfl
    have hvs' : ∀ k < 6, (Lvm6.QK.scal M (Lvm.Q2.ksLinkQV 12 (a + 1)) 6).getD k 0 = ev2 M (vals.getD k z) := by
      intro k hk
      simp [Lvm6.QK.scal, hvals, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rw [hk', hvs' 0 (by decide), hvs' 1 (by decide), hvs' 2 (by decide),
      hvs' 3 (by decide), hvs' 4 (by decide), hvs' 5 (by decide)]
    exact hfin
  · exact ⟨by rw [hkc]; simp [Lvm6.QK.gdraws, List.map_map], hks.1.symm, hks.2.symm,
      by rw [hvs]; simp [Lvm6.QK.scal, hvals, List.map_map]⟩

/-! ### 4c.4. 2-Child Typed Phase `ty6_2` & `pure4E` HARs (`zero6_2`, `wire6_2`, `qacc6_both`, `ty6_2`, `pure4E`) -/

private def zeroItems2 : List Lvm6.Item :=
  Lvm6.rep 21 [.G 1] ++ Lvm6.rep 21 (Lvm6.rnd 2 2) ++ [.E 3]

private def wireItems2 : List Lvm6.Item :=
  [.G 2] ++ Lvm6.rep 22 (Lvm6.rnd 2 2) ++ [.E 4, .E 4, .E 4]

private def accItems2 : List Lvm6.Item :=
  Lvm6.rep 3 [.G 1] ++ [.E 45, .G 6]

private def typedItems2 : List Lvm6.Item :=
  zeroItems2 ++ wireItems2 ++ accItems2

private theorem zero6_2_har {c : Ctx} {M : Mem} (a : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (zero6_2 a gate) fun o =>
      o.rx.length = 21 ∧ o.abc.length = 3 ∧
      Runs M (layItems zeroItems2 a) zeroProgQ2_3
        (fun r => o.rx.map (ev2 M) = r.1 ∧ o.abc.map (ev2 M) = r.2) := by
  unfold zero6_2
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QK.hs_and (Lvm6.QK.eqRounds6_runs Lvm6.Ty.gZero (by norm_num) (a + 210) z _)
    (Lvm6.QK.hs_eqRounds6_len _ _ _))) fun rf ⟨hrf, hrfl⟩ => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun ab hab => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun d hd => ?_
  refine hsA_bind (hsA_g2Assert d gate hg) fun _ h0 => hsA_pure ?_
  have hlen : ((List.range 21).map fun i => ld2 (a + 1 + 10 * i)).length = 21 := by simp
  rw [Lvm6.QD.ev2_of_zero hz, hlen] at hrf
  refine ⟨by rw [hrfl, hlen], rfl, ?_⟩
  have hfin : ev2 M rf.1 = ev2 M (ld2 (a + 504)) * ev2 M (ld2 (a + 504 + 2)) + ev2 M (ld2 (a + 504 + 4)) := by
    rw [Lvm6.QD.ev2_eq_of_add (hd.symm.trans h0), ev2_mul hab]
  have hlay : layItems zeroItems2 a = layItems (Lvm6.rep 21 [.G 1]) a ++
      (layItems (Lvm6.rep 21 (Lvm6.rnd 2 2)) (a + 210) ++ layItems [.E 3] (a + 504)) := by
    rw [zeroItems2, layItems_append, layItems_append, layEnd_append, layEnd_repGD8, layEnd_repR2D8,
      List.append_assoc]
  unfold zeroProgQ2_3
  refine Lvm6.QK.runs_bind' hlay (Lvm6.QK.runs_e2Samples M (by norm_num) 21 a) fun τ hτ => ?_
  subst hτ
  rw [Lvm6.KPack.sumcheckE2_eq_packRoundsN, bind_assoc]
  have htau : Lvm6.QK.gdraws M a 21 = ((List.range 21).map fun i => ld2 (a + 1 + 10 * i)).map (ev2 M) := by
    rw [Lvm6.QK.gdraws, List.map_map]; rfl
  rw [htau]
  refine Lvm6.QK.runs_bind' rfl hrf fun res hres => ?_
  simp only [pure_bind]
  refine Lvm6.QK.runs_bind' (l₂ := []) rfl (Lvm6.QK.runs_e2Reads M 3 (a + 504)) fun v hv => ?_
  subst hv
  refine Lvm6.QK.runs_bind' (l₁ := []) (l₂ := []) rfl (Lvm6.QK.runs_require ?_) fun _ _ => Lvm6.QK.runs_pure ?_
  · show res.1 = _
    rw [hres.1, hfin]; rfl
  · refine ⟨hres.2.symm, ?_⟩
    simp [Lvm6.QK.scal, List.range_succ]

private theorem hs_wGEG {c : Ctx} {M : Mem} {z γ γ2 : C2}
    (hz : z.val M = 0) (hγ2 : γ2.val M = γ.val M * γ.val M + z.val M) (v : List C2) (hv : v.length = 4) :
    Hs c M (wGEG z γ γ2 v) fun r => ev2 M r = Lvm6.Ty.wGE (ev2 M γ) (v.map (ev2 M)) := by
  unfold wGEG
  refine hs_bind (hs_g2Add _ _) fun sDW hsDW =>
    hs_bind (hs_g2Mul _ _ _) fun t ht =>
    hs_mono (hs_g2Mul _ _ _) fun r hr => ?_
  have hz2 := Lvm6.QD.ev2_of_zero hz
  rw [ev2_mul hr, ev2_mul ht, ev2_add hsDW, ev2_mul hγ2, hz2, add_zero,
    Lvm6.QC.ev2_getD hz2, Lvm6.QC.ev2_getD hz2, Lvm6.QC.ev2_getD hz2, Lvm6.QC.ev2_getD hz2]
  unfold Lvm6.Ty.wGE
  ring

/-- Helper: `eqAtF (ry.take 10) j = eqAtF ((ry.drop 7).take 3) 0 * eqAtF (ry.take 7) j` for all `j < 128`. -/
private theorem eqAtF_take10_of_lt128 (ry : List E2) (hry : ry.length = 21) {j : ℕ} (hj : j < 128) :
    eqAtF (ry.take 10) j = eqAtF ((ry.drop 7).take 3) 0 * eqAtF (ry.take 7) j := by
  have h10 : ry.take 10 = ry.take 7 ++ (ry.drop 7).take 3 := by
    rw [← List.take_append_drop 7 (ry.take 10), List.take_take, Nat.min_eq_left (by decide),
      List.drop_take]
  rw [h10, eqAtF_append, List.length_take, hry, Nat.min_eq_left (by decide),
    show j / 2 ^ 7 = 0 by omega, mul_comm]

/-- Helper: sum of `eq(ry.take 10, j) * kG (pwCopy0 ... (pb + j))` collapses to the 128-entry `tab7` formula! -/
private theorem sum_pwCopy0_eq_tab7 (isB2 : Bool) (c' vk : Digest) (accWords : List FK) (pb : ℕ)
    (ry : List E2) (hry : ry.length = 21) :
    (∑ j ∈ Finset.range (2 ^ 10), eqAtF (ry.take 10) j *
        Lvm6.Mb.kG (pwCopy0 isB2 c' vk accWords pb (pb + j))) =
      eqAtF ((ry.drop 7).take 3) 0 *
        ((eqAtF (ry.take 7) 1 * 1 +
          ∑ l ∈ Finset.range 4, eqAtF (ry.take 7) (7 + l) * Lvm6.Mb.kG (digWordK c' l) +
          ∑ l ∈ Finset.range 4, eqAtF (ry.take 7) (11 + l) * Lvm6.Mb.kG (digWordK vk l)) +
          (if isB2 then ∑ j ∈ Finset.range 90, eqAtF (ry.take 7) (15 + j) * Lvm6.Mb.kG (accWords.getD j 0) else 0)) := by
  have hkG0 : Lvm6.Mb.kG 0 = 0 := rfl
  have hkG1 : Lvm6.Mb.kG 1 = 1 := rfl
  have hzero : ∀ j, 105 ≤ j → pwCopy0 isB2 c' vk accWords pb (pb + j) = 0 := fun j hj => by
    unfold pwCopy0; split_ifs <;> try omega
    rfl
  have hsplit : ∑ j ∈ Finset.range (2 ^ 10), eqAtF (ry.take 10) j * Lvm6.Mb.kG (pwCopy0 isB2 c' vk accWords pb (pb + j)) =
      ∑ j ∈ Finset.range 105, eqAtF (ry.take 10) j * Lvm6.Mb.kG (pwCopy0 isB2 c' vk accWords pb (pb + j)) := by
    rw [show (2 ^ 10 : ℕ) = 105 + 919 by decide, Finset.sum_range_add]
    suffices ∑ x ∈ Finset.range 919, eqAtF (ry.take 10) (105 + x) *
        Lvm6.Mb.kG (pwCopy0 isB2 c' vk accWords pb (pb + (105 + x))) = 0 by rw [this, add_zero]
    exact Finset.sum_eq_zero fun x _ => by rw [hzero (105 + x) (by omega), hkG0, mul_zero]
  rw [hsplit]
  have h105 : ∑ j ∈ Finset.range 105, eqAtF (ry.take 10) j * Lvm6.Mb.kG (pwCopy0 isB2 c' vk accWords pb (pb + j)) =
      eqAtF ((ry.drop 7).take 3) 0 *
        ∑ j ∈ Finset.range 105, eqAtF (ry.take 7) j * Lvm6.Mb.kG (pwCopy0 isB2 c' vk accWords pb (pb + j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eqAtF_take10_of_lt128 ry hry (by have := Finset.mem_range.mp hj; omega), mul_assoc]
  rw [h105]; apply congrArg (eqAtF ((ry.drop 7).take 3) 0 * ·)
  rw [show (105 : ℕ) = 15 + 90 by decide, Finset.sum_range_add,
    show (15 : ℕ) = 11 + 4 by decide, Finset.sum_range_add,
    show (11 : ℕ) = 7 + 4 by decide, Finset.sum_range_add]
  have h07 : ∑ j ∈ Finset.range 7, eqAtF (ry.take 7) j * Lvm6.Mb.kG (pwCopy0 isB2 c' vk accWords pb (pb + j)) =
      eqAtF (ry.take 7) 1 * 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hp : ∀ j, j < 7 → j ≠ 1 → pwCopy0 isB2 c' vk accWords pb (pb + j) = 0 := fun j hj h1 => by
      unfold pwCopy0
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hp1 : pwCopy0 isB2 c' vk accWords pb (pb + 1) = 1 := by unfold pwCopy0; simp
    rw [hp 0 (by decide) (by decide), hp1, hp 2 (by decide) (by decide), hp 3 (by decide) (by decide),
      hp 4 (by decide) (by decide), hp 5 (by decide) (by decide), hp 6 (by decide) (by decide)]
    simp [hkG0, hkG1]
  have h7 : ∑ l ∈ Finset.range 4, eqAtF (ry.take 7) (7 + l) * Lvm6.Mb.kG (pwCopy0 isB2 c' vk accWords pb (pb + (7 + l))) =
      ∑ l ∈ Finset.range 4, eqAtF (ry.take 7) (7 + l) * Lvm6.Mb.kG (digWordK c' l) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl4 := Finset.mem_range.mp hl
    have heq : pwCopy0 isB2 c' vk accWords pb (pb + (7 + l)) = digWordK c' l := by
      unfold pwCopy0
      rw [if_neg (by omega), if_pos (by omega), show pb + (7 + l) - (pb + 7) = l by omega]
    rw [heq]
  have h11 : ∑ l ∈ Finset.range 4, eqAtF (ry.take 7) (11 + l) * Lvm6.Mb.kG (pwCopy0 isB2 c' vk accWords pb (pb + (11 + l))) =
      ∑ l ∈ Finset.range 4, eqAtF (ry.take 7) (11 + l) * Lvm6.Mb.kG (digWordK vk l) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl4 := Finset.mem_range.mp hl
    have heq : pwCopy0 isB2 c' vk accWords pb (pb + (11 + l)) = digWordK vk l := by
      unfold pwCopy0
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show pb + (11 + l) - (pb + 11) = l by omega]
    rw [heq]
  have h15 : ∑ j ∈ Finset.range 90, eqAtF (ry.take 7) (15 + j) * Lvm6.Mb.kG (pwCopy0 isB2 c' vk accWords pb (pb + (15 + j))) =
      if isB2 then ∑ j ∈ Finset.range 90, eqAtF (ry.take 7) (15 + j) * Lvm6.Mb.kG (accWords.getD j 0) else 0 := by
    cases isB2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_eq_zero fun j hj => by
        have hj90 := Finset.mem_range.mp hj
        have heq : pwCopy0 false c' vk accWords pb (pb + (15 + j)) = 0 := by
          unfold pwCopy0
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by simp)]
        rw [heq, hkG0, mul_zero]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj90 := Finset.mem_range.mp hj
      have heq : pwCopy0 true c' vk accWords pb (pb + (15 + j)) = accWords.getD j 0 := by
        unfold pwCopy0
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by simp; omega),
          show pb + (15 + j) - (pb + 15) = j by omega]
      rw [heq]
  rw [h07, h7, h11, h15]

/-- Helper: sum of `eq(ry.take 10, j) * kG (pwCopy1 ... (pb + j))` collapses to the 128-entry `tab7` formula! -/
private theorem sum_pwCopy1_eq_tab7 (h vk : Digest) (pb : ℕ) (ry : List E2) (hry : ry.length = 21) :
    (∑ j ∈ Finset.range (2 ^ 10), eqAtF (ry.take 10) j *
        Lvm6.Mb.kG (pwCopy1 h vk pb (pb + j))) =
      eqAtF ((ry.drop 7).take 3) 0 *
        (eqAtF (ry.take 7) 1 * 1 +
          ∑ l ∈ Finset.range 4, eqAtF (ry.take 7) (7 + l) * Lvm6.Mb.kG (digWordK h l) +
          ∑ l ∈ Finset.range 4, eqAtF (ry.take 7) (11 + l) * Lvm6.Mb.kG (digWordK vk l)) := by
  have heq : ∀ j, pwCopy1 h vk pb (pb + j) = pwCopy0 false h vk [] pb (pb + j) := fun j => by
    unfold pwCopy1 pwCopy0; simp
  simp_rw [heq]
  simpa using sum_pwCopy0_eq_tab7 false h vk [] pb ry hry

/-- **`wire6_2` HAR (`wire6_2_har`)**: under `isB2C` matching `isB2` and child header words in `M.k`
matching `(xHdr.h, xHdr.c', xHdr.vk, accWordsOf4 xHdr)`, `wire6_2 (tiOf lyL) (tiOf lyP) isB2C tx v a gate`
re-executes `wire2Inner4Prog isB2 (virtFn4At lyL lyP isB2 xHdr) rxV (v.map (ev2 M))`! -/
theorem wire6_2_har {c : Ctx} {M : Mem} (lyL lyP : Lay) (isB2 : Bool) (xHdr : Hdr4)
    (isB2C tx : C2) (rxV : List E2) (v : List C2) (hv : v.length = 3)
    (a : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (hisB2 : ev2 M isB2C = if isB2 then 1 else 0)
    (htx : ev2 M tx = rxV.getD xVars 0)
    (hH  : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (3 + l)) = digWordK xHdr.h l)
    (hCp : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (7 + l)) = digWordK xHdr.c' l)
    (hVk : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (11 + l)) = digWordK xHdr.vk l)
    (hAcc : isB2 = true → ∀ j < 90, M.k (sbC + Lvm6.Q.hdrW (15 + j)) = (accWordsOf4 xHdr).getD j 0) :
    HsA c M (wire6_2 (Lvm6.Node.Dep.tiOf lyL) (Lvm6.Node.Dep.tiOf lyP) isB2C tx v a gate) fun o =>
      o.ry.length = 22 ∧ o.vPure.length = 4 ∧ o.vLeaf.length = 4 ∧
      Runs M (layItems wireItems2 a)
        (wire2Inner4Prog isB2 (virtFn4At lyL lyP isB2 xHdr) rxV (v.map (ev2 M)))
        (fun r => o.ry.map (ev2 M) = r.2.1.1 ∧ o.vPure.map (ev2 M) = r.2.2.1 ∧
          o.vLeaf.map (ev2 M) = r.2.2.2.1 ∧ o.rv.map (ev2 M) = r.2.2.2.2) := by
  obtain ⟨A, B, C, rfl⟩ : ∃ A B C, v = [A, B, C] := by match v, hv with | [A, B, C], _ => exact ⟨A, B, C, rfl⟩
  unfold wire6_2
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => ?_
  have hz2 : ev2 M z = 0 := Lvm6.QD.ev2_of_zero hz
  have hzr : (z.re.val M).c₀ = 0 := congrArg FE2.re hz
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 _)) fun o ho => ?_
  have ho2 : ev2 M o = 1 := by simp [ev2, ho]
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun γ2 hγ2 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun t1 ht1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun st hst => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_and (Lvm6.QK.sc2_runs (c := c) Lvm6.Ty.gWire (by norm_num) 22 (a + 10) st)
    (Lvm.Q2.hs_sc2 22 (a + 10) st))) fun rf hrf2 => ?_
  obtain ⟨hrf, hlen, -⟩ := hrf2
  have hrl : rf.1.length = 22 := by rw [hlen, List.length_map, Lvm.Q2.sc2Ans_length]
  have hryLen : (rf.1.take 21).length = 21 := by simp [hrl]
  have htyLen : ((rf.1.take 21).take 7).length = 7 := by simp [hryLen]
  set vPure := (List.range 4).map fun i => ld2 (a + 318 + 2 * i)
  set vLeaf := (List.range 4).map fun i => ld2 (a + 326 + 2 * i)
  set rv    := (List.range 4).map fun i => ld2 (a + 334 + 2 * i)
  refine hsA_bind (hsA_of_hs (hs_wGEG hz hγ2 vPure (by simp [vPure]))) fun wP hwP => ?_
  refine hsA_bind (hsA_of_hs (hs_wGEG hz hγ2 vLeaf (by simp [vLeaf]))) fun wL hwL => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun dw hdw => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun w0 hw0 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun ntx hntx => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun nty hnty => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun fac0 hfac0 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun fac1 hfac1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun wg0 hwg0 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun wg hwg => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Sum z _)) fun srv hsrv => ?_
  refine hsA_bind (hsA_of_hs (hs_g2EqTab hz [o] _)) fun tab7 htab7 => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_g2Sel hz ho _ 0)) fun eMid heMid => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Dot z _)) fun pd0Base hpd0Base => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Dot z _)) fun pd0Acc hpd0Acc => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun pd0Raw hpd0Raw => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun pd0 hpd0 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Dot z _)) fun pd1Raw hpd1Raw => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun pd1 hpd1 => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_g2Sel hz ho _ _)) fun selPubL hselPubL => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_g2Sel hz ho _ _)) fun selPubP hselPubP => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_onesSum6 hz ho _ _)) fun onesL honesL => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_onesSum6 hz ho _ _)) fun onesP honesP => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun virt0L hvirt0L => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun virt0P hvirt0P => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun dVirt0 hdVirt0 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun virt0 hvirt0 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun virt1 hvirt1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun v0w hv0w => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun virt hvirt => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun zt hzt => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun m hm => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun d hd => ?_
  refine hsA_bind (hsA_g2Assert d gate hg) fun _ h0 => hsA_pure ?_
  set ryV := (rf.1.map (ev2 M)).take 21
  set tyV := (rf.1.map (ev2 M)).getD 21 0
  have hryVLen : ryV.length = 21 := by simp [ryV, hrl]
  have htab7V : ∀ k < 128, ev2 M (tab7.getD k z) = eqAtF (ryV.take 7) k := fun k hk => by
    have hkt := Lvm6.QK.eqTab_ev2 ho _ htab7
    rw [Lvm6.QC.ev2_getD hz2, hkt, eqKernelF_getD, List.length_map, htyLen, List.map_take, List.map_take]
    simp only [show k < 2 ^ 7 by omega, ↓reduceIte]; rfl
  have hkCell : ∀ w, ev2 M (Lvm.Q2.kC2 (kc w) z.re) = Lvm6.Mb.kG (M.k w) := fun w => by
    change FE2.toE2 ⟨((kc w).val M).c₀, (z.re.val M).c₀⟩ = _
    rw [hzr]; rfl
  have hpd0BaseV : ev2 M pd0Base =
      eqAtF (ryV.take 7) 1 * 1 +
      (∑ l ∈ Finset.range 4, eqAtF (ryV.take 7) (7 + l) * Lvm6.Mb.kG (digWordK xHdr.c' l)) +
      (∑ l ∈ Finset.range 4, eqAtF (ryV.take 7) (11 + l) * Lvm6.Mb.kG (digWordK xHdr.vk l)) := by
    rw [ev2, hpd0Base, hz, zero_add, Lvm6.QK.ev2_sum]
    simp only [List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append,
      Lvm6.QK.lsum_range', Function.comp_apply, FE2.fe2_mul_eq]
    rw [show FE2.toE2 ((tab7.getD 1 z).val M) = ev2 M (tab7.getD 1 z) from rfl, htab7V 1 (by decide),
      show FE2.toE2 (o.val M) = ev2 M o from rfl, ho2]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl4 := Finset.mem_range.mp hl
      rw [show FE2.toE2 ((tab7.getD (7 + l) z).val M) = ev2 M (tab7.getD (7 + l) z) from rfl,
        htab7V (7 + l) (by omega), show FE2.toE2 _ = ev2 M (Lvm.Q2.kC2 (kc (sbC + Lvm6.Q.hdrW (7 + l))) z.re) from rfl,
        hkCell, hCp l hl4]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl4 := Finset.mem_range.mp hl
      rw [show FE2.toE2 ((tab7.getD (11 + l) z).val M) = ev2 M (tab7.getD (11 + l) z) from rfl,
        htab7V (11 + l) (by omega), show FE2.toE2 _ = ev2 M (Lvm.Q2.kC2 (kc (sbC + Lvm6.Q.hdrW (11 + l))) z.re) from rfl,
        hkCell, hVk l hl4]
  have hpd0AccV : isB2 = true → ev2 M pd0Acc =
      ∑ j ∈ Finset.range 90, eqAtF (ryV.take 7) (15 + j) * Lvm6.Mb.kG ((accWordsOf4 xHdr).getD j 0) := fun hB2 => by
    rw [ev2, hpd0Acc, hz, zero_add, Lvm6.QK.ev2_sum]
    simp only [List.map_map, Lvm6.QK.lsum_range', Function.comp_apply, FE2.fe2_mul_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj90 := Finset.mem_range.mp hj
    rw [show FE2.toE2 ((tab7.getD (15 + j) z).val M) = ev2 M (tab7.getD (15 + j) z) from rfl,
      htab7V (15 + j) (by omega), show FE2.toE2 _ = ev2 M (Lvm.Q2.kC2 (kc (sbC + Lvm6.Q.hdrW (15 + j))) z.re) from rfl,
      hkCell, hAcc hB2 j hj90]
  have hpd1RawV : ev2 M pd1Raw =
      eqAtF (ryV.take 7) 1 * 1 +
      (∑ l ∈ Finset.range 4, eqAtF (ryV.take 7) (7 + l) * Lvm6.Mb.kG (digWordK xHdr.h l)) +
      (∑ l ∈ Finset.range 4, eqAtF (ryV.take 7) (11 + l) * Lvm6.Mb.kG (digWordK xHdr.vk l)) := by
    rw [ev2, hpd1Raw, hz, zero_add, Lvm6.QK.ev2_sum]
    simp only [List.map_cons, List.map_append, List.map_map, List.sum_cons, List.sum_append,
      Lvm6.QK.lsum_range', Function.comp_apply, FE2.fe2_mul_eq]
    rw [show FE2.toE2 ((tab7.getD 1 z).val M) = ev2 M (tab7.getD 1 z) from rfl, htab7V 1 (by decide),
      show FE2.toE2 (o.val M) = ev2 M o from rfl, ho2]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl4 := Finset.mem_range.mp hl
      rw [show FE2.toE2 ((tab7.getD (7 + l) z).val M) = ev2 M (tab7.getD (7 + l) z) from rfl,
        htab7V (7 + l) (by omega), show FE2.toE2 _ = ev2 M (Lvm.Q2.kC2 (kc (sbC + Lvm6.Q.hdrW (3 + l))) z.re) from rfl,
        hkCell, hH l hl4]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl4 := Finset.mem_range.mp hl
      rw [show FE2.toE2 ((tab7.getD (11 + l) z).val M) = ev2 M (tab7.getD (11 + l) z) from rfl,
        htab7V (11 + l) (by omega), show FE2.toE2 _ = ev2 M (Lvm.Q2.kC2 (kc (sbC + Lvm6.Q.hdrW (11 + l))) z.re) from rfl,
        hkCell, hVk l hl4]
  have hpbL0 : Lvm6.QD.pubBase (Lvm6.Node.Dep.tiOf lyL) = Lvm6.QD.pubBase (tiLeaf4At 0 lyL) := by unfold Lvm6.QD.pubBase; rfl
  have hpbL1 : Lvm6.QD.pubBase (Lvm6.Node.Dep.tiOf lyL) = Lvm6.QD.pubBase (tiLeaf4At 1 lyL) := by unfold Lvm6.QD.pubBase; rfl
  have hpbP  : Lvm6.QD.pubBase (Lvm6.Node.Dep.tiOf lyP) = Lvm6.QD.pubBase (tiPure4Of lyL lyP) := by unfold Lvm6.QD.pubBase; rfl
  have honesL0Eq : Lvm6.QD.onesOf (Lvm6.Node.Dep.tiOf lyL) = Lvm6.QD.onesOf (tiLeaf4At 0 lyL) := by unfold Lvm6.QD.onesOf; rfl
  have honesL1Eq : Lvm6.QD.onesOf (Lvm6.Node.Dep.tiOf lyL) = Lvm6.QD.onesOf (tiLeaf4At 1 lyL) := by unfold Lvm6.QD.onesOf; rfl
  have honesPEq  : Lvm6.QD.onesOf (Lvm6.Node.Dep.tiOf lyP) = Lvm6.QD.onesOf (tiPure4Of lyL lyP) := by unfold Lvm6.QD.onesOf; rfl
  have hvirt' : ev2 M virt = virtFn4At lyL lyP isB2 xHdr (rf.1.map (ev2 M)) := by
    have hpd0V : ∀ pb, ev2 M pd0 = ∑ j ∈ Finset.range (2 ^ 10), eqAtF (ryV.take 10) j *
        Lvm6.Mb.kG (pwCopy0 isB2 xHdr.c' xHdr.vk (accWordsOf4 xHdr) pb (pb + j)) := fun pb => by
      rw [sum_pwCopy0_eq_tab7 isB2 xHdr.c' xHdr.vk (accWordsOf4 xHdr) pb ryV hryVLen,
        ev2_mul hpd0, hz2, add_zero, heMid, List.map_take, List.map_drop, List.map_take,
        ev2_mul hpd0Raw, hisB2, hpd0BaseV]
      cases isB2
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_zero]; rfl
      · simp only [↓reduceIte, one_mul, hpd0AccV rfl]; ring
    have hpd1V : ∀ pb, ev2 M pd1 = ∑ j ∈ Finset.range (2 ^ 10), eqAtF (ryV.take 10) j *
        Lvm6.Mb.kG (pwCopy1 xHdr.h xHdr.vk pb (pb + j)) := fun pb => by
      rw [sum_pwCopy1_eq_tab7 xHdr.h xHdr.vk pb ryV hryVLen,
        ev2_mul hpd1, hz2, add_zero, heMid, List.map_take, List.map_drop, List.map_take, hpd1RawV]
    unfold virtFn4At virtClosedE
    rw [ev2_mul hvirt, ev2_mul hv0w, hz2, add_zero, ev2_add hnty, ho2, Lvm6.QC.ev2_getD hz2,
      ev2_mul hvirt1, ev2_mul hvirt0, ev2_add hdVirt0, hisB2, ev2_mul hvirt0L, ev2_mul hvirt0P,
      hselPubL, hselPubP, honesL, honesP, List.map_drop, List.map_take]
    cases isB2
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      rw [hpbL0, honesL0Eq, hpd0V (Lvm6.QD.pubBase (tiLeaf4At 0 lyL)),
        ← hpbL0, hpbL1, ← honesL0Eq, honesL1Eq, hpd1V (Lvm6.QD.pubBase (tiLeaf4At 1 lyL))]
      ring
    · simp only [↓reduceIte, one_mul]
      rw [hpbP, honesPEq, hpd0V (Lvm6.QD.pubBase (tiPure4Of lyL lyP)),
        hpbL1, honesL1Eq, hpd1V (Lvm6.QD.pubBase (tiLeaf4At 1 lyL))]
      linear_combination (1 + tyV) *
        (eqAtF (ryV.drop 10) (Lvm6.QD.pubBase (tiLeaf4At 1 lyL) / 2 ^ 10) *
          (∑ j ∈ Finset.range (2 ^ 10), eqAtF (ryV.take 10) j *
            Lvm6.Mb.kG (pwCopy0 true xHdr.c' xHdr.vk (accWordsOf4 xHdr) (Lvm6.QD.pubBase (tiPure4Of lyL lyP))
              (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + j))) +
          (List.map (fun R => eqAtF (ryV.drop R.log) (R.base / 2 ^ R.log))
            (Lvm6.QD.onesOf (tiLeaf4At 1 lyL))).sum) * CharTwo.two_eq_zero (R := E2)
  have hwg' : ev2 M wg = wg2Inner4 isB2 (rxV.getD xVars 0) tyV (ev2 M (ld2 (a + 1)))
      (vPure.map (ev2 M)) (vLeaf.map (ev2 M)) := by
    unfold wg2Inner4 Lvm6.Q2.fac0 Lvm6.Q2.fac1
    rw [ev2_mul hwg, ev2_mul hwg0, hz2, add_zero, ev2_mul hfac0, ev2_mul hfac1, hz2, add_zero,
      ev2_add hntx, ev2_add hnty, ho2, htx, Lvm6.QC.ev2_getD hz2, ev2_mul hw0, ev2_add hdw,
      hisB2, hwP, hwL]
    cases isB2
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]; ring
    · simp only [↓reduceIte, one_mul]
      linear_combination ((1 + rxV.getD xVars 0) * (1 + tyV) *
        Lvm6.Ty.wGE (ev2 M (ld2 (a + 1))) (vLeaf.map (ev2 M))) * CharTwo.two_eq_zero (R := E2)
  have hst' : ev2 M st = Lvm6.Ty.wBatchE (ev2 M (ld2 (a + 1))) ([A, B, C].map (ev2 M)) := by
    rw [ev2_mul hst, ev2_mul ht1, ev2_mul hγ2, hz2]
    simp only [Lvm6.Ty.wBatchE, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    ring
  have hfin : ev2 M rf.2 = wg2Inner4 isB2 (rxV.getD xVars 0) tyV (ev2 M (ld2 (a + 1)))
      (vPure.map (ev2 M)) (vLeaf.map (ev2 M)) * ((rv.map (ev2 M)).sum + virtFn4At lyL lyP isB2 xHdr (rf.1.map (ev2 M))) := by
    rw [Lvm6.QD.ev2_eq_of_add (hd.symm.trans h0), ev2_mul hm, hz2, add_zero, ev2_add hzt, hvirt', hwg']
    congr 1; congr 1
    simp only [ev2, hsrv, hz, zero_add, Lvm6.QD.toE2_sum, List.map_map]; rfl
  have hl : layItems wireItems2 a = layItems [.G 2] a ++
      (layItems (Lvm6.rep 22 (Lvm6.rnd 2 2)) (a + 10) ++
        (layItems [.E 4] (a + 318) ++ (layItems [.E 4] (a + 326) ++ (layItems [.E 4] (a + 334) ++ [])))) := by
    rw [wireItems2, layItems_append, layItems_append, layEnd_append, layEnd_repR2D8]
    simp only [layItems, layEnd, List.append_nil, List.cons_append, List.nil_append]
  refine ⟨hrl, by simp [vPure], by simp [vLeaf], ?_⟩
  unfold wire2Inner4Prog
  refine Lvm6.QK.runs_bind' hl (l₁ := [_, _]) (Lvm6.QK.runs_e2Sample M (by norm_num) a) fun g hg' => ?_
  subst hg'
  rw [← hst']
  refine Lvm6.QK.runs_bind' rfl hrf fun res hres => ?_
  refine Lvm6.QK.runs_bind' rfl (Lvm6.QK.runs_e2Reads M 4 (a + 318)) fun vP hvP => ?_
  refine Lvm6.QK.runs_bind' rfl (Lvm6.QK.runs_e2Reads M 4 (a + 326)) fun vL hvL => ?_
  refine Lvm6.QK.runs_bind' (l₂ := []) rfl (Lvm6.QK.runs_e2Reads M 4 (a + 334)) fun rvs hrvs => ?_
  refine Lvm6.QK.runs_bind' (l₁ := []) (l₂ := []) rfl (Lvm6.QK.runs_require ?_) fun _ _ =>
    Lvm6.QK.runs_pure ⟨hres.1.symm, ?_, ?_, ?_⟩
  · have hvP' : vP = vPure.map (ev2 M) := by rw [hvP, Lvm6.QK.scal, List.map_map]; rfl
    have hvL' : vL = vLeaf.map (ev2 M) := by rw [hvL, Lvm6.QK.scal, List.map_map]; rfl
    have hrvs' : rvs = rv.map (ev2 M) := by rw [hrvs, Lvm6.QK.scal, List.map_map]; rfl
    rw [hres.1, hres.2, hvP', hvL', hrvs']
    exact hfin
  · rw [hvP, Lvm6.QK.scal, List.map_map]; rfl
  · rw [hvL, Lvm6.QK.scal, List.map_map]; rfl
  · rw [hrvs, Lvm6.QK.scal, List.map_map]; rfl

/-- **`qacc6_both` HAR (`qacc6_both_har`)**: under the parent's incoming 44-var `Φ_both` promise
`phiBothE QP layP QL layL (own.map (ev2 M)) = ev2 M ownY`, `qacc6_both` re-executes `qaccBothProg`! -/
theorem qacc6_both_har {c : Ctx} {M : Mem} (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (ain : List C2) (yIn : C2) (rxy vPure vLeaf own : List C2) (ownY : C2)
    (hain : ain.length = phiVarsBoth) (hrxy : rxy.length = 41)
    (hvP : vPure.length = 4) (hvL : vLeaf.length = 4) (hown : own.length = phiVarsBoth)
    (a : ℕ) (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (qacc6_both ain yIn rxy vPure vLeaf own ownY a gate) fun _ =>
      phiBothE QP layP QL layL (own.map (ev2 M)) = ev2 M ownY →
      Runs M (layItems accItems2 a)
        (qaccBothProg QP layP QL layL (ev2 M yIn) (ain.map (ev2 M)) (rxy.map (ev2 M))
          (vPure.map (ev2 M)) (vLeaf.map (ev2 M)))
        (fun _ => True) := by
  obtain ⟨p0, p1, p2, p3, rfl⟩ : ∃ p0 p1 p2 p3, vPure = [p0, p1, p2, p3] := by
    match vPure, hvP with | [p0, p1, p2, p3], _ => exact ⟨p0, p1, p2, p3, rfl⟩
  obtain ⟨l0, l1, l2, l3, rfl⟩ : ∃ l0 l1 l2 l3, vLeaf = [l0, l1, l2, l3] := by
    match vLeaf, hvL with | [l0, l1, l2, l3], _ => exact ⟨l0, l1, l2, l3, rfl⟩
  unfold qacc6_both
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 _)) fun o ho => ?_
  refine hsA_bind (Lvm6.QD.hsA_assertEq2s hg _ _ rfl) fun _ hA1 => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Sum z _)) fun sh hsh => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.yOwn_vals hz ho _ _ p0 p1 p2 p3)) fun yP hyP => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.yOwn_vals hz ho _ _ l0 l1 l2 l3)) fun yL hyL => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun dy hdy => ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun yBoth hyBoth => ?_
  refine hsA_bind (Lvm6.QD.hsA_assertEq2s hg _ _ rfl) fun _ hA2 => ?_
  set sStar := ld2 (a + 1)
  set kap := [ld2 (a + 11), ld2 (a + 21)]
  set hC := (List.range 45).map fun j => ld2 (a + 30 + 2 * j)
  set tC := ld2 (a + 121)
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_line6 (z := z) (t := tC) ain (sStar :: kap ++ rxy))) fun pts hpts => ?_
  have hplen : pts.length = own.length := by
    have := congrArg List.length hpts
    simp only [List.length_map, List.length_range] at this
    rw [this, hain, hown]
  refine hsA_bind (Lvm6.QD.hsA_assertEq2s hg _ _ hplen) fun _ hA3 => ?_
  refine hsA_bind (hsA_of_hs (Lvm6.QD.hs_horner6 hz hC)) fun hv hhv => ?_
  refine hsA_mono (Lvm6.QD.hsA_assertEq2s hg _ _ rfl) fun _ hA4 hPhi => ?_
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hA1 hA2 hA4
  have hbl : ain.length = (sStar :: kap ++ rxy).length := by
    simp [kap, hain, hrxy, phiVarsBoth]
  have hline : Lvm6.Ty.lineE (ain.map (ev2 M)) ((sStar :: kap ++ rxy).map (ev2 M)) (ev2 M tC) = own.map (ev2 M) := by
    rw [Lvm6.QD.lineE_map z tC ain _ hbl, Lvm6.QD.map_ev2 own, ← hA3, hpts, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, ev2, FE2.toE2_add, FE2.fe2_mul_eq]; ring
  have hht : Lvm6.Ty.hEvalE (hC.map (ev2 M)) (ev2 M tC) = ev2 M ownY := by
    rw [← hhv]; simp only [ev2, hA4]
  have hh0 : Lvm6.Ty.hEvalE (hC.map (ev2 M)) 0 = ev2 M yIn := by
    have hcons : hC = ld2 (a + 30) :: ((List.range 44).map fun j => ld2 (a + 30 + 2 * (j + 1))) := by
      simp [hC, List.range_succ_eq_map]
    rw [hcons, List.map_cons, Lvm6.QD.hEvalE_zero]
    have h0' : hC.getD 0 z = ld2 (a + 30) := by simp [hC, List.range_succ_eq_map]
    rw [h0'] at hA1
    simp only [ev2, hA1]
  have hh1 : Lvm6.Ty.hEvalE (hC.map (ev2 M)) 1 =
      yBothE ([p0, p1, p2, p3].map (ev2 M)) ([l0, l1, l2, l3].map (ev2 M)) (kap.map (ev2 M)) (ev2 M sStar) := by
    rw [Lvm6.QD.hEvalE_one]
    have hsh' : ev2 M sh = (hC.map (ev2 M)).sum := by
      simp only [ev2, hsh, hz, zero_add, Lvm6.QD.toE2_sum, List.map_map]; rfl
    rw [← hsh', show ev2 M sh = ev2 M yBoth by simp only [ev2, hA2],
      ev2_mul hyBoth, ev2_add hdy, hyP, hyL]
    unfold yBothE; ring
  have hlay : layItems accItems2 a = layItems (Lvm6.rep 3 [.G 1]) a ++
      (layItems [.E 45] (a + 30) ++ layItems [.G 6] (a + 120)) := by
    rw [accItems2, layItems_append, layEnd_repGD8]
    simp only [layItems, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  unfold qaccBothProg
  refine Lvm6.QK.runs_bind' hlay (Lvm6.QK.runs_e2Samples M (by norm_num) 3 a) fun sk hsk => ?_
  subst hsk
  refine Lvm6.QK.runs_bind' rfl (Lvm6.QK.runs_e2Reads M 45 (a + 30)) fun hs hhs => ?_
  subst hhs
  refine Lvm6.QK.runs_bind' (l₂ := []) rfl (Lvm6.QK.runs_e2Sample M (by norm_num) (a + 120)) fun t ht => ?_
  subst ht
  have hskEq : Lvm6.QK.gdraws M a 3 = (sStar :: kap).map (ev2 M) := by
    simp [Lvm6.QK.gdraws, sStar, kap, List.range_succ]
  have hhsEq : Lvm6.QK.scal M (a + 30) 45 = hC.map (ev2 M) := by
    rw [Lvm6.QK.scal, List.map_map]; rfl
  refine Lvm6.QK.runs_mono (Lvm6.QK.runs_require ?_) fun _ _ => trivial
  rw [hskEq, hhsEq]
  refine ⟨hh0, ?_, ?_⟩
  · simpa only [List.map_cons, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero] using hh1
  · rw [show (sStar :: kap).map (ev2 M) ++ rxy.map (ev2 M) = (sStar :: kap ++ rxy).map (ev2 M) by
      simp [List.map_append]]
    rw [hline, hPhi, hht]

/-- **`ty6_2` HAR (`ty6_2_har`)**: combines `zero6_2_har`, `wire6_2_har`, and `qacc6_both_har` to re-execute
`ty2Inner4Prog3` under the incoming 44-var `Φ_both` promise! -/
theorem ty6_2_har {c : Ctx} {M : Mem} (lyL lyP : Lay) (isB2 : Bool) (xHdr : Hdr4)
    (isB2C : C2) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (hain : ain.length = phiVarsBoth) (hown : own.length = phiVarsBoth)
    (a : ℕ) (gate : Cell) (hg : gate.val M = 1)
    (hisB2 : ev2 M isB2C = if isB2 then 1 else 0)
    (hH  : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (3 + l)) = digWordK xHdr.h l)
    (hCp : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (7 + l)) = digWordK xHdr.c' l)
    (hVk : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (11 + l)) = digWordK xHdr.vk l)
    (hAcc : isB2 = true → ∀ j < 90, M.k (sbC + Lvm6.Q.hdrW (15 + j)) = (accWordsOf4 xHdr).getD j 0) :
    HsA c M (ty6_2 (Lvm6.Node.Dep.tiOf lyL) (Lvm6.Node.Dep.tiOf lyP) isB2C ain yIn own ownY a gate) fun o =>
      phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
        (own.map (ev2 M)) = ev2 M ownY →
      Runs M (layItems typedItems2 a)
        (ty2Inner4Prog3 (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
          isB2 (virtFn4At lyL lyP isB2 xHdr) (ain.map (ev2 M)) (ev2 M yIn))
        (fun out => o.rx.map (ev2 M) = out.rx ∧ o.ry.map (ev2 M) = out.ry ∧
          o.vPure.map (ev2 M) = out.vPure ∧ o.vLeaf.map (ev2 M) = out.vLeaf ∧
          o.rv.map (ev2 M) = out.rv) := by
  unfold ty6_2
  have hlay : layItems typedItems2 a = layItems zeroItems2 a ++
      (layItems wireItems2 (aW2 a) ++ layItems accItems2 (aA2 a)) := by
    have h1 : layEnd zeroItems2 a = aW2 a := by
      simp only [zeroItems2, layEnd_append, layEnd_repGD8, layEnd_repR2D8, layEnd, aW2]
    have h2 : layEnd wireItems2 (aW2 a) = aA2 a := by
      simp only [wireItems2, layEnd_append, layEnd_repR2D8, layEnd, aA2]
    rw [typedItems2, layItems_append, layItems_append, layEnd_append, h1, h2, List.append_assoc]
  refine hsA_bind (zero6_2_har a gate hg) fun zo ⟨hzRx, hzAbc, hZeroRuns⟩ => ?_
  have htxMap : ∀ r : List E2 × List E2, zo.rx.map (ev2 M) = r.1 →
      ev2 M (zo.rx.getD 20 (ld2 a)) = r.1.getD 20 0 := fun r hr => by
    rw [← hr, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp [hzRx]), List.getElem_map]
  refine hsA_bind (Lvm6.QK.hsA_forall (R := fun r : List E2 × List E2 =>
      zo.rx.map (ev2 M) = r.1 ∧ zo.abc.map (ev2 M) = r.2) fun r ⟨hr1, _⟩ =>
      wire6_2_har lyL lyP isB2 xHdr isB2C (zo.rx.getD 20 (ld2 a)) r.1 zo.abc hzAbc (aW2 a) gate hg
        hisB2 (htxMap r hr1) hH hCp hVk hAcc) fun wo hWoAll => ?_
  have hWoLens : wo.ry.length = 22 ∧ wo.vPure.length = 4 ∧ wo.vLeaf.length = 4 := by
    obtain ⟨h1, h2, h3, _⟩ := hWoAll (zo.rx.map (ev2 M), zo.abc.map (ev2 M)) ⟨rfl, rfl⟩
    exact ⟨h1, h2, h3⟩
  refine hsA_bind (qacc6_both_har (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
      ain yIn (zo.rx.take 20 ++ wo.ry.take 21) wo.vPure wo.vLeaf own ownY hain
      (by simp [hzRx, hWoLens.1]) hWoLens.2.1 hWoLens.2.2 hown (aA2 a) gate hg) fun _ hAccRuns => hsA_pure fun hPhi => ?_
  rw [hlay]
  unfold ty2Inner4Prog3
  refine Lvm6.QK.runs_bind hZeroRuns fun zOut hzOut => ?_
  have hWo := (hWoAll zOut hzOut).2.2.2
  rw [hzOut.2] at hWo
  refine Lvm6.QK.runs_bind hWo fun wOut hwOut => ?_
  have hrxyEq : (zo.rx.take 20 ++ wo.ry.take 21).map (ev2 M) = zOut.1.take 20 ++ wOut.2.1.1.take 21 := by
    rw [List.map_append, List.map_take, List.map_take, hzOut.1, hwOut.1]
  have hAcc' := hAccRuns hPhi
  rw [hrxyEq, hwOut.2.1, hwOut.2.2.1] at hAcc'
  refine Lvm6.QK.runs_bind' (List.append_nil _).symm hAcc' fun _ _ => Lvm6.QK.runs_pure ?_
  exact ⟨hzOut.1, hwOut.1, hwOut.2.1, hwOut.2.2.1, hwOut.2.2.2⟩

/-- **`pure4E` HAR (`pure4E_har`)**: combines `hs_mkIsB2`, `spG6MultiD8_har`, `ksLinkG6_2_har`, and `ty6_2_har`! -/
theorem pure4E_har {c : Ctx} {M : Mem} (lyL lyP : Lay) (isB2 : Bool) (xHdr : Hdr4)
    (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (hain : ain.length = phiVarsBoth) (hown : own.length = phiVarsBoth)
    (gate : Cell) (hg : gate.val M = 1)
    (hb : M.k (sbC + Lvm6.Q.hdrW 1) = w64 (if isB2 then 2 else 1))
    (hH  : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (3 + l)) = digWordK xHdr.h l)
    (hCp : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (7 + l)) = digWordK xHdr.c' l)
    (hVk : ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (11 + l)) = digWordK xHdr.vk l)
    (hAcc : isB2 = true → ∀ j < 90, M.k (sbC + Lvm6.Q.hdrW (15 + j)) = (accWordsOf4 xHdr).getD j 0) :
    HsA c M (pure4E (Lvm6.Node.Dep.tiOf lyL) (Lvm6.Node.Dep.tiOf lyP) ain yIn own ownY gate) fun o =>
      ev2 M o.isB2 = (if isB2 then 1 else 0) ∧
      Runs M (layItems (spItemsD8 12) aSpPure4) (spCaller6D8 12) (Lvm6.QK.SpRep M o.sp) ∧
      Runs M (layItems (linkItems2 12) aLinkPure4) (ksLinkProg2 isB2) (Link2Rep M o.link) ∧
      (phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
          (own.map (ev2 M)) = ev2 M ownY →
        Runs M (layItems typedItems2 aTyPure4)
          (ty2Inner4Prog3 (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
            isB2 (virtFn4At lyL lyP isB2 xHdr) (ain.map (ev2 M)) (ev2 M yIn))
          (fun out => o.ty.rx.map (ev2 M) = out.rx ∧ o.ty.ry.map (ev2 M) = out.ry ∧
            o.ty.vPure.map (ev2 M) = out.vPure ∧ o.ty.vLeaf.map (ev2 M) = out.vLeaf ∧
            o.ty.rv.map (ev2 M) = out.rv)) := by
  unfold pure4E
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => ?_
  refine hsA_bind (hsA_of_hs (hs_mkIsB2 hz isB2 hb)) fun isB2C hisB2 => ?_
  refine hsA_bind (spG6MultiD8_har 12 aSpPure4 gate hg) fun s hs => ?_
  refine hsA_bind (ksLinkG6_2_har isB2 aLinkPure4 isB2C gate hg hisB2) fun l hl => ?_
  refine hsA_bind (ty6_2_har lyL lyP isB2 xHdr isB2C ain yIn own ownY hain hown aTyPure4 gate hg
      hisB2 hH hCp hVk hAcc) fun y hy => hsA_pure ⟨hisB2, hs, hl, hy⟩

/-! ### 4c.5. 2-Child `Pure4` Claim Weights (`cM2G_okN`, `sflat2ClaimG_okN`, `sig2ClaimG_okN`, `reg2ClaimG_okN`) -/

private theorem cM2G_okN (Pre : Mem → Prop) (lam rho' : List E2) (v : E2) (lc ρc : List C2)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lam ∧ ρc.map (ev2 M) = rho') :
    ClaimsAtN 21 Pre
      [(fun pt => ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
          (eqAtF lam p.1.1 * eqAtF [rho'.getD 11 0] p.1.2 * eqAtF (rho'.take 11) p.2) *
            eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt, v)]
      (wSingle (cM2G 21 15 5 nBlkLeaf4_t8 lc ρc)) := by
  intro c M hP x hx gate _
  obtain ⟨hl, hr⟩ := h M hP
  have h1590 : nBlkLeaf4_t8 = 1590 := plans4_static_facts.2.2.2.2.2.2.2.2.2.2.1
  unfold wSingle cM2G
  rw [h1590]
  refine hsA_of_hs (hs_bind (hs_bind (hs_g2Zero _) fun z hz => hs_bind (hs_g2Const 1 z) fun one hone =>
    have ho2 : ev2 M one = 1 := by simp [ev2, hone]
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eTop heTop =>
    hs_bind (Lvm6.QC.hs_eqPtG hz ho2 _ _) fun eHalf heHalf =>
    hs_bind (hs_g2Mul eTop eHalf z) fun sv hsv =>
    hs_bind (Lvm6.QC.hs_cmTabG hz ho2 _ _ lc 1590 17) fun t ht =>
    hs_mono (hs_g2Mul sv (t.getD 0 z) z) fun o ho => (?_ : ev2 M o =
      ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
        (eqAtF lam p.1.1 * eqAtF [rho'.getD 11 0] p.1.2 * eqAtF (rho'.take 11) p.2) *
          eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) (x.map (ev2 M)))) fun o ho =>
    hs_pure (by simp [ho]))
  have hz2 : ev2 M z = 0 := Lvm6.QC.ev2_of_zero hz
  set pt := x.map (ev2 M)
  have hptLen : pt.length = 21 := by simp [pt, hx]
  have hcm := Lvm6.QC.ev2_getD_tab ht (by norm_num : 0 < 72) z
  have hsum : ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
      (eqAtF lam p.1.1 * eqAtF [rho'.getD 11 0] p.1.2 * eqAtF (rho'.take 11) p.2) *
        eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt =
      eqAtF ((pt.take 21).drop 16) 5 * eqPt [rho'.getD 11 0] [pt.getD 15 0] *
        Lvm6.QC.cmTab (rho'.take 11) lam (pt.take 15) 1590 17 0 := by
    have hre : ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
        (eqAtF lam p.1.1 * eqAtF [rho'.getD 11 0] p.1.2 * eqAtF (rho'.take 11) p.2) *
          eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt =
        ∑ b ∈ Finset.range 2, eqAtF [rho'.getD 11 0] b *
          ∑ i ∈ Finset.range 17 ×ˢ Finset.range 1590,
            eqAtF lam i.1 * eqAtF (rho'.take 11) i.2 *
              eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 15 * (10 + b)) 21) pt := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hre]
    have hinner : ∀ b ∈ Finset.range 2,
        eqAtF [rho'.getD 11 0] b *
          ∑ i ∈ Finset.range 17 ×ˢ Finset.range 1590,
            eqAtF lam i.1 * eqAtF (rho'.take 11) i.2 *
              eqPt (bitsF (17 * i.2 + i.1 + 2 ^ 15 * (10 + b)) 21) pt =
        (eqAtF ((pt.take 21).drop 16) 5 * Lvm6.QC.cmTab (rho'.take 11) lam (pt.take 15) 1590 17 0) *
          (eqAtF [rho'.getD 11 0] b * eqAtF [pt.getD 15 0] b) := fun b hb => by
      have hb2 := Finset.mem_range.mp hb
      rw [Lvm6.QC.cMW_eqG 21 15 (10 + b) 1590 (by norm_num) lam (rho'.take 11) pt,
        Lvm6.QC.eqAtF_aligned (m := 1) (t := 10) (i := b) (by decide) hb2 ((pt.take 21).drop 15)]
      have hd16 : ((pt.take 21).drop 15).drop 1 = (pt.take 21).drop 16 := by simp [List.drop_drop]
      have ht15 : (pt.take 21).take 15 = pt.take 15 := by rw [List.take_take, Nat.min_eq_left (by decide)]
      have ht1 : ((pt.take 21).drop 15).take 1 = [pt.getD 15 0] := by
        rw [List.take_of_length_le (le_of_eq hptLen)]
        have hlt15 : 15 < pt.length := by omega
        rw [List.drop_eq_getElem_cons hlt15, List.take_succ_cons, List.take_zero, List.getD_eq_getElem _ _ hlt15]
      rw [hd16, ht15, ht1, show 10 / 2 ^ 1 = 5 by decide]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hsum2 := Lvm6.QC.sum_eqAtF_mul_le [rho'.getD 11 0] [pt.getD 15 0] le_rfl
    simp only [List.length_singleton, pow_one] at hsum2
    rw [hsum2, Lvm6.QC.eqEvalF_eq_eqPt]
    ring
  rw [hsum, ev2_mul ho, ev2_mul hsv, hz2, add_zero, add_zero, heTop, heHalf, hcm]
  simp only [List.map_cons, List.map_nil, List.map_take, List.map_drop, Lvm6.QC.ev2_getD hz2, hl, hr, pt]

private theorem yregsSorted_mem {rs : List YReg} (hs : yregsSorted rs = true) :
    ∀ r ∈ rs, r.base % 2 ^ r.log = 0 ∧ r.base + 2 ^ r.log ≤ 2 ^ yVars := by
  induction rs with
  | nil => intro _ hr; cases hr
  | cons a tl ih =>
    cases tl with
    | nil =>
      intro r hr
      simp only [List.mem_singleton] at hr; subst hr
      simp only [yregsSorted, decide_eq_true_eq] at hs; exact hs
    | cons b tl' =>
      simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
      intro r hr
      have ih' := ih hs.2
      rcases List.mem_cons.mp hr with rfl | htl
      · have hb := ih' b List.mem_cons_self
        exact ⟨hs.1.1, by omega⟩
      · exact ih' r htl

private theorem yregs_log_le_21 {lay : Lay} {Q : Program} (hok : lay.okB Q = true) :
    ∀ r ∈ lay.yregs, r.log ≤ 21 := by
  have hys : yregsSorted lay.yregs = true := by
    simp only [Lay.okB, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  intro r hr
  have hle : 2 ^ r.log ≤ 2 ^ 21 := by
    have h1 := (yregsSorted_mem hys r hr).2
    rw [show yVars = 21 from rfl] at h1
    omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

private theorem comRegAff4 {copy : ℕ} {isB2 : Bool} {ti : TInst6}
    (hcomW : ti.comW = regW6 (regTgt4 copy isB2 ti.lay) ti.lay .com)
    (hdisj : yDisjB ti.lay.yregs = true)
    (hcomReg : ti.lay.yregs.filter (fun r => r.src == .com) = [⟨0, 19, .com⟩]) :
    Lvm6.QC.RegAff ti .com ti.comW (regsOf4 copy isB2 ti.lay .com) := by
  refine ⟨by simp only [regsOf4, List.map_map]; exact (List.map_id' _).symm, fun p hp => ?_⟩
  simp only [regsOf4, hcomReg, List.map_cons, List.map_nil, List.mem_singleton] at hp
  subst hp
  have hmem : (⟨0, 19, .com⟩ : YReg) ∈ ti.lay.yregs :=
    (List.mem_filter.mp (hcomReg ▸ List.mem_singleton_self _)).1
  refine ⟨Nat.zero_mod _, ?_, fun i hi => ?_⟩
  · simp only [regTgt4, Nat.add_zero, Nat.mul_mod_left]
  · rw [hcomW, regW6_affine _ hdisj hmem rfl hi]

private theorem sflatWeight4_eq {copy : ℕ} {isB2 : Bool} {ti : TInst6}
    (hok : ti.Ok) (hdisj : yDisjB ti.lay.yregs = true)
    (hsfW : ti.sflatW = regW6 (regTgt4 copy isB2 ti.lay) ti.lay .sflat)
    (hsfReg : ti.lay.yregs.filter (fun r => r.src == .sflat) = [⟨regBase6 ti.lay .sflat, Lvm6.Ty.relayRounds, .sflat⟩])
    {ry X : List E2} (hry : ry.length = 21) (hX : X.length = 21) :
    regWeight4 ti .sflat ry X =
      (eqPt (ry.take 15) (X.take 15) * (1 + ry.getD 15 0)) *
        (eqAtF (ry.drop 16) (sflatBgOf ti.lay / 2 ^ 16) * eqAtF (X.drop 15) (if copy = 0 then 10 else 11)) := by
  set bs := regBase6 ti.lay .sflat
  have hbsEq : sflatBgOf ti.lay = bs := by simp [Lvm6.Node.Dep.sflatBgOf, hsfReg]
  have hmem : (⟨bs, Lvm6.Ty.relayRounds, .sflat⟩ : YReg) ∈ ti.lay.yregs :=
    (List.mem_filter.mp (hsfReg ▸ List.mem_singleton_self _)).1
  have hbs16 : bs % 2 ^ 16 = 0 := by simpa [Lvm6.Ty.relayRounds] using Lvm6.QD.ok_aligned hok _ hmem
  have hbs15 : bs % 2 ^ 15 = 0 := by omega
  have hrel : Lvm6.Ty.relayRounds = 16 := rfl
  unfold regWeight4; dsimp only
  rw [Lvm6.QD.regSumW_filter, hsfReg]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrel, Lvm6.QK.lsum_range']
  have hsplit : ∑ i ∈ Finset.range (2 ^ 16),
      (if bs + i - bs < 2 ^ 15 then eqAtF ry (bs + i) * eqPt (bitsF (ti.sflatW (bs + i)) 21) X else 0) =
      ∑ i ∈ Finset.range (2 ^ 15), eqAtF ry (bs + i) * eqAtF X ((if copy = 0 then 10 else 11) * 2 ^ 15 + i) := by
    rw [show (2 ^ 16 : ℕ) = 2 ^ 15 + 2 ^ 15 by decide, Finset.sum_range_add]
    have hhi : ∑ i ∈ Finset.range (2 ^ 15),
        (if bs + (2 ^ 15 + i) - bs < 2 ^ 15 then
          eqAtF ry (bs + (2 ^ 15 + i)) * eqPt (bitsF (ti.sflatW (bs + (2 ^ 15 + i))) 21) X else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega)]
    rw [hhi, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi15 := Finset.mem_range.mp hi
    rw [ite_eq_left (by omega), hsfW,
      regW6_affine _ hdisj hmem rfl (lt_of_lt_of_le hi15 (by decide : 2 ^ 15 ≤ 2 ^ Lvm6.Ty.relayRounds))]
    simp only [regTgt4]
    rw [Lvm6.QC.eqPt_comm, Lvm6.QC.eqPt_bitsF, List.take_of_length_le (le_of_eq hX)]
  rw [hsplit, ← Lvm6.QK.lsum_range']
  have hrt := Lvm6.QC.regTerm_eq ry X (fun y => (if copy = 0 then 10 else 11) * 2 ^ 15 + (y - bs))
    (lg := 15) (b := bs) (t := (if copy = 0 then 10 else 11) * 2 ^ 15)
    hbs15 (Nat.mul_mod_left _ _) (fun i _ => by omega) (by omega)
  have hrt' : ((List.range (2 ^ 15)).map fun i => eqAtF ry (bs + i) *
        eqAtF X ((if copy = 0 then 10 else 11) * 2 ^ 15 + i)).sum =
      eqAtF (ry.drop 15) (bs / 2 ^ 15) * eqAtF (X.drop 15) (if copy = 0 then 10 else 11) *
        eqPt (ry.take 15) (X.take 15) := by
    have h1 : ∀ i < 2 ^ 15, (if copy = 0 then 10 else 11) * 2 ^ 15 + (bs + i - bs) =
        (if copy = 0 then 10 else 11) * 2 ^ 15 + i := fun i _ => by omega
    have h2 : ((List.range (2 ^ 15)).map fun i => eqAtF ry (bs + i) *
        eqAtF X ((if copy = 0 then 10 else 11) * 2 ^ 15 + i)) =
      ((List.range (2 ^ 15)).map fun i => eqAtF ry (bs + i) *
        eqAtF X ((if copy = 0 then 10 else 11) * 2 ^ 15 + (bs + i - bs))) :=
      List.map_congr_left fun i hi => by rw [h1 i (List.mem_range.mp hi)]
    rw [h2, hrt, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 15), Lvm6.QC.eqEvalF_eq_eqPt]
  rw [hrt', hbsEq]
  have hd15 : ry.drop 15 = ry.getD 15 0 :: ry.drop 16 := by
    have hlt : 15 < ry.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.getD_eq_getElem _ _ hlt]
  have hdiv : bs / 2 ^ 15 = 2 * (bs / 2 ^ 16) := by omega
  have hev : ∀ (a : E2) (tl : List E2) (k : ℕ), eqAtF (a :: tl) (2 * k) = (1 + a) * eqAtF tl k := fun a tl k => by
    conv_lhs => rw [E2V.eqAtF]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hd15, hdiv, hev]
  ring

private theorem sflat2ClaimG_okN (Pre : Mem → Prop) (lyL lyP : Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (isB2 : Bool) (ry22 : List E2) (hry22 : ry22.length = 22) (v : E2)
    (rYc : List C2) (tYc isB2C : C2)
    (h : ∀ M, Pre M → rYc.map (ev2 M) = ry22.take 21 ∧ ev2 M tYc = ry22.getD 21 0 ∧
      ev2 M isB2C = if isB2 then 1 else 0) :
    ClaimsAtN 21 Pre [reg2Claim4 lyL lyP isB2 .sflat ry22 v]
      (wSingle (sflat2ClaimG rYc tYc isB2C (sflatBgOf lyL) (sflatBgOf lyP))) := by
  intro c M hP x hx gate _
  obtain ⟨hrY, htY, hisB2⟩ := h M hP
  unfold wSingle sflat2ClaimG
  refine hsA_of_hs (hs_bind (hs_bind (hs_g2Zero _) fun z hz => hs_bind (hs_g2Const 1 z) fun one hone =>
    have ho2 : ev2 M one = 1 := by simp [ev2, hone]
    hs_bind (Lvm6.QC.hs_eqPtG hz ho2 _ _) fun eLo heLo =>
    hs_bind (hs_g2Add one _) fun e15 he15 =>
    hs_bind (hs_g2Mul eLo e15 z) fun base hbase =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eBsL heBsL =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eBsP heBsP =>
    hs_bind (hs_g2Add eBsL eBsP) fun dBs hdBs =>
    hs_bind (hs_g2Mul isB2C dBs eBsL) fun eBs0 heBs0 =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eX0 heX0 =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eX1 heX1 =>
    hs_bind (hs_g2Mul eBs0 eX0 z) fun c0 hc0 =>
    hs_bind (hs_g2Mul eBsL eX1 z) fun c1 hc1 =>
    hs_bind (hs_g2Add one tYc) fun nty hnty =>
    hs_bind (hs_g2Mul nty c0 z) fun w0 hw0 =>
    hs_bind (hs_g2Mul tYc c1 w0) fun w01 hw01 =>
    hs_mono (hs_g2Mul base w01 z) fun o ho => (?_ : ev2 M o =
      (reg2Claim4 lyL lyP isB2 .sflat ry22 v).1 (x.map (ev2 M)))) fun o ho =>
    hs_pure (by simp [ho]))
  have hz2 : ev2 M z = 0 := Lvm6.QC.ev2_of_zero hz
  have ho2 : ev2 M one = 1 := by simp [ev2, hone]
  set ry := ry22.take 21
  set ty := ry22.getD 21 0
  set X := x.map (ev2 M)
  have hryL : ry.length = 21 := by simp [ry, hry22]
  have hXL : X.length = 21 := by simp [X, hx]
  have htiL1Ok : (tiLeaf4At 1 lyL).Ok := ⟨hSL.lay, by
    rw [Lvm6.Ty.src?_eq]; exact (Lvm6.Ty.src?_eq (tiLeaf4Of lyL) _).symm.trans hSL.one⟩
  have hwL0 := sflatWeight4_eq (copy := 0) (isB2 := false) (ti := tiLeaf4At 0 lyL)
    (tiLeaf4Of_ok hSL) hSL.disj rfl hSL.sflatReg hryL hXL
  have hwL1 := sflatWeight4_eq (copy := 1) (isB2 := false) (ti := tiLeaf4At 1 lyL)
    htiL1Ok hSL.disj rfl hSL.sflatReg hryL hXL
  have hwP0 := sflatWeight4_eq (copy := 0) (isB2 := true) (ti := tiPure4Of lyL lyP)
    (tiPure4Of_ok hSP) hSP.disj rfl hSP.sflatReg hryL hXL
  have heBs0' : ev2 M eBs0 = if isB2 then eqAtF (ry.drop 16) (sflatBgOf lyP / 2 ^ 16)
      else eqAtF (ry.drop 16) (sflatBgOf lyL / 2 ^ 16) := by
    rw [ev2_mul heBs0, ev2_add hdBs, hisB2, heBsL, heBsP, List.map_drop, hrY]
    cases isB2
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    · simp only [↓reduceIte, one_mul]
      linear_combination eqAtF (ry.drop 16) (sflatBgOf lyL / 2 ^ 16) * CharTwo.two_eq_zero (R := E2)
  change ev2 M o = (1 + ty) * regWeight4 (if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL) .sflat ry X +
      ty * regWeight4 (tiLeaf4At 1 lyL) .sflat ry X
  rw [ev2_mul ho, ev2_mul hbase, ev2_mul hw01, ev2_mul hw0, ev2_mul hc0, ev2_mul hc1,
    ev2_add he15, ev2_add hnty, hz2, ho2, add_zero, add_zero, add_zero, add_zero,
    heLo, heBs0', heBsL, heX0, heX1, Lvm6.QC.ev2_getD hz2, List.map_take, List.map_take,
    List.map_drop, List.map_drop, hrY, htY]
  have hXEq : x.map (ev2 M) = X := rfl
  rw [hXEq]
  simp only [show (tiLeaf4At 0 lyL).lay = lyL from rfl, show (tiLeaf4At 1 lyL).lay = lyL from rfl,
    show (tiPure4Of lyL lyP).lay = lyP from rfl] at hwL0 hwL1 hwP0
  cases isB2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hwL0, hwL1]; simp only [↓reduceIte, show ¬ (1 = 0) by decide]; ring
  · simp only [↓reduceIte]
    rw [hwP0, hwL1]; simp only [↓reduceIte, show ¬ (1 = 0) by decide]; ring

private theorem sigWeight4_eq {copy : ℕ} {isB2 : Bool} {ti : TInst6}
    (hok : ti.Ok) (hdisj : yDisjB ti.lay.yregs = true)
    (hsgW : ti.sigmaW = regW6 (regTgt4 copy isB2 ti.lay) ti.lay .sigma)
    (hsgReg : ti.lay.yregs.filter (fun r => r.src == .sigma) = [⟨regBase6 ti.lay .sigma, Lvm6.QD.sigLog, .sigma⟩])
    {ry X : List E2} (hry : ry.length = 21) (hX : X.length = 21) :
    regWeight4 ti .sigma ry X =
      eqPt (ry.take 11) (X.take 11) *
        (eqAtF (ry.drop 11) (sigBgOf ti.lay / 2 ^ 11) * eqAtF (X.drop 11) (if copy = 0 then 174 else 190)) := by
  set bg := regBase6 ti.lay .sigma
  have hbgEq : sigBgOf ti.lay = bg := by simp [Lvm6.Node.Dep.sigBgOf, hsgReg]
  have hmem : (⟨bg, Lvm6.QD.sigLog, .sigma⟩ : YReg) ∈ ti.lay.yregs :=
    (List.mem_filter.mp (hsgReg ▸ List.mem_singleton_self _)).1
  have hbg11 : bg % 2 ^ 11 = 0 := by simpa [Lvm6.QD.sigLog] using Lvm6.QD.ok_aligned hok _ hmem
  have hlog : Lvm6.QD.sigLog = 11 := rfl
  unfold regWeight4; dsimp only
  rw [Lvm6.QD.regSumW_filter, hsgReg]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hlog]
  have hmap : ((List.range (2 ^ 11)).map fun i => eqAtF ry (bg + i) * eqPt (bitsF (ti.sigmaW (bg + i)) 21) X) =
      ((List.range (2 ^ 11)).map fun i => eqAtF ry (bg + i) *
        eqAtF X ((if copy = 0 then 174 else 190) * 2 ^ 11 + (bg + i - bg))) :=
    List.map_congr_left fun i hi => by
      have hi11 := List.mem_range.mp hi
      rw [hsgW, regW6_affine _ hdisj hmem rfl hi11]
      simp only [regTgt4, Nat.add_sub_cancel_left]
      rw [Lvm6.QC.eqPt_comm, Lvm6.QC.eqPt_bitsF, List.take_of_length_le (le_of_eq hX)]
  rw [hmap, Lvm6.QC.regTerm_eq ry X (fun y => (if copy = 0 then 174 else 190) * 2 ^ 11 + (y - bg))
      (lg := 11) (b := bg) (t := (if copy = 0 then 174 else 190) * 2 ^ 11)
      hbg11 (Nat.mul_mod_left _ _) (fun i _ => by omega) (by omega),
    Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 11), Lvm6.QC.eqEvalF_eq_eqPt, hbgEq]
  ring

private theorem sig2ClaimG_okN (Pre : Mem → Prop) (lyL lyP : Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (isB2 : Bool) (ry22 : List E2) (hry22 : ry22.length = 22) (v : E2)
    (rYc : List C2) (tYc isB2C : C2)
    (h : ∀ M, Pre M → rYc.map (ev2 M) = ry22.take 21 ∧ ev2 M tYc = ry22.getD 21 0 ∧
      ev2 M isB2C = if isB2 then 1 else 0) :
    ClaimsAtN 21 Pre [reg2Claim4 lyL lyP isB2 .sigma ry22 v]
      (wSingle (sig2ClaimG rYc tYc isB2C (sigBgOf lyL) (sigBgOf lyP))) := by
  intro c M hP x hx gate _
  obtain ⟨hrY, htY, hisB2⟩ := h M hP
  unfold wSingle sig2ClaimG
  refine hsA_of_hs (hs_bind (hs_bind (hs_g2Zero _) fun z hz => hs_bind (hs_g2Const 1 z) fun one hone =>
    have ho2 : ev2 M one = 1 := by simp [ev2, hone]
    hs_bind (Lvm6.QC.hs_eqPtG hz ho2 _ _) fun eLo heLo =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eBgL heBgL =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eBgP heBgP =>
    hs_bind (hs_g2Add eBgL eBgP) fun dBg hdBg =>
    hs_bind (hs_g2Mul isB2C dBg eBgL) fun eBg0 heBg0 =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eX0 heX0 =>
    hs_bind (Lvm6.QC.hs_eqAtG hz ho2 _ _) fun eX1 heX1 =>
    hs_bind (hs_g2Mul eBg0 eX0 z) fun c0 hc0 =>
    hs_bind (hs_g2Mul eBgL eX1 z) fun c1 hc1 =>
    hs_bind (hs_g2Add one tYc) fun nty hnty =>
    hs_bind (hs_g2Mul nty c0 z) fun w0 hw0 =>
    hs_bind (hs_g2Mul tYc c1 w0) fun w01 hw01 =>
    hs_mono (hs_g2Mul eLo w01 z) fun o ho => (?_ : ev2 M o =
      (reg2Claim4 lyL lyP isB2 .sigma ry22 v).1 (x.map (ev2 M)))) fun o ho =>
    hs_pure (by simp [ho]))
  have hz2 : ev2 M z = 0 := Lvm6.QC.ev2_of_zero hz
  have ho2 : ev2 M one = 1 := by simp [ev2, hone]
  set ry := ry22.take 21
  set ty := ry22.getD 21 0
  set X := x.map (ev2 M)
  have hryL : ry.length = 21 := by simp [ry, hry22]
  have hXL : X.length = 21 := by simp [X, hx]
  have htiL1Ok : (tiLeaf4At 1 lyL).Ok := ⟨hSL.lay, by
    rw [Lvm6.Ty.src?_eq]; exact (Lvm6.Ty.src?_eq (tiLeaf4Of lyL) _).symm.trans hSL.one⟩
  have hwL0 := sigWeight4_eq (copy := 0) (isB2 := false) (ti := tiLeaf4At 0 lyL)
    (tiLeaf4Of_ok hSL) hSL.disj rfl hSL.sigmaReg hryL hXL
  have hwL1 := sigWeight4_eq (copy := 1) (isB2 := false) (ti := tiLeaf4At 1 lyL)
    htiL1Ok hSL.disj rfl hSL.sigmaReg hryL hXL
  have hwP0 := sigWeight4_eq (copy := 0) (isB2 := true) (ti := tiPure4Of lyL lyP)
    (tiPure4Of_ok hSP) hSP.disj rfl hSP.sigmaReg hryL hXL
  have heBg0' : ev2 M eBg0 = if isB2 then eqAtF (ry.drop 11) (sigBgOf lyP / 2 ^ 11)
      else eqAtF (ry.drop 11) (sigBgOf lyL / 2 ^ 11) := by
    rw [ev2_mul heBg0, ev2_add hdBg, hisB2, heBgL, heBgP, List.map_drop, hrY]
    cases isB2
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    · simp only [↓reduceIte, one_mul]
      linear_combination eqAtF (ry.drop 11) (sigBgOf lyL / 2 ^ 11) * CharTwo.two_eq_zero (R := E2)
  change ev2 M o = (1 + ty) * regWeight4 (if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL) .sigma ry X +
      ty * regWeight4 (tiLeaf4At 1 lyL) .sigma ry X
  rw [ev2_mul ho, ev2_mul hw01, ev2_mul hw0, ev2_mul hc0, ev2_mul hc1, ev2_add hnty,
    hz2, ho2, add_zero, add_zero, add_zero, add_zero,
    heLo, heBg0', heBgL, heX0, heX1, List.map_take, List.map_take, List.map_drop, List.map_drop, hrY, htY]
  have hXEq : x.map (ev2 M) = X := rfl
  rw [hXEq]
  simp only [show (tiLeaf4At 0 lyL).lay = lyL from rfl, show (tiLeaf4At 1 lyL).lay = lyL from rfl,
    show (tiPure4Of lyL lyP).lay = lyP from rfl] at hwL0 hwL1 hwP0
  cases isB2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hwL0, hwL1]; simp only [↓reduceIte, show ¬ (1 = 0) by decide]; ring
  · simp only [↓reduceIte]
    rw [hwP0, hwL1]; simp only [↓reduceIte, show ¬ (1 = 0) by decide]; ring

private theorem regWeight4_eq_regClaimE {ti : TInst6} {s : YSrc} (hs : s = .com ∨ s = .ks)
    {ry X : List E2} (hX : X.length = 21) (v : E2) :
    regWeight4 ti s ry X = (Lvm6.Ty.regClaimE ti s (if s = .com then ti.comW else ti.ksW) ry v).1 X := by
  unfold Lvm6.Ty.regClaimE Lvm6.Ty.regSumT; dsimp only
  rcases hs with rfl | rfl
  · simp only [regWeight4, ↓reduceIte]
    exact Lvm6.Ty.regSumW_congr ti _ fun _ _ _ _ _ => by
      rw [Lvm6.QC.eqPt_comm, Lvm6.QC.eqPt_bitsF, List.take_of_length_le (le_of_eq hX)]
  · simp only [regWeight4, show ¬ (YSrc.ks = YSrc.com) by decide, ↓reduceIte]
    exact Lvm6.Ty.regSumW_congr ti _ fun _ _ _ _ _ => by
      rw [Lvm6.QC.eqPt_comm, Lvm6.QC.eqPt_bitsF, List.take_of_length_le (le_of_eq hX)]

private theorem reg2ClaimG_okN (Pre : Mem → Prop) (lyL lyP : Lay)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (s : YSrc) (hs : s = .com ∨ s = .ks)
    (hAffL0 : Lvm6.QC.RegAff (tiLeaf4At 0 lyL) s (if s = .com then (tiLeaf4At 0 lyL).comW else (tiLeaf4At 0 lyL).ksW)
      (regsOf4 0 false lyL s))
    (hAffP0 : Lvm6.QC.RegAff (tiPure4Of lyL lyP) s (if s = .com then (tiPure4Of lyL lyP).comW else (tiPure4Of lyL lyP).ksW)
      (regsOf4 0 true lyP s))
    (hAffL1 : Lvm6.QC.RegAff (tiLeaf4At 1 lyL) s (if s = .com then (tiLeaf4At 1 lyL).comW else (tiLeaf4At 1 lyL).ksW)
      (regsOf4 1 false lyL s))
    (isB2 : Bool) (ry22 : List E2) (hry22 : ry22.length = 22) (v : E2)
    (rYc : List C2) (tYc isB2C : C2)
    (h : ∀ M, Pre M → rYc.map (ev2 M) = ry22.take 21 ∧ ev2 M tYc = ry22.getD 21 0 ∧
      ev2 M isB2C = if isB2 then 1 else 0) :
    ClaimsAtN 21 Pre [reg2Claim4 lyL lyP isB2 s ry22 v]
      (wSingle (reg2ClaimG rYc tYc isB2C
        (Lvm6.QC.regQs (regsOf4 0 false lyL s))
        (Lvm6.QC.regQs (regsOf4 0 true lyP s))
        (Lvm6.QC.regQs (regsOf4 1 false lyL s)))) := by
  intro c M hP x hx gate hg
  obtain ⟨hrY, htY, hisB2⟩ := h M hP
  set ry := ry22.take 21
  set ty := ry22.getD 21 0
  set X := x.map (ev2 M)
  have hryL : ry.length = 21 := by simp [ry, hry22]
  have hXL : X.length = 21 := by simp [X, hx]
  have hrLogL : ∀ copy isB2' (p : YReg × ℕ), p ∈ regsOf4 copy isB2' lyL s → p.1.log ≤ ry.length := by
    intro copy isB2' p hp
    simp only [regsOf4, List.mem_map, List.mem_filter] at hp
    obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hp
    rw [hryL]; exact yregs_log_le_21 hSL.lay r hr
  have hrLogP : ∀ p ∈ regsOf4 0 true lyP s, p.1.log ≤ ry.length := by
    intro p hp
    simp only [regsOf4, List.mem_map, List.mem_filter] at hp
    obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hp
    rw [hryL]; exact yregs_log_le_21 hSP.lay r hr
  have hRegL0 := Lvm6.QC.regClaim_ok Pre (tiLeaf4At 0 lyL) s _ (regsOf4 0 false lyL s) hAffL0 rYc ry v
    (hrLogL 0 false) (fun M' hP' => (h M' hP').1) c M hP x gate hg
  have hRegP0 := Lvm6.QC.regClaim_ok Pre (tiPure4Of lyL lyP) s _ (regsOf4 0 true lyP s) hAffP0 rYc ry v
    hrLogP (fun M' hP' => (h M' hP').1) c M hP x gate hg
  have hRegL1 := Lvm6.QC.regClaim_ok Pre (tiLeaf4At 1 lyL) s _ (regsOf4 1 false lyL s) hAffL1 rYc ry v
    (hrLogL 1 false) (fun M' hP' => (h M' hP').1) c M hP x gate hg
  unfold wSingle reg2ClaimG
  refine hsA_bind (hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz => hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone =>
    hsA_bind hRegL0 fun w0L hw0L => hsA_bind hRegP0 fun w0P hw0P =>
    hsA_bind (hsA_of_hs (hs_g2Add w0L w0P)) fun d0 hd0 =>
    hsA_bind (hsA_of_hs (hs_g2Mul isB2C d0 w0L)) fun w0 hw0 =>
    hsA_bind hRegL1 fun w1 hw1 =>
    hsA_bind (hsA_of_hs (hs_g2Add one tYc)) fun nty hnty =>
    hsA_bind (hsA_of_hs (hs_g2Mul nty w0 z)) fun t0 ht0 =>
    hsA_mono (hsA_of_hs (hs_g2Mul tYc w1 t0)) fun o ho => (?_ : ev2 M o =
      (reg2Claim4 lyL lyP isB2 s ry22 v).1 (x.map (ev2 M)))) fun o ho =>
    hsA_pure (by simp [ho, X])
  have hz2 : ev2 M z = 0 := Lvm6.QC.ev2_of_zero hz
  have ho2 : ev2 M one = 1 := by simp [ev2, hone]
  show ev2 M o = (1 + ty) * regWeight4 (if isB2 then tiPure4Of lyL lyP else tiLeaf4At 0 lyL) s ry X +
      ty * regWeight4 (tiLeaf4At 1 lyL) s ry X
  rw [ev2_mul ho, ev2_mul ht0, ev2_mul hw0, ev2_add hd0, ev2_add hnty, hz2, ho2, add_zero, htY, hisB2,
    hw0L, hw0P, hw1, ← regWeight4_eq_regClaimE hs hXL v, ← regWeight4_eq_regClaimE hs hXL v,
    ← regWeight4_eq_regClaimE hs hXL v]
  cases isB2
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]; ring
  · simp only [↓reduceIte, one_mul]
    linear_combination (1 + ty) * regWeight4 (tiLeaf4At 0 lyL) s ry X * CharTwo.two_eq_zero (R := E2)

/-! ### 4c.6. `Pure4` (`b ∈ {1, 2}`) Full Replay & `ChildOk4` Soundness -/

private def spCorePartD8 : List Item4 :=
  rep4 12 [.G 1] ++ [.E 25] ++ [.G 4, .D 6, .E 1] ++
  rep4 8 (rep4 14 (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]) ++
  rep4 7 (rnd4 2 2) ++ [.E 1] ++ rep4 7 (rnd4 2 2) ++ [.E 64]

private def lkPart2 : List Item4 :=
  rep4 17 [.G 1] ++ rep4 12 (rnd4 2 2) ++ [.E 6]

/-- Exact static lane/index alignment of `schedPure4_t7` against `geoPure4` and `opensPure4_t7`
(single-pass incremental `decide +kernel`). -/
theorem pure4_phase_lanes :
    let P := planPure4_t7
    let L := levsPure4_t7
    let os := opensPure4_t7
    let w0 : WS4Sim := ⟨2, 1, 0, [], 0⟩
    let w1 := (stepPlan4 L w0 (.cap4 0)).2
    let w2 := (walkPlan4Sim L w1 [.D 42, .E 2]).2
    let w3 := (walkPlan4Sim L w2 spCorePartD8).2
    let w4 := (walkPlan4Sim L w3 lkPart2).2
    let w5 := (walkPlan4Sim L w4 typedPart2).2
    let w6 := (walkPlan4Sim L w5 (shPure4.ringPart false)).2
    let w7 := (walkPlan4Sim L w6 (rep4 7 [.E 4, .G 16, .D 1] ++ [.E 7, .B] ++ [.cap4 1])).2
    let w8 := (walkPlan4Sim L w7 [.D 28, .E 2]).2
    let w9 := (walkPlan4Sim L w8 [.pos 0 21]).2
    let w10 := (walkPlan4Sim L w9 [.G 16, .open4 0]).2
    let w11 := (walkPlan4Sim L w10 (rep4 5 [.E 4, .G 16, .D 1] ++ [.E 517, .B])).2
    let w12 := (walkPlan4Sim L w11 [.pos 1 20, .open4 1]).2
    let w13 := (walkPlan4Sim L w12 (rep4 9 (rnd4 2 2))).2
    let o0 := os.getD 0 default
    let o1 := os.getD 1 default
    P.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 44⟩ ∧
    P.length ≤ Lvm.T.qVlvm ∧
    (L.getD 0 default).ht = 22 ∧ (L.getD 0 default).leafB / 8 = 98 ∧
    (L.getD 0 default).draws = 6 ∧ (L.getD 1 default).draws = 4 ∧
    (L.getD 1 default).ht = 20 ∧ (L.getD 1 default).leafB / 8 = 64 ∧
    o0.t = 27 ∧ o0.h = 22 ∧ o0.per = 5 ∧ o0.row = 784 ∧ o0.pd0 + 6 ≤ P.length ∧ 1 ≤ o0.pd0 ∧
    (P.getD o0.pd0 default).len = 72 ∧
    ([1, 2, 3, 4, 5].all fun j => (P.getD (o0.pd0 + j) default).len == 32) = true ∧
    o1.t = 20 ∧ o1.h = 20 ∧ o1.per = 6 ∧ o1.row = 512 ∧ o1.pd0 + 4 ≤ P.length ∧ 1 ≤ o1.pd0 ∧
    (P.getD o1.pd0 default).len = 40 ∧
    ([1, 2, 3].all fun j => (P.getD (o1.pd0 + j) default).len == 32) = true ∧
    spongePartD8 12 = spCorePartD8 ++ lkPart2 ∧
    spCorePartD8.all isPlain4 = true ∧
    spCorePartD8.filterMap toItem6 = spItemsD8 12 ∧
    lkPart2.all isPlain4 = true ∧
    lkPart2.filterMap toItem6 = linkItems2 12 ∧
    typedPart2.all isPlain4 = true ∧
    typedPart2.filterMap toItem6 = typedItems2 ∧
    shPure4.openPart2 = openPart2Inner4 ∧
    laneW4 P w1 = geoPure4.laneAt 1 ∧
    geoPure4.laneAt 1 + 9 * 42 = geoPure4.laneAt 2 ∧
    laneW4 P w2 = aSpPure4 ∧
    laneW4 P w3 = aLinkPure4 ∧
    laneW4 P w4 = aTyPure4 ∧
    laneW4 P w5 = geoPure4.laneAt iR_P4 ∧
    laneW4 P w6 = geoPure4.laneAt iO_P4 ∧
    geoPure4.laneAt iO_P4 + 7 * 27 = geoPure4.laneAt (iO_P4 + 21) ∧
    laneW4 P w7 = geoPure4.laneAt (iO_P4 + 24) ∧
    geoPure4.laneAt (iO_P4 + 25) = geoPure4.laneAt (iO_P4 + 24) + 9 * 28 ∧
    laneW4 P w8 = geoPure4.laneAt (iO_P4 + 26) ∧
    geoPure4.laneAt (iO_P4 + 26) = eLane6 P o0.pd0 + 9 ∧
    laneW4 P w9 = geoPure4.laneAt (iO_P4 + 27) ∧
    laneW4 P w10 = geoPure4.laneAt (iO_P4 + 29) ∧
    geoPure4.laneAt (iO_P4 + 29) + 5 * 27 = geoPure4.laneAt (iO_P4 + 44) ∧
    laneW4 P w11 = geoPure4.laneAt (iO_P4 + 46) ∧
    geoPure4.laneAt (iO_P4 + 46) = eLane6 P o1.pd0 + 5 ∧
    laneW4 P w12 = geoPure4.laneAt (iO_P4 + 48) ∧
    w13.i = P.length ∧
    geoPure4.drawsIn 1 2 = (List.range 42).map (fun j => ld2 (geoPure4.laneAt 1 + 9 * j)) ∧
    geoPure4.scalarsAt 2 = [ld2 (geoPure4.laneAt 2), ld2 (geoPure4.laneAt 2 + 2)] := by
  decide +kernel

private theorem afterV_e2Samples_len (g : ℕ) : ∀ (n : ℕ) (vs : List V.Val) (out : List E2),
    afterV (Lvm.E2V.e2Samples g n) vs = some (.ret out) → out.length = n
  | 0, vs, out, h => by obtain ⟨_, rfl⟩ := afterV_pure_elim h; rfl
  | n + 1, vs, out, h => by
      unfold Lvm.E2V.e2Samples at h
      obtain ⟨_, l₂, x, _, _, h2⟩ := afterV_bind_elim vs _ _ h
      obtain ⟨l₃, l₄, xs, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
      obtain ⟨_, rfl⟩ := afterV_pure_elim h4
      simp [afterV_e2Samples_len g n l₃ xs h3]

private theorem afterV_layer6D8_ptLen (h step : ℕ) (cl : Lvm.E2V.KClaim E2) (vs : List V.Val)
    (cl' : Lvm.E2V.KClaim E2) (hA : afterV (layer6D8 h step cl) vs = some (.ret cl')) :
    cl'.point.length = cl.point.length ∧ cl'.weights.length = 1600 := by
  unfold layer6D8 at hA
  obtain ⟨l₁, l₂, vp, _, h1, h2⟩ := afterV_bind_elim vs _ _ hA
  obtain ⟨_, l₄, lv, _, _, h4⟩ := afterV_bind_elim l₂ _ _ h2
  unfold Lvm6.KB.layerTailB at h4
  obtain ⟨_, l₅, _, _, _, h5⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, l₆, _, _, _, h6⟩ := afterV_bind_elim l₅ _ _ h5
  obtain ⟨_, l₇, _, _, _, h7⟩ := afterV_bind_elim l₆ _ _ h6
  obtain ⟨_, rfl⟩ := afterV_pure_elim h7
  exact ⟨afterV_packRoundsN_len _ _ _ l₁ vp h1, by simp [Lvm.E2V.linearTransposeF]⟩

private theorem afterV_layers6D8_ptLen (h : ℕ) :
    ∀ (steps : List ℕ) (cl : Lvm.E2V.KClaim E2) (vs : List V.Val) (cl' : Lvm.E2V.KClaim E2),
      afterV (layers6D8 h steps cl) vs = some (.ret cl') →
      cl'.point.length = cl.point.length ∧ (steps ≠ [] → cl'.weights.length = 1600)
  | [], _, vs, cl', hA => by obtain ⟨_, rfl⟩ := afterV_pure_elim hA; exact ⟨rfl, fun h => (h rfl).elim⟩
  | s :: ss, cl, vs, cl', hA => by
      unfold layers6D8 at hA
      obtain ⟨l₁, l₂, c1, _, h1, h2⟩ := afterV_bind_elim vs _ _ hA
      have hL1 := afterV_layer6D8_ptLen h s cl l₁ c1 h1
      have hL2 := afterV_layers6D8_ptLen h ss c1 l₂ cl' h2
      refine ⟨hL2.1.trans hL1.1, fun _ => ?_⟩
      cases ss with
      | nil => obtain ⟨_, rfl⟩ := afterV_pure_elim h2; exact hL1.2
      | cons _ _ => exact hL2.2 (by simp)

private theorem afterV_spCaller6D8_lens (vs : List V.Val) (outSp : Lvm6.K.SpOut)
    (h : afterV (spCaller6D8 12) vs = some (.ret outSp)) :
    SpongeShapeD8 12 outSp := by
  unfold spCaller6D8 at h
  obtain ⟨l₁, l₂, r, _, h1, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨l₃, l₄, v, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨l₅, l₆, core, _, h5, h6⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, rfl⟩ := afterV_pure_elim h6
  unfold spongeCore6D8 at h5
  obtain ⟨l₅h, l₅e, hd, _, h5h, h5e⟩ := afterV_bind_elim l₅ _ _ h5
  obtain ⟨l₇, l₈, en, _, h7, h8⟩ := afterV_bind_elim l₅e _ _ h5e
  obtain ⟨_, rfl⟩ := afterV_pure_elim h8
  have hrLen : r.length = 12 := afterV_e2Samples_len _ 12 l₁ r h1
  have hvLen : v.length = 25 := afterV_e2Reads_len 25 l₃ v h3
  unfold kHead6D8 at h5h
  obtain ⟨l₅a, l₅b, sl, _, h5a, h5b⟩ := afterV_bind_elim l₅h _ _ h5h
  obtain ⟨_, l₅c, cst, _, _, h5c⟩ := afterV_bind_elim l₅b _ _ h5b
  obtain ⟨l₅d, l₅e', cl, _, h5d, h5e'⟩ := afterV_bind_elim l₅c _ _ h5c
  obtain ⟨l₅f, l₅g, om, _, h5f, h5g⟩ := afterV_bind_elim l₅e' _ _ h5e'
  obtain ⟨_, l₅h', cout, _, _, h5h'⟩ := afterV_bind_elim l₅g _ _ h5g
  obtain ⟨_, l₅i, _, _, _, h5i⟩ := afterV_bind_elim l₅h' _ _ h5h'
  obtain ⟨_, rfl⟩ := afterV_pure_elim h5i
  have hslLen : sl.length = 7 := afterV_gPoint_len _ 6 l₅a sl h5a
  have hclShape : ClaimShapeD8 12 cl := by
    obtain ⟨hp, hw⟩ := afterV_layers6D8_ptLen 12 (List.range 8) _ l₅d cl h5d
    exact ⟨by rw [hp]; simp [firstClaimD8, hrLen, hslLen], hw (by decide)⟩
  have homLen : om.1.length = 7 := by simpa using afterV_sumcheckE2_len _ _ _ _ l₅f om h5f
  unfold spongeEnd6D8 at h7
  obtain ⟨l₇a, l₇b, lv, _, h7a, h7b⟩ := afterV_bind_elim l₇ _ _ h7
  obtain ⟨l₇c, l₇d, s, _, h7c, h7d⟩ := afterV_bind_elim l₇b _ _ h7b
  obtain ⟨_, l₇e, _, _, _, h7e⟩ := afterV_bind_elim l₇d _ _ h7d
  obtain ⟨_, rfl⟩ := afterV_pure_elim h7e
  have hlvLen : lv.1.length = 7 := by simpa using afterV_sumcheckE2_len _ _ _ _ l₇a lv h7a
  have hsLen : s.length = 64 := afterV_e2Reads_len 64 l₇c s h7c
  refine ⟨hrLen, hvLen, hslLen, hclShape, homLen, hlvLen, ?_, hsLen⟩
  simp [hclShape.1, hlvLen]

private theorem afterV_ksLinkProg2_lens (isB2 : Bool) (vs : List V.Val) (outLk : Link2Out)
    (h : afterV (ksLinkProg2 isB2) vs = some (.ret outLk)) :
    outLk.kchal.length = 17 ∧ outLk.shift.length = 12 ∧ outLk.vals.length = 6 := by
  unfold ksLinkProg2 at h
  obtain ⟨l₁, l₂, kc, _, h1, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨l₃, l₄, sh, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨l₅, l₆, vals, _, h5, h6⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, l₇, _, _, _, h7⟩ := afterV_bind_elim l₆ _ _ h6
  obtain ⟨_, rfl⟩ := afterV_pure_elim h7
  exact ⟨afterV_e2Samples_len _ 17 l₁ kc h1,
    by simpa using afterV_sumcheckE2_len _ _ _ _ l₃ sh h3,
    afterV_e2Reads_len 6 l₅ vals h5⟩

private theorem afterV_ty2Inner4Prog3_lens (QP : Program) (layP : Lay) (QL : Program) (layL : Lay)
    (isB2 : Bool) (virtFn : List E2 → E2) (aIn : List E2) (yIn : E2) (vs : List V.Val) (outTy : Ty2Out)
    (h : afterV (ty2Inner4Prog3 QP layP QL layL isB2 virtFn aIn yIn) vs = some (.ret outTy)) :
    outTy.ry.length = 22 ∧ outTy.rv.length = 4 := by
  unfold ty2Inner4Prog3 at h
  obtain ⟨_, l₂, z, _, _, h2⟩ := afterV_bind_elim vs _ _ h
  obtain ⟨l₃, l₄, w, _, h3, h4⟩ := afterV_bind_elim l₂ _ _ h2
  obtain ⟨_, l₅, _, _, _, h5⟩ := afterV_bind_elim l₄ _ _ h4
  obtain ⟨_, rfl⟩ := afterV_pure_elim h5
  unfold wire2Inner4Prog at h3
  obtain ⟨_, l₃b, _, _, _, h3b⟩ := afterV_bind_elim l₃ _ _ h3
  obtain ⟨l₃c, l₃d, rf, _, h3c, h3d⟩ := afterV_bind_elim l₃b _ _ h3b
  obtain ⟨_, l₃e, _, _, _, h3e⟩ := afterV_bind_elim l₃d _ _ h3d
  obtain ⟨_, l₃f, _, _, _, h3f⟩ := afterV_bind_elim l₃e _ _ h3e
  obtain ⟨l₃g, l₃h, rv, _, h3g, h3h⟩ := afterV_bind_elim l₃f _ _ h3f
  obtain ⟨_, l₃i, _, _, _, h3i⟩ := afterV_bind_elim l₃h _ _ h3h
  obtain ⟨_, rfl⟩ := afterV_pure_elim h3i
  exact ⟨by simpa [Lvm.Typed.yVars] using afterV_sumcheckE2_len _ _ _ _ l₃c rf h3c,
    afterV_e2Reads_len 4 l₃g rv h3g⟩

/-- Generic word-to-`kOfBytes` link for ANY 8-byte aligned header lane `k` inside `reassemble4 P (decode6 P ws)`. -/
private theorem kOfBytes_hdr4_eq {P : List PE6} {ws : List Word} {M : Mem}
    (hP2 : 2 ≤ P.length) (h0 : P.getD 0 default = ⟨.q0, 7⟩)
    {hdrB : ℕ} (hP1 : P.getD 1 default = ⟨.fs 0 0, 32 + hdrB⟩)
    (hsz : hashedLen6 P ≤ 8 * ws.length) (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {k : ℕ} (hk : 8 * k + 8 ≤ hdrB) :
    Lvm.FS.kOfBytes ((Lvm.Replay.bl ((reassemble4 P (decode6 P ws)).extract 0 hdrB)).drop (8 * k)) =
      FK.toBF64 (M.k (sbC + Lvm6.Q.hdrW k)) := by
  set tr := decode6 P ws
  set π := reassemble4 P tr
  have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrB := by
    rw [qOf_size6 P ws (by omega) (Lvm6.Q.hB6 hsz (by omega)), hP1]
  have hblHdr : Lvm.Replay.bl (π.extract 0 hdrB) = Lvm6.Q.hdrOf6 tr :=
    extract_hdr_reassemble4 hP2 h0 hP1 hsz1
  have hb1 : bOff6 P 1 = 48 := by
    cases P with
    | nil => simp at hP2
    | cons a r => simp only [List.getD_cons_zero] at h0; subst h0; rfl
  have hb2 : bOff6 P 2 = 48 + (8 + (32 + hdrB) + 32) := by
    cases P with
    | nil => simp at hP2
    | cons a r => cases r with
      | nil => simp at hP2
      | cons b r' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 hP1
        subst h0; subst hP1
        simp only [bOff6, Lvm6.Q.lens6, Lvm.QLink.slenS, List.take_succ_cons, List.take_zero,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
  have hcell : Lvm6.Q.hdrW k < ws.length := by
    have hbd := bOff6_mono4 P (a := 2) (b := P.length) hP2
    rw [bOff6_end4, hb2] at hbd
    simp only [Lvm6.Q.hdrW, Lvm6.Q.seedW]; omega
  have hq1 : Lvm.Replay.bl (Lvm.Replay.qOf tr 1) = ((wordsBytes ws).drop 56).take (32 + hdrB) := by
    have := bl_qOf6 P ws (by omega : 1 < P.length)
    rw [hP1, hb1] at this; exact this
  rw [hblHdr, show M.k (sbC + Lvm6.Q.hdrW k) = laneK ws (Lvm6.Q.hdrW k) by simpa [sbC] using hM _ hcell]
  refine kOf_lane4 hcell fun i hi => ?_
  rw [Lvm6.Q.hdrOf6, hq1, List.drop_drop, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  congr 1; simp only [Lvm6.Q.hdrW, Lvm6.Q.seedW]; omega

/-- Tie every field of `hdr4OfProof (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws))` (`b ∈ {1, 2}`)
to `M.k (sbC + hdrW ...)` and `(ainC44, yInC44)`! -/
private theorem hdr4OfProof_pure4_eq {ws : List Word} {M : Mem}
    (hPlanP : plan4OkB planPure4_t7 opensPure4_t7 = true)
    (hP1 : planPure4_t7.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 44⟩)
    (hsz : hashedLen6 planPure4_t7 ≤ 8 * ws.length)
    (hM : ∀ j < ws.length, M.k j = laneK ws j)
    {isB2 : Bool} (hb : M.k (sbC + Lvm6.Q.hdrW 1) = w64 (if isB2 then 2 else 1)) :
    let π := reassemble4 planPure4_t7 (decode6 planPure4_t7 ws)
    let xHdr := hdr4OfProof π
    Lvm.u64At π 8 = (if isB2 then 2 else 1) ∧
    (∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (3 + l)) = digWordK xHdr.h l) ∧
    (∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (7 + l)) = digWordK xHdr.c' l) ∧
    (∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (11 + l)) = digWordK xHdr.vk l) ∧
    (∀ j < 90, M.k (sbC + Lvm6.Q.hdrW (15 + j)) = (accWordsOf4 xHdr).getD j 0) ∧
    ainC44.map (ev2 M) = xHdr.accIn.1 ∧
    ev2 M yInC44 = xHdr.accIn.2 ∧
    xHdr.accIn.1.length = phiVarsBoth := by
  obtain ⟨hP2, h0, _, _, _, _⟩ := plan4OkB_full hPlanP
  set tr := decode6 planPure4_t7 ws
  set π := reassemble4 planPure4_t7 tr
  set hbBytes := Lvm.Replay.bl (π.extract 0 (hdrLen4 44))
  have hkOf : ∀ k, 8 * k + 8 ≤ hdrLen4 44 →
      Lvm.FS.kOfBytes (hbBytes.drop (8 * k)) = FK.toBF64 (M.k (sbC + Lvm6.Q.hdrW k)) :=
    fun k hk => kOfBytes_hdr4_eq hP2 h0 hP1 hsz hM hk
  have hu8 : Lvm.u64At π 8 = if isB2 then 2 else 1 := by
    have hk1 := hkOf 1 (by unfold hdrLen4; decide)
    rw [hb] at hk1
    have hblEq : ∀ i < 8, (Lvm.Replay.bl π).getD (8 + i) 0 = (hbBytes.drop 8).getD i 0 := fun i hi => by
      have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrLen4 44 := by
        rw [qOf_size6 planPure4_t7 ws (by omega) (Lvm6.Q.hB6 hsz (by omega)), hP1]
      obtain ⟨rest, hrest⟩ := bl_reassemble4_hdr tr planPure4_t7 hP2 h0 ⟨hdrLen4 44, hP1⟩
      have hlenH : (Lvm6.Q.hdrOf6 tr).length = hdrLen4 44 := by
        rw [Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1, Nat.add_sub_cancel_left]
      have hblH : hbBytes = Lvm6.Q.hdrOf6 tr := extract_hdr_reassemble4 hP2 h0 hP1 hsz1
      rw [hrest, hblH, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_append_left (by rw [hlenH]; unfold hdrLen4; omega)]
    have htoNat : (Lvm.laneAt π 8).toNat = (Lvm.FS.kOfBytes (hbBytes.drop 8)).toBitVec.toNat := by
      rw [Lvm.VEq.toNat_laneAt, Lvm.VEq.toNat_kOfBytes]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Lvm.Replay.get!_bl, hblEq i.val i.isLt]
    change (Lvm.laneAt π 8).toNat = _
    rw [htoNat, hk1]
    cases isB2 <;> decide
  have hxEq : hdr4OfProof π = hdrView4 44 hbBytes := by
    unfold hdr4OfProof modeHdrLen4
    have hne0 : (Lvm.u64At π 8 == 0) = false := by rw [hu8]; cases isB2 <;> decide
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]; rfl
  have hdig : ∀ (off : ℕ), 8 * (off + 4) ≤ hdrLen4 44 →
      ∀ l < 4, M.k (sbC + Lvm6.Q.hdrW (off + l)) = digWordK (Lvm6.rdD hbBytes (8 * off)) l := by
    intro off hoff l hl
    have hh840 : hdrLen4 44 = 840 := rfl
    have hk := hkOf (off + l) (by omega)
    have hlenH : hbBytes.length = 840 := by
      have hsz1 : (Lvm.Replay.qOf tr 1).size = 32 + hdrLen4 44 := by
        rw [qOf_size6 planPure4_t7 ws (by omega) (Lvm6.Q.hB6 hsz (by omega)), hP1]
      rw [show hbBytes = Lvm6.Q.hdrOf6 tr from extract_hdr_reassemble4 hP2 h0 hP1 hsz1,
        Lvm6.Q.hdrOf6, List.length_drop, Lvm6.Q.bl_size, hsz1, Nat.add_sub_cancel_left, hh840]
    have hdrop : (Lvm6.rdD hbBytes (8 * off)).toList.drop (8 * l) =
        ((hbBytes.drop (8 * off)).take 32).drop (8 * l) := by
      apply List.ext_getElem
      · simp [Lvm6.rdD, Lvm.FS.dg, hlenH]; omega
      · intro i hi1 hi2
        simp only [Lvm6.rdD, Lvm.FS.dg, Vector.toList_ofFn, List.getElem_drop, List.getElem_ofFn,
          List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_drop]
        have hlt : 8 * off + (8 * l + i) < hbBytes.length := by
          rw [hlenH]; simp only [Lvm6.rdD, Lvm.FS.dg, List.length_drop, Vector.length_toList] at hi1; omega
        rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hkeq : Lvm.FS.kOfBytes ((Lvm6.rdD hbBytes (8 * off)).toList.drop (8 * l)) =
        Lvm.FS.kOfBytes (hbBytes.drop (8 * (off + l))) := by
      rw [hdrop]
      apply BF64.ext; apply BitVec.eq_of_toNat_eq
      rw [Lvm.VEq.toNat_kOfBytes, Lvm.VEq.toNat_kOfBytes]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_drop,
        List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        show 8 * off + (8 * l + i.val) = 8 * (off + l) + i.val by omega]
    unfold digWordK
    rw [hkeq, hk, FK.ofBF64_toBF64]
  have hrdE : ∀ i < 45,
      ev2 M (ld2 (sbC + Lvm6.Q.hdrW (15 + 2 * i))) = Lvm6.rdE hbBytes (120 + 16 * i) := by
    intro i hi
    have hk0 := hkOf (15 + 2 * i) (by unfold hdrLen4; omega)
    have hk1 := hkOf (15 + 2 * i + 1) (by unfold hdrLen4; omega)
    have hhdr1 : sbC + Lvm6.Q.hdrW (15 + 2 * i) + 1 = sbC + Lvm6.Q.hdrW (15 + 2 * i + 1) := by
      simp only [Lvm6.Q.hdrW, Lvm6.Q.seedW]; omega
    have ho0 : 8 * (15 + 2 * i) = 120 + 16 * i := by omega
    have ho1 : 8 * (15 + 2 * i + 1) = 120 + 16 * i + 8 := by omega
    rw [ho0] at hk0; rw [ho1] at hk1
    unfold Lvm6.rdE
    rw [hk0, hk1]
    change FE2.toE2 ⟨M.k (sbC + Lvm6.Q.hdrW (15 + 2 * i)), M.k (sbC + Lvm6.Q.hdrW (15 + 2 * i) + 1)⟩ = _
    rw [hhdr1]; rfl
  have hainEq : ainC44.map (ev2 M) = (hdr4OfProof π).accIn.1 := by
    rw [hxEq]; unfold ainC44 hdrView4
    simp only [List.map_map]
    refine List.map_congr_left fun i hi => hrdE i (by have := List.mem_range.mp hi; omega)
  have hyInEq : ev2 M yInC44 = (hdr4OfProof π).accIn.2 := by
    rw [hxEq]; unfold yInC44 hdrView4
    exact hrdE 44 (by decide)
  have haccW : ∀ j < 90, M.k (sbC + Lvm6.Q.hdrW (15 + j)) = (accWordsOf4 (hdr4OfProof π)).getD j 0 := by
    intro j hj
    have hflat : ∀ (xs : List E2), xs.length = 44 → ∀ y : E2, ∀ k < 90,
        (((List.range 44).flatMap fun i => e2WordsFK (xs.getD i 0)) ++ e2WordsFK y).getD k 0 =
          if k < 88 then
            if k % 2 = 0 then FK.ofBF64 (xs.getD (k / 2) 0).re else FK.ofBF64 (xs.getD (k / 2) 0).im
          else if k = 88 then FK.ofBF64 y.re else FK.ofBF64 y.im := by
      intro xs _ y k hk
      have hflLen : ∀ n, ((List.range n).flatMap fun i => e2WordsFK (xs.getD i 0)).length = 2 * n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [e2WordsFK]; omega
      have hflGet : ∀ n m, m < 2 * n →
          ((List.range n).flatMap fun i => e2WordsFK (xs.getD i 0)).getD m 0 =
            if m % 2 = 0 then FK.ofBF64 (xs.getD (m / 2) 0).re else FK.ofBF64 (xs.getD (m / 2) 0).im := by
        intro n; induction n with
        | zero => intro _ hm; omega
        | succ n ih =>
          intro m hm
          rw [List.range_succ, List.flatMap_append]
          by_cases hlt : m < 2 * n
          · rw [List.getD_append _ _ _ _ (by rw [hflLen n]; exact hlt)]
            exact ih m hlt
          · rw [List.getD_append_right _ _ _ _ (by rw [hflLen n]; omega), hflLen n]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2WordsFK]
            have hcases : m = 2 * n ∨ m = 2 * n + 1 := by omega
            rcases hcases with rfl | rfl
            · simp [Nat.sub_self]
            · simp [show 2 * n + 1 - 2 * n = 1 by omega, show (2 * n + 1) / 2 = n by omega]
      by_cases h88 : k < 88
      · rw [if_pos h88, List.getD_append _ _ _ _ (by rw [hflLen 44]; omega)]
        exact hflGet 44 k h88
      · rw [if_neg h88, List.getD_append_right _ _ _ _ (by rw [hflLen 44]; omega), hflLen 44]
        have hcases : k = 88 ∨ k = 89 := by omega
        rcases hcases with rfl | rfl <;> simp [e2WordsFK]
    have hlenA : (hdr4OfProof π).accIn.1.length = 44 := by rw [hxEq]; simp [hdrView4]
    rw [accWordsOf4, hflat _ hlenA _ j hj]
    by_cases h88 : j < 88
    · rw [if_pos h88]
      have hi : j / 2 < 44 := by omega
      have hget : (hdr4OfProof π).accIn.1.getD (j / 2) 0 = Lvm6.rdE hbBytes (120 + 16 * (j / 2)) := by
        rw [hxEq]; simp [hdrView4, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rw [hget]
      by_cases hev : j % 2 = 0
      · rw [if_pos hev]; unfold Lvm6.rdE
        have hk := hkOf (15 + j) (by unfold hdrLen4; omega)
        rw [show 120 + 16 * (j / 2) = 8 * (15 + j) by omega, hk, FK.ofBF64_toBF64]
      · rw [if_neg hev]; unfold Lvm6.rdE
        have hk := hkOf (15 + j) (by unfold hdrLen4; omega)
        rw [show 120 + 16 * (j / 2) + 8 = 8 * (15 + j) by omega, hk, FK.ofBF64_toBF64]
    · rw [if_neg h88]
      have hy : (hdr4OfProof π).accIn.2 = Lvm6.rdE hbBytes (120 + 16 * 44) := by rw [hxEq]; rfl
      rw [hy]
      have hcases : j = 88 ∨ j = 89 := by omega
      rcases hcases with rfl | rfl
      · simp only [↓reduceIte]; unfold Lvm6.rdE
        have hk := hkOf (15 + 88) (by unfold hdrLen4; decide)
        rw [show 120 + 16 * 44 = 8 * (15 + 88) by decide, hk, FK.ofBF64_toBF64]
      · simp only [show ¬ (89 = 88) by decide, ↓reduceIte]; unfold Lvm6.rdE
        have hk := hkOf (15 + 89) (by unfold hdrLen4; decide)
        rw [show 120 + 16 * 44 + 8 = 8 * (15 + 89) by decide, hk, FK.ofBF64_toBF64]
  refine ⟨hu8, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, haccW, hainEq, hyInEq, by rw [hxEq]; simp [hdrView4, phiVarsBoth]⟩
  · rw [hxEq]; exact hdig 3 (by unfold hdrLen4; decide) l hl
  · rw [hxEq]; exact hdig 7 (by unfold hdrLen4; decide) l hl
  · rw [hxEq]; exact hdig 11 (by unfold hdrLen4; decide) l hl

/-- Abstract `Pure4` (`b ∈ {1, 2}`) phase-replay helper: takes abstract `(lyL lyP : Lay)`, `(pOut : PureOutE)`,
and `(pC : Ptr)` so `pure4E` / `progPure4` / hex layouts are NEVER unfolded during replay proof checking! -/
private theorem pure4_replay_of_ok
    {cCtx : Ctx} {M : Mem} {ws : List Word} {vk c : Digest} {lyL lyP : Lay}
    (hGuard : guardInner4All = true)
    (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (hKsL0 : Lvm6.QC.RegAff (tiLeaf4At 0 lyL) .ks (tiLeaf4At 0 lyL).ksW (regsOf4 0 false lyL .ks))
    (hKsP0 : Lvm6.QC.RegAff (tiPure4Of lyL lyP) .ks (tiPure4Of lyL lyP).ksW (regsOf4 0 true lyP .ks))
    (hKsL1 : Lvm6.QC.RegAff (tiLeaf4At 1 lyL) .ks (tiLeaf4At 1 lyL).ksW (regsOf4 1 false lyL .ks))
    (hPlanP : plan4OkB planPure4_t7 opensPure4_t7 = true)
    (hLink : LaneLink4 planPure4_t7 opensPure4_t7 ws)
    (hMws0 : ∀ j < ws.length, M.k j = laneK ws j)
    (hPowLanes : PowLanes6 planPure4_t7 ws)
    (hGateC : gateC.val M = 1)
    (hHdr : ChildHdr4 true vk c (decode6 planPure4_t7 ws))
    (isB2Child : Bool)
    (hb : M.k (sbC + Lvm6.Q.hdrW 1) = w64 (if isB2Child then 2 else 1))
    (pOut : PureOutE)
    (hisB2 : ev2 M pOut.isB2 = if isB2Child then 1 else 0)
    (hSpRuns : Runs M (layItems (spItemsD8 12) aSpPure4) (spCaller6D8 12) (Lvm6.QK.SpRep M pOut.sp))
    (hLkRuns : Runs M (layItems (linkItems2 12) aLinkPure4) (ksLinkProg2 isB2Child) (Link2Rep M pOut.link))
    (hTyRuns : Runs M (layItems typedItems2 aTyPure4)
      (ty2Inner4Prog3 (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay
        isB2Child (virtFn4At lyL lyP isB2Child (hdr4OfProof (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws))))
        (hdr4OfProof (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws))).accIn.1
        (hdr4OfProof (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws))).accIn.2)
      (fun out => pOut.ty.rx.map (ev2 M) = out.rx ∧ pOut.ty.ry.map (ev2 M) = out.ry ∧
        pOut.ty.vPure.map (ev2 M) = out.vPure ∧ pOut.ty.vLeaf.map (ev2 M) = out.vLeaf ∧
        pOut.ty.rv.map (ev2 M) = out.rv))
    (hLayEq : lyL = layLeaf4 ∧ lyP = layPure4)
    (pC : Ptr)
    (hCcOk : Ok cCtx M (ccGoPure4 pOut lyL lyP ccbC gateC) pC) :
    (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c
      (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws))).runSeq (decode6 planPure4_t7 ws) = some true := by
  obtain ⟨hSLFull, hSPFull, _, _⟩ := guardInner4All_ok hGuard
  obtain ⟨hP1, hPLen, hL0ht, hL0lb, hL0d, hL1d, hL1ht, hL1lb,
    ho0t, ho0h, ho0per, ho0row, ho0pd, ho0pd1, ho0l0, ho0lRB,
    ho1t, ho1h, ho1per, ho1row, ho1pd, ho1pd1, ho1l0, ho1lRB,
    hSpSplit, hSpPlain, hSpFilt, hLkPlain, hLkFilt, hTyPlain, hTyFilt, hOpenEq,
    hLW1, hComE, hLW2, hLW3, hLW4, hLW5, hLW6,
    ha0Hi, ha0Ood, ha0Y, ha0Pos, ha0PosE, ha0Lam, ha1Rnd, ha1Sc, ha1Pos, ha1PosE, ha1Sum, hwEnd,
    hDrawsIn12, hScAt2⟩ := pure4_phase_lanes
  have ho0lR : ∀ j, 1 ≤ j → j < 6 → (planPure4_t7.getD ((opensPure4_t7.getD 0 default).pd0 + j) default).len = 32 := by
    intro j hj1 hj6
    have hall := List.all_eq_true.mp ho0lRB
    have hmem : j ∈ ([1, 2, 3, 4, 5] : List ℕ) := by interval_cases j <;> decide
    exact beq_iff_eq.mp (hall j hmem)
  have ho1lR : ∀ j, 1 ≤ j → j < 4 → (planPure4_t7.getD ((opensPure4_t7.getD 1 default).pd0 + j) default).len = 32 := by
    intro j hj1 hj4
    have hall := List.all_eq_true.mp ho1lRB
    have hmem : j ∈ ([1, 2, 3] : List ℕ) := by interval_cases j <;> decide
    exact beq_iff_eq.mp (hall j hmem)
  refine VInner4Fast_runSeq_of_walk4 (isPure := true) hPlanP hLink hP1 hHdr
    plans4_sched_static.2.2.1 plans4_sched_static.2.2.2 ⟨rfl, rfl⟩ fun ns0 hns0 hInv0 => ?_
  set tr := decode6 planPure4_t7 ws
  set π := reassemble4 planPure4_t7 tr
  set xHdr := hdr4OfProof π
  obtain ⟨hu8, _, _, _, _, _, _, hxAccLen⟩ := hdr4OfProof_pure4_eq hPlanP hP1 hLink.size hMws0 hb
  have hSchSplit : schedPure4_t7 =
      [.cap4 0] ++ ([.D 42, .E 2] ++ (spCorePartD8 ++ (lkPart2 ++ (typedPart2 ++ (shPure4.ringPart false ++ openPart2Inner4))))) := by
    unfold schedPure4_t7 Shape4.commitPart2
    change [.cap4 0, .D 42, .E 2] ++ spongePartD8 12 ++ typedPart2 ++ shPure4.ringPart false ++ shPure4.openPart2 = _
    rw [hSpSplit, hOpenEq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hSchSplit] at hInv0 ⊢
  -- Phase 1: commit (`.cap4 0` + `[.D 42, .E 2]`)
  obtain ⟨sC0, nsC0, haC0, hIC0, hrC0, hvC0⟩ :=
    sim_stepItem4 hPlanP hLink hMws0 hPowLanes (.cap4 0) hInv0
  dsimp only [stepMeta4] at hIC0
  obtain ⟨sC1, nsC1, haC1, hIC1, hrC1, heC1, hnC1, hpC1, _⟩ :=
    sim_walk4_plain hPlanP hLink hMws0 hPowLanes [.D 42, .E 2] (List.all_eq_true.mp (by decide)) hIC0
  simp only [hL0ht, hL0lb] at hvC0
  have hfC1 : ([.D 42, .E 2] : List Item4).filterMap toItem6 = [.D 42, .E 2] := rfl
  rw [hfC1, hLW1] at heC1 hpC1
  have hComV := commit4_afterV (M := M) 98 (geoPure4.laneAt 1) hpC1 hnC1 heC1
  -- Phase 2a: sponge core (`spCorePartD8` -> `spCaller6D8 12`)
  obtain ⟨sSp, nsSp, haSp, hISp, hrSp, heSp, hnSp, hpSp, _⟩ :=
    sim_walk4_plain hPlanP hLink hMws0 hPowLanes spCorePartD8 (List.all_eq_true.mp hSpPlain) hIC1
  rw [hSpFilt, hLW2] at heSp hpSp
  obtain ⟨outSp, houtSpV, hSpRep⟩ := afterV_of_runs hSpRuns hpSp hnSp heSp
  have hSpShape : SpongeShapeD8 12 outSp := afterV_spCaller6D8_lens _ outSp houtSpV
  -- Phase 2b: 2-half sponge link (`lkPart2` -> `ksLinkProg2 isB2Child`)
  obtain ⟨sLk, nsLk, haLk, hILk, hrLk, heLk, hnLk, hpLk, _⟩ :=
    sim_walk4_plain hPlanP hLink hMws0 hPowLanes lkPart2 (List.all_eq_true.mp hLkPlain) hISp
  rw [hLkFilt, hLW3] at heLk hpLk
  obtain ⟨outLk, houtLkV, hLkRep⟩ := afterV_of_runs hLkRuns hpLk hnLk heLk
  obtain ⟨hkcLen, hshLen, hvsLen⟩ := afterV_ksLinkProg2_lens isB2Child _ outLk houtLkV
  -- Phase 3: 2-child typed phase (`typedPart2` -> `ty2Inner4Prog3`)
  obtain ⟨sTy, nsTy, haTy, hITy, hrTy, heTy, hnTy, hpTy, _⟩ :=
    sim_walk4_plain hPlanP hLink hMws0 hPowLanes typedPart2 (List.all_eq_true.mp hTyPlain) hILk
  rw [hTyFilt, hLW4] at heTy hpTy
  obtain ⟨outTy, houtTyV, hTyRep⟩ := afterV_of_runs hTyRuns hpTy hnTy heTy
  obtain ⟨hryTyLen, hrvTyLen⟩ := afterV_ty2Inner4Prog3_lens _ _ _ _ _ _ _ _ _ outTy houtTyV
  -- Phase 4: ring (`shPure4.ringPart false` -> `ring4 17`)
  obtain ⟨sR, nsR, haR, hIR, hrR, heR, hnR, hpR, _⟩ :=
    sim_walk4_plain hPlanP hLink hMws0 hPowLanes (shPure4.ringPart false) (List.all_eq_true.mp (by decide)) hITy
  have hfR : (shPure4.ringPart false).filterMap toItem6 = [.B, .G 17, .D 16] := rfl
  rw [hfR, hLW5] at heR hpR
  -- Decompose `ccGoPure4` via `ok_bind'`!
  unfold ccGoPure4 at hCcOk
  obtain ⟨hZOk, hCc1, _⟩ := Lvm.QSig.ok_bind' hCcOk
  obtain ⟨hOneOk, hCc2, _⟩ := Lvm.QSig.ok_bind' hCc1
  obtain ⟨hRingOk, hOpenOk, _⟩ := Lvm.QSig.ok_bind' hCc2
  set zC2 := (g2Zero pOut.sp.cout pC).1
  set oneC2 := (g2Const 1 zC2 (pC.adv (g2Zero pOut.sp.cout pC).2)).1
  have hZVal : zC2.val M = 0 := hsA_of_ok (hsA_of_hs (hs_g2Zero _)) hZOk
  have hZ2 : ev2 M zC2 = 0 := Lvm6.QC.ev2_of_zero hZVal
  have hOneVal : oneC2.val M = 1 := hsA_of_ok (hsA_of_hs (hs_g2Const 1 zC2)) hOneOk
  have hOne2 : ev2 M oneC2 = 1 := by simp [ev2, hOneVal]
  set c0 : List StackClaim6 :=
    [(fun pt => eqPt ((draws M (geoPure4.laneAt 1) 42).take 21) pt, ev2 M (ld2 (geoPure4.laneAt 1 + 9 * 42))),
     (fun pt => eqPt ((draws M (geoPure4.laneAt 1) 42).drop 21) pt, ev2 M (ld2 (geoPure4.laneAt 1 + 9 * 42 + 2)))]
  set sl : SliceClaim := ⟨outSp.2.2.2.pt ++ [0, 0], fun z => outSp.2.2.2.s.getD z 0⟩
  set st : List StackClaim6 := c0 ++ spClaims4 outSp outLk ++ ty2Claims4At lyL lyP isB2Child outTy
  obtain ⟨hSpR, hSpV, hSpϱm, hSpCout, hSpPt, hSpS⟩ := hSpRep
  obtain ⟨hLkKc, hLkSh, -, hLkVals⟩ := hLkRep
  obtain ⟨_, hTyRy, _, _, hTyRv⟩ := hTyRep
  have hSlS : List.ofFn sl.s = pOut.sp.s.map (ev2 M) := by
    rw [hSpS]
    refine List.ext_getElem (by rw [List.length_ofFn, hSpShape.2.2.2.2.2.2.2]) fun i hi _ => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem outSp.2.2.2.s 0 (by rw [hSpShape.2.2.2.2.2.2.2]; exact hi)
  have hStV : st.map (·.2) =
      (geoPure4.scalarsAt 2 ++ [pOut.sp.cout] ++ pOut.sp.v ++ pOut.link.vals ++
        [pOut.ty.rv.getD 1 zC2, pOut.ty.rv.getD 2 zC2, pOut.ty.rv.getD 0 zC2, pOut.ty.rv.getD 3 zC2]).map (ev2 M) := by
    have hC0 : c0.map (·.2) = (geoPure4.scalarsAt 2).map (ev2 M) := by
      simp only [c0, hScAt2, hComE, List.map_cons, List.map_nil]
    have hSpVMap : ((List.range 25).map fun l => outSp.2.1.getD l 0) = pOut.sp.v.map (ev2 M) := by
      rw [hSpV]
      refine List.ext_getElem (by simp [hSpShape.2.1]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem outSp.2.1 0 (by rw [hSpShape.2.1]; simpa using hi)
    have hLkVMap : [outLk.vals.getD 0 0, outLk.vals.getD 1 0, outLk.vals.getD 2 0,
        outLk.vals.getD 3 0, outLk.vals.getD 4 0, outLk.vals.getD 5 0] = pOut.link.vals.map (ev2 M) := by
      rw [hLkVals]
      match hvs : outLk.vals, hvsLen with
      | [a0, a1, a2, a3, a4, a5], _ => rfl
    have hTyVMap : [outTy.rv.getD 1 0, outTy.rv.getD 2 0, outTy.rv.getD 0 0, outTy.rv.getD 3 0] =
        [pOut.ty.rv.getD 1 zC2, pOut.ty.rv.getD 2 zC2, pOut.ty.rv.getD 0 zC2, pOut.ty.rv.getD 3 zC2].map (ev2 M) := by
      simp only [List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hTyRv]
    have hSpClV : (spClaims4 outSp outLk).map (·.2) =
        [outSp.2.2.1.cout] ++ ((List.range 25).map fun l => outSp.2.1.getD l 0) ++
        [outLk.vals.getD 0 0, outLk.vals.getD 1 0, outLk.vals.getD 2 0,
         outLk.vals.getD 3 0, outLk.vals.getD 4 0, outLk.vals.getD 5 0] := by
      simp only [spClaims4, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
    have hTyClV : (ty2Claims4At lyL lyP isB2Child outTy).map (·.2) =
        [outTy.rv.getD 1 0, outTy.rv.getD 2 0, outTy.rv.getD 0 0, outTy.rv.getD 3 0] := by
      simp only [ty2Claims4At, reg2Claim4, List.map_cons, List.map_nil]
    simp only [st, List.map_append, hC0, hSpClV, hTyClV, ← hSpCout, hSpVMap, hLkVMap, hTyVMap,
      List.map_cons, List.map_nil, List.append_assoc]
  have hRingRuns := hsA_of_ok (ringPhaseLeafGen_har (g := 17) (by decide : 17 ≤ 64) sl st pOut.sp.s _
    (geoPure4.laneAt iR_P4) gateC) hRingOk
  obtain ⟨clR, hRingV, hRingEq⟩ := afterV_of_runsO_bl hRingRuns hpR hnR heR
  obtain ⟨hclEq, hvalEq⟩ := hRingEq hSlS hStV
  set rp := (Lvm6.Leaf.Dep.ringPhaseLeafGen 17 pOut.sp.s _ (geoPure4.laneAt iR_P4) gateC _).1
  have hSlLen : sl.pt.length = 21 := by simp [sl, hSpShape.2.2.2.2.2.2.1]
  have hStMA : ∀ cl ∈ st, cl.Multiaffine 21 := fun cl hcl => by
    rcases List.mem_append.mp hcl with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> exact multiaffine_eqPt21 _ (by simp [draws]) _
      · exact spClaims4_multiaffine hSpShape hshLen cl h2
    · simp only [ty2Claims4At, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl | rfl <;> exact reg2Claim4_multiaffine lyL lyP isB2Child _ outTy.ry _
  have hclRMA : clR.Multiaffine 21 := by
    rw [hclEq]
    exact (Lvm6.multiaffine_iff_mle 21 _).mpr
      (claimOf4_mle sl st _ hSlLen fun cl hcl => (Lvm6.multiaffine_iff_mle 21 cl).mp (hStMA cl hcl))
  -- Match `ccGoPure4`'s 15 claim generators `cGs` (39 claims) to `placeLeafC (ringOf sl ...) st`!
  set z0All := geoPure4.drawsIn 1 2
  have hz0AllEq : z0All.map (ev2 M) = draws M (geoPure4.laneAt 1) 42 := by
    rw [show z0All = (List.range 42).map (fun j => ld2 (geoPure4.laneAt 1 + 9 * j)) from hDrawsIn12]
    simp [draws, List.map_map]
  have hPreEq : ∀ M', M' = M → (z0All.take 21).map (ev2 M') = (draws M (geoPure4.laneAt 1) 42).take 21 :=
    fun M' hMM => by rw [hMM, List.map_take, hz0AllEq]
  have hPreEq' : ∀ M', M' = M → (z0All.drop 21).map (ev2 M') = (draws M (geoPure4.laneAt 1) 42).drop 21 :=
    fun M' hMM => by rw [hMM, List.map_drop, hz0AllEq]
  set rS := pOut.sp.r
  set rhoP := pOut.link.shift
  set lamL := pOut.link.kchal.drop 12
  set rY := pOut.ty.ry.take 21
  set tY := pOut.ty.ry.getD 21 zC2
  set rhoXFull := rhoP.take 9 ++ [rhoP.getD 11 zC2]
  set rhoXLo64 := rhoP.take 6 ++ [zC2, zC2, zC2, rhoP.getD 11 zC2]
  set rhoX60_63 := rhoP.take 2 ++ [oneC2, oneC2, oneC2, oneC2, zC2, zC2, zC2, rhoP.getD 11 zC2]
  have hlamEq : lamL.map (ev2 M) = outLk.kchal.drop 12 := by rw [List.map_drop, hLkKc]
  have hlamLen : (outLk.kchal.drop 12).length = 5 := by simp [hkcLen]
  have hrYEq : rY.map (ev2 M) = outTy.ry.take 21 := by rw [List.map_take, hTyRy]
  have htYEq : ev2 M tY = outTy.ry.getD 21 0 := by rw [Lvm6.QC.ev2_getD hZ2, hTyRy]
  have hrhoXFullEq : rhoXFull.map (ev2 M) = outLk.shift.take 9 ++ [outLk.shift.getD 11 0] := by
    simp only [rhoXFull, List.map_append, List.map_take, List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hLkSh]
  have hrhoXLo64Eq : rhoXLo64.map (ev2 M) = outLk.shift.take 6 ++ [0, 0, 0, outLk.shift.getD 11 0] := by
    simp only [rhoXLo64, List.map_append, List.map_take, List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hLkSh, hZ2]
  have hrhoX60Eq : rhoX60_63.map (ev2 M) = outLk.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, outLk.shift.getD 11 0] := by
    simp only [rhoX60_63, List.map_append, List.map_take, List.map_cons, List.map_nil, Lvm6.QC.ev2_getD hZ2, hLkSh, hZ2, hOne2]
  set clList : List (List Lvm6.Ring.Claim) :=
    [[c0.getD 0 default],
     [Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))],
     [c0.getD 1 default],
     [(fun pt => eqPt (outSp.1 ++ outSp.2.2.1.ϱm ++ [0, 0]) pt, outSp.2.2.1.cout)],
     (List.range 25).map fun l => (fun pt => eqPt (outSp.1 ++ bitsF (96 + l) 9) pt, outSp.2.1.getD l 0),
     [(fun pt => ∑ l ∈ Finset.range 25, eqAtF (outLk.kchal.drop 12) l * eqPt (outLk.shift ++ bitsF (96 + l) 9) pt, outLk.vals.getD 0 0)],
     [(fun pt => ∑ l ∈ Finset.range 25, eqAtF (outLk.kchal.drop 12) l * eqPt (outLk.shift ++ bitsF l 9) pt, outLk.vals.getD 1 0)],
     [(fun pt => ∑ p ∈ (Finset.range 17 ×ˢ Finset.range 2) ×ˢ Finset.range 1590,
        (eqAtF (outLk.kchal.drop 12) p.1.1 * eqAtF [outLk.shift.getD 11 0] p.1.2 * eqAtF (outLk.shift.take 11) p.2) *
          eqPt (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt, outLk.vals.getD 2 0)],
     [(fun pt => ∑ l ∈ Finset.range 17, eqAtF (outLk.kchal.drop 12) l * eqPt ((outLk.shift.take 9 ++ [outLk.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, outLk.vals.getD 3 0)],
     [(fun pt => ∑ l ∈ Finset.range 17, eqAtF (outLk.kchal.drop 12) l * eqPt ((outLk.shift.take 6 ++ [0, 0, 0, outLk.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, outLk.vals.getD 4 0)],
     [(fun pt => ∑ l ∈ Finset.range 17, eqAtF (outLk.kchal.drop 12) l * eqPt ((outLk.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, outLk.shift.getD 11 0]) ++ bitsF (1536 + l) 11) pt, outLk.vals.getD 5 0)],
     [reg2Claim4 lyL lyP isB2Child .sflat outTy.ry (outTy.rv.getD 1 0)],
     [reg2Claim4 lyL lyP isB2Child .sigma outTy.ry (outTy.rv.getD 2 0)],
     [reg2Claim4 lyL lyP isB2Child .com   outTy.ry (outTy.rv.getD 0 0)],
     [reg2Claim4 lyL lyP isB2Child .ks    outTy.ry (outTy.rv.getD 3 0)]]
  have hCssEq : clList.flatten =
      Lvm6.Inner4Ary.Whir4Ext.placeLeafC (Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M))) st := by
    simp only [clList, st, c0, spClaims4, ty2Claims4At, Lvm6.Inner4Ary.Whir4Ext.placeLeafC,
      List.flatten_cons, List.flatten_nil, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, List.append_nil, List.append_assoc]
  set cGs : List (List C2 → Cell → BM (List C2)) :=
    [wSingle (eqClaimG (z0All.take 21)),
     wSingle (ringClaimG 21 ((pOut.sp.pt ++ bitC zC2 oneC2 0 2).take 21) rp.ft rp.gt),
     wSingle (eqClaimG (z0All.drop 21)),
     wSingle (eqBitsClaimG (rS ++ pOut.sp.ϱm) 0 2),
     eqBitsFanG rS 5 3 4 25,
     wSingle (laneSumG lamL rhoP 25 96 5 9),
     wSingle (laneSumG lamL rhoP 25 0 5 9),
     wSingle (cM2G 21 15 5 nBlkLeaf4_t8 lamL rhoP),
     wSingle (laneSumG lamL rhoXFull 17 1536 5 11),
     wSingle (laneSumG lamL rhoXLo64 17 1536 5 11),
     wSingle (laneSumG lamL rhoX60_63 17 1536 5 11),
     wSingle (sflat2ClaimG rY tY pOut.isB2 (sflatBgOf lyL) (sflatBgOf lyP)),
     wSingle (sig2ClaimG rY tY pOut.isB2 (sigBgOf lyL) (sigBgOf lyP)),
     wSingle (reg2ClaimG rY tY pOut.isB2
       (Lvm6.QC.regQs (regsOf4 0 false lyL .com)) (Lvm6.QC.regQs (regsOf4 0 true lyP .com))
       (Lvm6.QC.regQs (regsOf4 1 false lyL .com))),
     wSingle (reg2ClaimG rY tY pOut.isB2
       (Lvm6.QC.regQs (regsOf4 0 false lyL .ks)) (Lvm6.QC.regQs (regsOf4 0 true lyP .ks))
       (Lvm6.QC.regQs (regsOf4 1 false lyL .ks)))]
  have hComL0 : Lvm6.QC.RegAff (tiLeaf4At 0 lyL) .com (tiLeaf4At 0 lyL).comW (regsOf4 0 false lyL .com) :=
    comRegAff4 rfl hSL.disj hSL.comReg
  have hComP0 : Lvm6.QC.RegAff (tiPure4Of lyL lyP) .com (tiPure4Of lyL lyP).comW (regsOf4 0 true lyP .com) :=
    comRegAff4 rfl hSP.disj hSP.comReg
  have hComL1 : Lvm6.QC.RegAff (tiLeaf4At 1 lyL) .com (tiLeaf4At 1 lyL).comW (regsOf4 1 false lyL .com) :=
    comRegAff4 rfl hSL.disj hSL.comReg
  have hGs : List.Forall₂ (fun G cs => ClaimsAtN 21 (fun M' => M' = M) cs G) cGs clList := by
    refine List.Forall₂.cons (wSingle_okN 21 (eqClaim_ok _ _ _ _ hPreEq)) ?_
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · have hRO : Lvm6.ringOf sl (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) =
          Lvm6.Ring.ringClaim 21 sl.pt (List.ofFn sl.s) [] (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) := by
        unfold Lvm6.ringOf; rw [hSlLen]
      rw [hRO]
      exact ringClaim_ok _ 21 ((pOut.sp.pt ++ bitC zC2 oneC2 0 2).take 21) rp.ft rp.gt sl.pt (List.ofFn sl.s)
        (rp.ft.map (ev2 M)) (rp.gt.map (ev2 M)) fun M' hMM => by
          rw [hMM]
          refine ⟨?_, rfl, rfl⟩
          rw [List.map_take, List.map_append, hSpPt, Lvm6.QC.bitC_map hZ2 hOne2]
          have hb02 : bitsF 0 2 = ([0, 0] : List E2) := by simp [bitsF]
          rw [hb02, List.take_of_length_le (le_of_eq hSlLen)]
    refine List.Forall₂.cons (wSingle_okN 21 (eqClaim_ok _ _ _ _ hPreEq')) ?_
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · have h02 : bitsF 0 2 = ([0, 0] : List E2) := by simp [bitsF]
      have heq := Lvm6.QC.eqBitsClaim_ok (fun M' => M' = M) (rS ++ pOut.sp.ϱm)
        (outSp.1 ++ outSp.2.2.1.ϱm) 0 2 outSp.2.2.1.cout fun M' hMM => by
          rw [hMM, List.map_append, hSpR, hSpϱm]
      simpa only [h02, List.append_assoc] using heq
    refine List.Forall₂.cons ?_ ?_
    · exact eqBitsFanG_okN 21 _ rS outSp.1 5 3 4 25 (by decide) (by rw [hSpShape.1]) _
        fun M' hMM => by rw [hMM]; exact hSpR
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · exact Lvm6.QC.laneClaim_ok _ lamL rhoP (outLk.kchal.drop 12) outLk.shift 9 (outLk.vals.getD 0 0)
        (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hLkSh⟩
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · have h0 := Lvm6.QC.laneClaim_ok (fun M' => M' = M) lamL rhoP (outLk.kchal.drop 12) outLk.shift
        (N := 25) (t := 0) (m := 5) 9 (outLk.vals.getD 1 0) (by decide) (by decide)
        fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hLkSh⟩
      simpa only [Nat.zero_add] using h0
    refine List.Forall₂.cons ?_ ?_
    · exact cM2G_okN _ (outLk.kchal.drop 12) outLk.shift _ lamL rhoP fun M' hMM => by
        rw [hMM]; exact ⟨hlamEq, hLkSh⟩
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · exact Lvm6.QC.laneClaim_ok _ lamL rhoXFull (outLk.kchal.drop 12) (outLk.shift.take 9 ++ [outLk.shift.getD 11 0])
        11 (outLk.vals.getD 3 0) (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hrhoXFullEq⟩
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · exact Lvm6.QC.laneClaim_ok _ lamL rhoXLo64 (outLk.kchal.drop 12) (outLk.shift.take 6 ++ [0, 0, 0, outLk.shift.getD 11 0])
        11 (outLk.vals.getD 4 0) (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hrhoXLo64Eq⟩
    refine List.Forall₂.cons (wSingle_okN 21 ?_) ?_
    · exact Lvm6.QC.laneClaim_ok _ lamL rhoX60_63 (outLk.kchal.drop 12) (outLk.shift.take 2 ++ [1, 1, 1, 1, 0, 0, 0, outLk.shift.getD 11 0])
        11 (outLk.vals.getD 5 0) (by decide) (by decide) fun M' hMM => by rw [hMM]; exact ⟨hlamEq, hrhoX60Eq⟩
    refine List.Forall₂.cons ?_ ?_
    · exact sflat2ClaimG_okN _ lyL lyP hSL hSP isB2Child outTy.ry hryTyLen _ rY tY pOut.isB2
        fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
    refine List.Forall₂.cons ?_ ?_
    · exact sig2ClaimG_okN _ lyL lyP hSL hSP isB2Child outTy.ry hryTyLen _ rY tY pOut.isB2
        fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
    refine List.Forall₂.cons ?_ ?_
    · exact reg2ClaimG_okN _ lyL lyP hSL hSP .com (Or.inl rfl)
        (by simpa using hComL0) (by simpa using hComP0) (by simpa using hComL1)
        isB2Child outTy.ry hryTyLen _ rY tY pOut.isB2 fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    · exact reg2ClaimG_okN _ lyL lyP hSL hSP .ks (Or.inr rfl)
        (by simpa using hKsL0) (by simpa using hKsP0) (by simpa using hKsL1)
        isB2Child outTy.ry hryTyLen _ rY tY pOut.isB2 fun M' hMM => by rw [hMM]; exact ⟨hrYEq, htYEq, hisB2⟩
  have hw0 : WAt (ℓ := 7) (fun M' => M' = M) (w₀4 clR) (wBatchGMulti cGs rp.lam) := by
    have hMA0 := hclEq ▸ hclRMA
    unfold claimOf4 at hMA0
    rw [← hCssEq] at hMA0
    have hW := wBatchGMulti_ok _ cGs (ev2 M rp.lam) rp.lam (fun M' => M' = M) hGs
      (fun M' hMM => by rw [hMM]) hMA0
    rw [hclEq]; unfold claimOf4; rw [← hCssEq]; exact hW
  -- Phase 5: openPart2Inner4 via `walk4_openPart2_afterV (isPure := true)`!
  obtain ⟨segOpen, nsFin, hAccOpen, hOffFin, hRunOpen, hOpenV⟩ :=
    walk4_openPart2_afterV hPlanP hLink hMws0 hPowLanes true ccbC gateC hGateC
      hIR (geoPure4.laneAt iO_P4) (geoPure4.laneAt (iO_P4 + 21)) (geoPure4.laneAt (iO_P4 + 21) + 14)
      (geoPure4.laneAt (iO_P4 + 24)) (geoPure4.laneAt (iO_P4 + 25)) (geoPure4.laneAt (iO_P4 + 26))
      (geoPure4.laneAt (iO_P4 + 27)) (geoPure4.laneAt (iO_P4 + 29)) (geoPure4.laneAt (iO_P4 + 44))
      (geoPure4.laneAt (iO_P4 + 44) + 2 * 517) (geoPure4.laneAt (iO_P4 + 46)) (geoPure4.laneAt (iO_P4 + 48))
      (opensPure4_t7.getD 0 default) (opensPure4_t7.getD 1 default) rfl rfl
      ho0t ho0h ho0per ho0row ho0pd ho0pd1 ho0l0 ho0lR
      ho1t ho1h ho1per ho1row ho1pd ho1pd1 ho1l0 ho1lR
      hL0d hL1d hL1ht hL1lb hLW6 ha0Hi rfl ha0Ood ha0Y ha0Pos ha0PosE ha0Lam
      ha1Rnd ha1Sc rfl ha1Pos ha1PosE ha1Sum hwEnd
      clR hclRMA rp.val hvalEq _ (fun M' => M' = M) rfl hw0 _ hOpenOk
  -- Combine all 5 phases into `afterV (progInner4 inner4Phases (if isB2Child then 2 else 1) xHdr) (valsOfNV4 π nsFin.acc) = some (.ret true)`!
  have hProgV : afterV (progInner4 inner4Phases (if isB2Child then 2 else 1) xHdr) (valsOfNV4 π nsFin.acc) = some (.ret true) := by
    have hSp4V : afterV (sponge4Pure isB2Child xHdr) (valsOfNV4 π sSp ++ valsOfNV4 π sLk) =
        some (.ret (sl, spClaims4 outSp outLk)) := by
      unfold sponge4Pure spongePhaseInner4
      rw [show valsOfNV4 π sSp ++ valsOfNV4 π sLk = valsOfNV4 π sSp ++ (valsOfNV4 π sLk ++ []) by simp,
        bind_assoc, afterV_bind_append _ houtSpV, bind_assoc, afterV_bind_append _ houtLkV]; rfl
    have hTy4V : afterV (typed4PureAt lyL lyP isB2Child xHdr) (valsOfNV4 π sTy) =
        some (.ret (ty2Claims4At lyL lyP isB2Child outTy)) := by
      unfold typed4PureAt
      have hreq : afterV (VerifierProgram.require (xHdr.accIn.1.length = phiVarsBoth)) [] = some (.ret ()) := by
        unfold VerifierProgram.require; rw [if_pos hxAccLen]; rfl
      rw [show valsOfNV4 π sTy = [] ++ (valsOfNV4 π sTy ++ []) by simp,
        afterV_bind_append _ hreq, afterV_bind_append _ houtTyV]; rfl
    have hAllVals : valsOfNV4 π nsFin.acc =
        (.cap 22 98 :: valsOfNV4 π sC1) ++ (valsOfNV4 π sSp ++ valsOfNV4 π sLk) ++
        valsOfNV4 π sTy ++ valsOfNV4 π sR ++ valsOfNV4 π segOpen := by
      rw [hAccOpen, haR, haTy, haLk, haSp, haC1, haC0, hns0]
      simp only [valsOfNV4, List.reverse_append, List.reverse_nil, List.nil_append,
        List.map_append, List.append_assoc] at hvC0 ⊢
      rw [hvC0, List.singleton_append, List.cons_append]
    rw [hAllVals]
    have hpMode : progInner4 inner4Phases (if isB2Child then 2 else 1) xHdr =
        (commit4 98 >>= fun c0 => sponge4Pure isB2Child xHdr >>= fun s =>
          typed4PureAt lyL lyP isB2Child xHdr >>= fun ty =>
          ring4 17 s.1 (c0 ++ s.2 ++ ty) >>= fun cl => open4Pure cl) := by
      rw [hLayEq.1, hLayEq.2]
      cases isB2Child <;> rfl
    rw [hpMode]
    simp only [List.append_assoc]
    rw [afterV_bind_append _ hComV,
      show valsOfNV4 π sSp ++ (valsOfNV4 π sLk ++ (valsOfNV4 π sTy ++ (valsOfNV4 π sR ++ valsOfNV4 π segOpen))) =
        (valsOfNV4 π sSp ++ valsOfNV4 π sLk) ++ (valsOfNV4 π sTy ++ (valsOfNV4 π sR ++ valsOfNV4 π segOpen)) by
        simp only [List.append_assoc],
      afterV_bind_append _ hSp4V, afterV_bind_append _ hTy4V]
    dsimp only
    rw [← List.append_assoc c0]
    rw [afterV_bind_append _ hRingV]
    exact hOpenV
  have hFTrue : guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) π nsFin.acc = true := by
    unfold guardGate4
    rw [hGuard, Bool.true_and,
      FInner4_eq_spec twin4_leaf4 (twin4_pure4_step2 hSLFull hSPFull) (twin4_pure4_rec hSLFull hSPFull)]
    unfold FInner4Spec
    rw [hu8]
    exact Lvm6.Node.replay_of_afterV _ _ hProgV
  refine ⟨nsFin, ?_⟩
  have hSing : ∀ (π' : Proof) (it : Item4) (ns : NS4) (f : NS4 → OProg Bool),
      walk4 π' levsPure4_t7 [it] ns f = stepItem4 π' levsPure4_t7 it ns f := fun _ _ _ _ => rfl
  simp only [walk4_append, hSing]
  dsimp only [π, tr]
  rw [hrC0, hrC1, hrSp, hrLk, hrTy, hrR, hRunOpen]
  simp only [OProg.runSeq]
  rw [decide_eq_true hOffFin, Bool.and_true]
  exact congrArg some hFTrue

/-- Explicit-witness `Pure4` `ChildOk4` soundness at abstract `(lyL, lyP)`: returns `ChildOk4` on the exact
concrete `(wsOfQ4 0 q, sigOfQ4 0 q)` read directly from stack `q`! -/
theorem pure4_childOk_of_wiring_at_explicit
    (hGuard : guardInner4All = true)
    {lyL lyP : Lay} (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (hLayEq : lyL = layLeaf4 ∧ lyP = layPure4)
    (hKsL0 : Lvm6.QC.RegAff (tiLeaf4At 0 lyL) .ks (tiLeaf4At 0 lyL).ksW (regsOf4 0 false lyL .ks))
    (hKsP0 : Lvm6.QC.RegAff (tiPure4Of lyL lyP) .ks (tiPure4Of lyL lyP).ksW (regsOf4 0 true lyP .ks))
    (hKsL1 : Lvm6.QC.RegAff (tiLeaf4At 1 lyL) .ks (tiLeaf4At 1 lyL).ksW (regsOf4 1 false lyL .ks))
    {vk c : Digest} {aIn : List E2} {yIn : E2} (haIn : aIn.length = phiVarsBoth)
    (hPhi : phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay aIn = yIn)
    {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 true q)
    (hpw1 : pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 11 + l) = digWordK vk l)
    (hpwAcc : ∀ j < 90, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 15 + j) =
      (((List.range 44).flatMap fun i => e2WordsFK (aIn.getD i 0)) ++ e2WordsFK yIn).getD j 0)
    (hW : WiringRelE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (zViewOf4 (tiPure4Of lyL lyP) pw q)) :
    ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planPure4_t7 true vk c
      (decode6 planPure4_t7 (wsOfQ4 0 q)) (sigOfQ4 0 q) := by
  set ti := tiPure4Of lyL lyP
  set z := zViewOf4 ti pw q
  set M := memOf ti.lay z
  have hZOne : z lyP.one = 1 := zViewOf4_one ti pw q hSP.one
  have hOkAll : Ok (ctxOf (progPure4 lyL lyP)) M (famPure4 lyL lyP) ⟨nK, 0⟩ :=
    segs_of_wiringRelE (famPure4 lyL lyP) nK 0 ti z rfl hSP.lay hSP.grd.wf hSP.grd.twinsOk hSP.grd.noE3
      hSP.asm.readd hZOne hW
  have hAuxRow : ∀ b ∈ lyP.aux, ∀ r ∈ b.rows, ARowHolds lyP z 0 r :=
    fun b hb r hr => blkRows_of_wiringRelE ti z hSP.lay hSP.grd.noE3 hZOne hW hb r hr
  have hGateK : M.k (pbC + 1) = 1 := (pub_cell_zView4 hSP.pub pw q (by decide : 1 < 2 ^ 10)).trans hpw1
  have hGateC : gateC.val M = 1 := by
    show Lvm.FE.ofK (M.k (pbC + 1)) = 1; rw [hGateK]; rfl
  have hC : digAt M.k (pbC + 7) = c := digAt_of_digWordK fun l hl => by
    have h := pub_cell_zView4 hSP.pub pw q (by omega : 7 + l < 2 ^ 10)
    rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwC l hl] at h
    simpa only [M, z, ti, Nat.add_assoc] using h
  have hVk : digAt M.k (pbC + 11) = vk := digAt_of_digWordK fun l hl => by
    have h := pub_cell_zView4 hSP.pub pw q (by omega : 11 + l < 2 ^ 10)
    rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwV l hl] at h
    simpa only [M, z, ti, Nat.add_assoc] using h
  have hOwnA : ownC44.map (ev2 M) = aIn := by
    have hflat : ∀ i < 44,
        (((List.range 44).flatMap fun k => e2WordsFK (aIn.getD k 0)) ++ e2WordsFK yIn).getD (2 * i) 0 =
          FK.ofBF64 (aIn.getD i 0).re ∧
        (((List.range 44).flatMap fun k => e2WordsFK (aIn.getD k 0)) ++ e2WordsFK yIn).getD (2 * i + 1) 0 =
          FK.ofBF64 (aIn.getD i 0).im := by
      have hflLen : ∀ n, ((List.range n).flatMap fun k => e2WordsFK (aIn.getD k 0)).length = 2 * n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [e2WordsFK]; omega
      have hflGet : ∀ n m, m < 2 * n →
          ((List.range n).flatMap fun k => e2WordsFK (aIn.getD k 0)).getD m 0 =
            if m % 2 = 0 then FK.ofBF64 (aIn.getD (m / 2) 0).re else FK.ofBF64 (aIn.getD (m / 2) 0).im := by
        intro n; induction n with
        | zero => intro _ hm; omega
        | succ n ih =>
          intro m hm
          rw [List.range_succ, List.flatMap_append]
          by_cases hlt : m < 2 * n
          · rw [List.getD_append _ _ _ _ (by rw [hflLen n]; exact hlt)]; exact ih m hlt
          · rw [List.getD_append_right _ _ _ _ (by rw [hflLen n]; omega), hflLen n]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2WordsFK]
            rcases (by omega : m = 2 * n ∨ m = 2 * n + 1) with rfl | rfl
            · simp [Nat.sub_self]
            · simp [show 2 * n + 1 - 2 * n = 1 by omega, show (2 * n + 1) / 2 = n by omega]
      intro i hi
      constructor
      · rw [List.getD_append _ _ _ _ (by rw [hflLen 44]; omega), hflGet 44 (2 * i) (by omega)]
        simp
      · rw [List.getD_append _ _ _ _ (by rw [hflLen 44]; omega), hflGet 44 (2 * i + 1) (by omega)]
        simp [show (2 * i + 1) / 2 = i by omega]
    refine List.ext_getElem (by simp [ownC44, haIn, phiVarsBoth]) fun i hi _ => ?_
    have hi44 : i < 44 := by simpa [ownC44] using hi
    have h0 : M.k (pbC + 15 + 2 * i) = FK.ofBF64 (aIn.getD i 0).re := by
      have h1 := pub_cell_zView4 hSP.pub pw q (by omega : 15 + 2 * i < 2 ^ 10)
      rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwAcc (2 * i) (by omega), (hflat i hi44).1] at h1
      simpa only [M, z, ti, Nat.add_assoc] using h1
    have h1 : M.k (pbC + 15 + 2 * i + 1) = FK.ofBF64 (aIn.getD i 0).im := by
      have h1' := pub_cell_zView4 hSP.pub pw q (by omega : 15 + (2 * i + 1) < 2 ^ 10)
      rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwAcc (2 * i + 1) (by omega), (hflat i hi44).2] at h1'
      simpa only [M, z, ti, show pbC + 15 + 2 * i + 1 = pbC + (15 + (2 * i + 1)) by omega] using h1'
    simp only [ownC44, List.getElem_map, List.getElem_range]
    change FE2.toE2 ⟨M.k (pbC + 15 + 2 * i), M.k (pbC + 15 + 2 * i + 1)⟩ = aIn[i]
    rw [h0, h1, List.getD_eq_getElem aIn 0 (by rw [haIn, phiVarsBoth]; exact hi44)]
    change (⟨(FK.ofBF64 aIn[i].re).toBF64, (FK.ofBF64 aIn[i].im).toBF64⟩ : E2) = aIn[i]
    rw [FK.toBF64_ofBF64, FK.toBF64_ofBF64]
  have hOwnY : ev2 M ownYC44 = yIn := by
    have hflLen : ((List.range 44).flatMap fun k => e2WordsFK (aIn.getD k 0)).length = 88 := by
      have : ∀ n, ((List.range n).flatMap fun k => e2WordsFK (aIn.getD k 0)).length = 2 * n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [e2WordsFK]; omega
      exact this 44
    have h0 : M.k (pbC + 15 + 88) = FK.ofBF64 yIn.re := by
      have h1 := pub_cell_zView4 hSP.pub pw q (by decide : 15 + 88 < 2 ^ 10)
      rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwAcc 88 (by decide),
        List.getD_append_right _ _ _ _ (by rw [hflLen]), hflLen] at h1
      simpa only [M, z, ti, Nat.add_assoc, e2WordsFK, Nat.sub_self, List.getD_cons_zero] using h1
    have h1 : M.k (pbC + 15 + 88 + 1) = FK.ofBF64 yIn.im := by
      have h1' := pub_cell_zView4 hSP.pub pw q (by decide : 15 + 89 < 2 ^ 10)
      rw [← Nat.add_assoc (Lvm6.QD.pubBase ti), hpwAcc 89 (by decide),
        List.getD_append_right _ _ _ _ (by rw [hflLen]; decide), hflLen] at h1'
      simpa only [M, z, ti, show pbC + 15 + 88 + 1 = pbC + (15 + 89) by decide,
        e2WordsFK, show 89 - 88 = 1 by decide, List.getD_cons_succ, List.getD_cons_zero] using h1'
    change FE2.toE2 ⟨M.k (pbC + 15 + 88), M.k (pbC + 15 + 88 + 1)⟩ = yIn
    rw [h0, h1]
    change (⟨(FK.ofBF64 yIn.re).toBF64, (FK.ofBF64 yIn.im).toBF64⟩ : E2) = yIn
    rw [FK.toBF64_ofBF64, FK.toBF64_ofBF64]
  -- 2. Stream words `ws := wsOf M` (`2^16` words, matching `STREAM_0` on `j < 2^15`!)
  set ws : List Word := wsOf M
  have hwsLen : ws.length = 2 ^ 16 := wsOf_length M
  have hMws : ∀ j < ws.length, M.k (sbC + j) = laneK ws j := fun j hj => (laneK_wsOf M (by omega)).symm
  have hMws0 : ∀ j < ws.length, M.k j = laneK ws j := fun j hj => by simpa [sbC] using hMws j hj
  have hStreamQ : ∀ j < 2 ^ 15, M.k (sbC + j) = FK.ofBF64 (q (2 ^ 15 * (10 + 0) + j)) := fun j hj =>
    stream_cell_zView4 (ti := ti) hSP.disj hSP.sflat rfl (Or.inl rfl) (fun k hk => hSP.grd.streamCells k hk) pw q hj
  -- 3. Decompose `famPure4` via `ok_bind'`
  unfold famPure4 at hOkAll
  obtain ⟨hPureEOk, hRest1, _⟩ := Lvm.QSig.ok_bind' hOkAll
  obtain ⟨hLinkOk, hRest2, _⟩ := Lvm.QSig.ok_bind' hRest1
  obtain ⟨hSigBindOk, hCcOk, _⟩ := Lvm.QSig.ok_bind' hRest2
  obtain ⟨hSigOk, _, _⟩ := Lvm.QSig.ok_bind' hSigBindOk
  -- 4. Extract `PowLanes6`, `PosBits`, `SigBitsW`, `s8Pure4Hdr`, `LaneLink4`, `PadOkB`, `SigOk`, `ChildHdr4`
  have hPlanP : plan4OkB planPure4_t7 opensPure4_t7 = true := plans4_verified.2.2.2.2.2.2.2.2.2
  have hHashedP : hashedLen6 planPure4_t7 = 158064 := plans4_verified.2.2.2.2.2.2.1
  have hNBlkP : Lvm.KSponge.nBlk (hashedLen6 planPure4_t7) = 1163 := plans4_verified.2.2.2.2.2.2.2.1
  have hSzP : hashedLen6 planPure4_t7 ≤ 8 * ws.length := by rw [hHashedP, hwsLen]; decide
  have hBitsOut := bitsOuts4 hSP.bits hAuxRow
  have hPowLanes : PowLanes6 planPure4_t7 ws :=
    powLanes4_of_rows hPlanP plans4_static_facts.2.2.2.2.2.2.2.2.2.1 hSP.pow hAuxRow hSzP
  have hPosBits := posBits_of_outs4 (fun S hS => List.mem_append_right _ hS) hBitsOut
  have hPerP : ∀ o ∈ opensPure4_t7, o.per * o.h ≤ 128 ∧ 0 < o.per := fun o ho => by
    have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.2.1 o ho
    simp only [decide_eq_true_eq] at h; exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  have hHi0P : ∀ o ∈ opensPure4_t7, 1 ≤ o.i0 ∧ o.i0 + o.t * (1 + o.path4) ≤ planPure4_t7.length := fun o ho => by
    have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.2.1 o ho
    simp only [decide_eq_true_eq] at h; exact ⟨h.1, h.2.2.2.2.2.2.2.1⟩
  have hPdBoundP : ∀ k < opensPure4_t7.length, ∀ qIdx < nDraws4 opensPure4_t7 k,
      ansLane6 planPure4_t7 ((opensPure4_t7.getD k default).pd0 + qIdx) + 2 ≤ 2 ^ 16 := by
    obtain ⟨hP2, hP0, hPtail, _, _, _⟩ := plan4OkB_full hPlanP
    have h0' : (planPure4_t7.getD 0 default).len = 7 := by rw [hP0]
    have hmod : ∀ i, 1 ≤ i → i < planPure4_t7.length → (planPure4_t7.getD i default).len % 8 = 0 :=
      fun i h1 hi => (hPtail i h1 hi).1
    intro k hk qIdx hqIdx
    have hlt : (opensPure4_t7.getD k default).pd0 + qIdx < planPure4_t7.length := by
      have h := List.all_eq_true.mp plans4_static_facts.2.2.2.2.2.2.2.1 k (List.mem_range.mpr hk)
      simp only [decide_eq_true_eq] at h; omega
    have hbd := ansLane6_bound4 h0' hP2 hmod hSzP hlt
    rw [hwsLen] at hbd; omega
  have hQIn : QIn4 planPure4_t7 opensPure4_t7 lay6Pure4 ws M :=
    qIn4_of_bits4 rfl rfl rfl rfl hGateK hSP.cst hPerP hPdBoundP hPosBits
  have hOBP : ∀ o ∈ opensPure4_t7,
      eLane6 planPure4_t7 o.i0 + posStride4 o * o.t ≤ 2 ^ lay6Pure4.m ∧
      eLane6 planPure4_t7 o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay6Pure4.m := fun o ho =>
    of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : opensPure4_t7.all (fun o =>
      decide (eLane6 planPure4_t7 o.i0 + posStride4 o * o.t ≤ 2 ^ lay6Pure4.m ∧
        eLane6 planPure4_t7 o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay6Pure4.m)) = true) o ho)
  have hCellsLt : (ctxOf (progPure4 lyL lyP)).cells .K < 2 ^ 64 - 1 := hSP.asm.cellsLt
  obtain ⟨hLink, hPad⟩ := linkProgram4_sound qOk4_pure4 hQIn (by rw [hwsLen]; decide)
    (by rw [hHashedP]) hOBP (ginj4 (max_lt hCellsLt (by decide : lay6Pure4.sb + 2 ^ lay6Pure4.m < 2 ^ 64 - 1)))
    (le_max_left _ _) (le_max_right _ _) hLinkOk.1 hLinkOk.2
  obtain ⟨hSigKS, hMd⟩ := sigKSin_and_md_of_sGood4 (copy := 0) (isB2S := true) (isB2K := true) (Or.inl rfl) hSP.ks pw hS
  have hBitsW : ∀ S ∈ sigSpecsW sigI4 (soRPure4 lyL lyP) (fun _ => noPl), ∀ x < S.n,
      ∃ wv : FK, (S.rd = true → M.k (S.wc x) = wv) ∧
        ∀ i < S.outs.length, (S.out i).Valid → M.k (S.oc i x) = ⟨(S.out i).word wv.val⟩ :=
    fun S hS x hx => hBitsOut S (List.mem_append_left _ (List.mem_append_left _ hS)) x hx
  have hs8Hdr : ∀ x < 8, ∃ wv : FK, M.k ((s8Pure4Hdr sigI4 noPl).wc x) = wv ∧
      M.k ((s8Pure4Hdr sigI4 noPl).oc 0 x) = ⟨(BOut.shl 8).word wv.val⟩ ∧
      M.k ((s8Pure4Hdr sigI4 noPl).oc 1 x) = ⟨(BOut.shr 56).word wv.val⟩ := by
    intro x hx
    obtain ⟨wv, hrd, hout⟩ := hBitsOut (s8Pure4Hdr sigI4 noPl)
      (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) x hx
    exact ⟨wv, hrd rfl, hout 0 (by decide) (by unfold s8Pure4Hdr BSpec.out BOut.Valid; simp),
      hout 1 (by decide) (by unfold s8Pure4Hdr BSpec.out BOut.Valid; simp)⟩
  change Ok (ctxOf (progPure4 lyL lyP)) M (qsigPure4 sigI4 sbC) (pSPure4 lyL lyP) at hSigOk
  obtain ⟨hSigOkRaw, hCL, hVkEq, hHdrPairs, hMagic, hMode12, hN0⟩ :=
    qsigPure4_full_sound (so := soRPure4 lyL lyP) (by decide) hSigOk hGateK hSigKS rfl hBitsW hs8Hdr pow_inj1024
  have hTrDig : digAt M.k sigI4.md = traceDigest (decode6 planPure4_t7 ws) := by
    have hB : Lvm.KSponge.nBlk (hashedLen6 planPure4_t7) = if (0 : ℕ) = 0 then B0Of true else 1590 := by
      rw [hNBlkP]; simp [B0Of]
    have hBK : Lvm.KSponge.nBlk (hashedLen6 planPure4_t7) = if (0 : ℕ) = 0 then (if true then 1163 else 1590) else 1590 := by
      rw [hNBlkP]; simp
    exact traceDigest_of_sGood4 (copy := 0) (Or.inl rfl) hS hPlanP plans4_static_facts.2.1
      plans4_static_facts.2.2.2.1 hHi0P hLink hPad hB hBK hStreamQ hMd
  have hSigOk' : SigOk vk (traceDigest (decode6 planPure4_t7 ws)) (sigAt' M.k sigI4.sg) = true := by
    rw [← hVk, ← hTrDig]; exact hSigOkRaw
  have hP1 : planPure4_t7.getD 1 default = ⟨.fs 0 0, 32 + hdrLen4 44⟩ := pure4_phase_lanes.1
  have hPLen : planPure4_t7.length ≤ Lvm.T.qVlvm := pure4_phase_lanes.2.1
  have hHdr : ChildHdr4 true vk c (decode6 planPure4_t7 ws) := by
    obtain ⟨hP2, hP0, _, _, _, _⟩ := plan4OkB_full hPlanP
    have h152 : 152 ≤ (planPure4_t7.getD 1 default).len := by rw [hP1]; unfold hdrLen4; decide
    have hB1 : 56 + (planPure4_t7.getD 1 default).len ≤ (wordsBytes ws).length := by
      rw [hP1, wordsBytes_length, hwsLen]; unfold hdrLen4; decide
    have hch := childHdr4_pure4 (by rw [hP0]) hP2 h152 hB1
      (fun j hj => hMws j (by rw [hwsLen]; omega)) hHdrPairs hMagic hMode12 hN0 hVkEq hCL
    rw [show digAt M.k sigI4.vk = vk from hVk, show digAt M.k sigI4.cL = c from hC] at hch
    exact hch
  obtain ⟨isB2Child, hbChild⟩ : ∃ isB2Child : Bool, M.k (sbC + Lvm6.Q.hdrW 1) = w64 (if isB2Child then 2 else 1) := by
    rcases hMode12 with h1 | h2
    · exact ⟨false, h1⟩
    · exact ⟨true, h2⟩
  obtain ⟨_, hH, hCp, hVkW, hAccW, hainEq, hyInEq, _⟩ :=
    hdr4OfProof_pure4_eq hPlanP hP1 hLink.size hMws0 hbChild
  obtain ⟨hisB2, hSpRuns, hLkRuns, hTyRunsFn⟩ := hsA_of_ok
    (pure4E_har lyL lyP isB2Child (hdr4OfProof (reassemble4 planPure4_t7 (decode6 planPure4_t7 ws)))
      ainC44 yInC44 ownC44 ownYC44 (by simp [ainC44, phiVarsBoth]) (by simp [ownC44, phiVarsBoth])
      gateC hGateC hbChild hH hCp hVkW (fun _ => hAccW)) hPureEOk
  have hTyRuns := hTyRunsFn (by rw [hOwnA, hOwnY]; exact hPhi)
  rw [hainEq, hyInEq] at hTyRuns
  have hReplay := pure4_replay_of_ok hGuard hSL hSP hKsL0 hKsP0 hKsL1 hPlanP hLink hMws0 hPowLanes hGateC hHdr
    isB2Child hbChild _ hisB2 hSpRuns hLkRuns hTyRuns hLayEq _ hCcOk
  have hCh : ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planPure4_t7 true vk c
      (decode6 planPure4_t7 ws) (sigAt' M.k sigI4.sg) :=
    ⟨hHdr, reassemble4_size_lt hLink.size (by rw [hHashedP]; decide),
      by rw [decode6_length]; exact hPLen, tr_caps_of_plan hPlanP hLink.size,
      hReplay, hSigOk'⟩
  have hdecEq : decode6 planPure4_t7 ws = decode6 planPure4_t7 (wsOfQ4 0 q) :=
    decode6_eq_wsOfQ4 (by rw [hHashedP]; decide) hStreamQ
  have hsigEq : sigAt' M.k sigI4.sg = sigOfQ4 0 q :=
    sigAt'_eq_sigOfQ4 fun j hj =>
      sigma_cell_zView4 (ti := ti) hSP.disj hSP.sigma rfl (fun k hk => hSP.grd.sigCells k hk) pw q (by omega)
  rwa [hdecEq, hsigEq] at hCh

theorem pure4_childOk_of_wiring_at
    (hGuard : guardInner4All = true)
    {lyL lyP : Lay} (hSL : StaticOkLeaf4At lyL) (hSP : StaticOkPure4At lyL lyP)
    (hLayEq : lyL = layLeaf4 ∧ lyP = layPure4)
    (hKsL0 : Lvm6.QC.RegAff (tiLeaf4At 0 lyL) .ks (tiLeaf4At 0 lyL).ksW (regsOf4 0 false lyL .ks))
    (hKsP0 : Lvm6.QC.RegAff (tiPure4Of lyL lyP) .ks (tiPure4Of lyL lyP).ksW (regsOf4 0 true lyP .ks))
    (hKsL1 : Lvm6.QC.RegAff (tiLeaf4At 1 lyL) .ks (tiLeaf4At 1 lyL).ksW (regsOf4 1 false lyL .ks))
    {vk c : Digest} {aIn : List E2} {yIn : E2} (haIn : aIn.length = phiVarsBoth)
    (hPhi : phiBothE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (tiLeaf4Of lyL).Q (tiLeaf4Of lyL).lay aIn = yIn)
    {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 true q)
    (hpw1 : pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 11 + l) = digWordK vk l)
    (hpwAcc : ∀ j < 90, pw (Lvm6.QD.pubBase (tiPure4Of lyL lyP) + 15 + j) =
      (((List.range 44).flatMap fun i => e2WordsFK (aIn.getD i 0)) ++ e2WordsFK yIn).getD j 0)
    (hW : WiringRelE (tiPure4Of lyL lyP).Q (tiPure4Of lyL lyP).lay (zViewOf4 (tiPure4Of lyL lyP) pw q)) :
    ∃ (ws : List Word) (σ : Sig),
      ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planPure4_t7 true vk c
        (decode6 planPure4_t7 ws) σ :=
  ⟨wsOfQ4 0 q, sigOfQ4 0 q,
    pure4_childOk_of_wiring_at_explicit hGuard hSL hSP hLayEq hKsL0 hKsP0 hKsL1 haIn hPhi hS hpw1 hpwC hpwV hpwAcc hW⟩

/-- Abstract KS region-affinity runtime guard over `(lyL, lyP)` (so hex layouts are NEVER unfolded in proofs!). -/
def ksRegAffInner4BAt (lyL lyP : Lay) : Bool :=
  Lvm6.Node.Dep.regAffB (tiLeaf4At 0 lyL) .ks (tiLeaf4At 0 lyL).ksW (regsOf4 0 false lyL .ks) &&
  Lvm6.Node.Dep.regAffB (tiLeaf4At 1 lyL) .ks (tiLeaf4At 1 lyL).ksW (regsOf4 1 false lyL .ks) &&
  Lvm6.Node.Dep.regAffB (tiPure4Of lyL lyP) .ks (tiPure4Of lyL lyP).ksW (regsOf4 0 true lyP .ks)

theorem ksRegAffInner4BAt_sound (lyL lyP : Lay) (h : ksRegAffInner4BAt lyL lyP = true) :
    Lvm6.QC.RegAff (tiLeaf4At 0 lyL) .ks (tiLeaf4At 0 lyL).ksW (regsOf4 0 false lyL .ks) ∧
    Lvm6.QC.RegAff (tiLeaf4At 1 lyL) .ks (tiLeaf4At 1 lyL).ksW (regsOf4 1 false lyL .ks) ∧
    Lvm6.QC.RegAff (tiPure4Of lyL lyP) .ks (tiPure4Of lyL lyP).ksW (regsOf4 0 true lyP .ks) := by
  simp only [ksRegAffInner4BAt, Bool.and_eq_true] at h
  exact ⟨Lvm6.Node.Dep.regAffB_sound h.1.1, Lvm6.Node.Dep.regAffB_sound h.1.2, Lvm6.Node.Dep.regAffB_sound h.2⟩

/-- Runtime-checked KS region-affinity guard for all 3 deployed `Pure4` copies
(`Copy 0 Leaf4`, `Copy 1 Leaf4`, `Copy 0 Pure4`). Evaluated once as a memoized CAF (`= true`). -/
def ksRegAffInner4B : Bool := ksRegAffInner4BAt layLeaf4 layPure4

theorem ksRegAffInner4B_sound (h : ksRegAffInner4B = true) :
    Lvm6.QC.RegAff (tiLeaf4At 0 layLeaf4) .ks (tiLeaf4At 0 layLeaf4).ksW (regsOf4 0 false layLeaf4 .ks) ∧
    Lvm6.QC.RegAff (tiLeaf4At 1 layLeaf4) .ks (tiLeaf4At 1 layLeaf4).ksW (regsOf4 1 false layLeaf4 .ks) ∧
    Lvm6.QC.RegAff (tiPure4Of layLeaf4 layPure4) .ks (tiPure4Of layLeaf4 layPure4).ksW (regsOf4 0 true layPure4 .ks) :=
  ksRegAffInner4BAt_sound layLeaf4 layPure4 h

private theorem tiPure4_eq_of : tiPure4 = tiPure4Of layLeaf4 layPure4 := rfl
private theorem qCopy0_false (QP QL : Program) : qCopy0 QP QL false = QL := rfl
private theorem qCopy0_true (QP QL : Program) : qCopy0 QP QL true = QP := rfl
private theorem layCopy0_false (layP layL : Lay) : layCopy0 layP layL false = layL := rfl
private theorem layCopy0_true (layP layL : Lay) : layCopy0 layP layL true = layP := rfl

/-- Deployed explicit-witness specialization of `pure4_childOk_of_wiring_at_explicit` to `(layLeaf4, layPure4)`. -/
theorem pure4_childOk_of_wiring_explicit
    (hGuard : guardInner4All = true) (hKsAff : ksRegAffInner4B = true)
    {vk c : Digest} {aIn : List E2} {yIn : E2} (haIn : aIn.length = phiVarsBoth)
    (hPhi : phiBothE tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay aIn = yIn)
    {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 true q)
    (hpw1 : pw (Lvm6.QD.pubBase tiPure4 + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase tiPure4 + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase tiPure4 + 11 + l) = digWordK vk l)
    (hpwAcc : ∀ j < 90, pw (Lvm6.QD.pubBase tiPure4 + 15 + j) =
      (((List.range 44).flatMap fun i => e2WordsFK (aIn.getD i 0)) ++ e2WordsFK yIn).getD j 0)
    (hW : WiringRelE tiPure4.Q tiPure4.lay (zViewOf4 tiPure4 pw q)) :
    ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planPure4_t7 true vk c
      (decode6 planPure4_t7 (wsOfQ4 0 q)) (sigOfQ4 0 q) := by
  rw [tiPure4_eq_of] at hPhi hpw1 hpwC hpwV hpwAcc hW
  rw [tiLeaf4_eq_of] at hPhi
  obtain ⟨hSL, hSP, _, _⟩ := guardInner4All_ok hGuard
  obtain ⟨hKsL0, hKsL1, hKsP0⟩ := ksRegAffInner4B_sound hKsAff
  exact pure4_childOk_of_wiring_at_explicit hGuard hSL hSP ⟨rfl, rfl⟩ hKsL0 hKsP0 hKsL1 haIn hPhi hS hpw1 hpwC hpwV hpwAcc hW

/-- Deployed specialization of `pure4_childOk_of_wiring_at` to `(layLeaf4, layPure4)`. -/
theorem pure4_childOk_of_wiring
    (hGuard : guardInner4All = true) (hKsAff : ksRegAffInner4B = true)
    {vk c : Digest} {aIn : List E2} {yIn : E2} (haIn : aIn.length = phiVarsBoth)
    (hPhi : phiBothE tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay aIn = yIn)
    {pw : ℕ → FK} {q : Stack}
    (hS : SGoodInner4 true q)
    (hpw1 : pw (Lvm6.QD.pubBase tiPure4 + 1) = 1)
    (hpwC : ∀ l < 4, pw (Lvm6.QD.pubBase tiPure4 + 7 + l) = digWordK c l)
    (hpwV : ∀ l < 4, pw (Lvm6.QD.pubBase tiPure4 + 11 + l) = digWordK vk l)
    (hpwAcc : ∀ j < 90, pw (Lvm6.QD.pubBase tiPure4 + 15 + j) =
      (((List.range 44).flatMap fun i => e2WordsFK (aIn.getD i 0)) ++ e2WordsFK yIn).getD j 0)
    (hW : WiringRelE tiPure4.Q tiPure4.lay (zViewOf4 tiPure4 pw q)) :
    ∃ (ws : List Word) (σ : Sig),
      ChildOk4 (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) planPure4_t7 true vk c
        (decode6 planPure4_t7 ws) σ := by
  rw [tiPure4_eq_of] at hPhi hpw1 hpwC hpwV hpwAcc hW
  rw [tiLeaf4_eq_of] at hPhi
  obtain ⟨hSL, hSP, _, _⟩ := guardInner4All_ok hGuard
  obtain ⟨hKsL0, hKsL1, hKsP0⟩ := ksRegAffInner4B_sound hKsAff
  exact pure4_childOk_of_wiring_at hGuard hSL hSP ⟨rfl, rfl⟩ hKsL0 hKsP0 hKsL1 haIn hPhi hS hpw1 hpwC hpwV hpwAcc hW

/-! ## 5. Concrete `VInner4` `RecursionFast.KS` Exports & Top-Level Milestone Theorem -/

/-- **Concrete fast executable `VInner4` transcript verifier (`FInner4Concrete`)**:
checks the memoized KS region-affinity startup guard `ksRegAffInner4B` and dispatches
`FInner4 fLeaf4Concrete fPure4Concrete` (`phiFastLeaf4G` for `b = 0`, `inner4PhiBothG` for `b ∈ {1, 2}`). -/
def FInner4Concrete (π : ByteArray) (acc : List NV4) : Bool :=
  ksRegAffInner4B && FInner4 fLeaf4Concrete fPure4Concrete π acc

/-- **Concrete recursive child-proof acceptance predicate (`VInner4Acc`)** for `RecursionFast.Rel`. -/
def VInner4Acc (vk c : Digest) (p : Signed) : Bool :=
  Lvm.T.accWith vk p (fun _ => VInner4Fast (guardGate4 FInner4Concrete) vk c p.π)

/-- **Concrete witness extractor (`extInner4Rel`)** for `RecursionFast.KS (RecursionFast.Rel (VInner4Acc vk))`. -/
noncomputable def extInner4Rel (vk c : Digest) (π : Proof) (_L : Log) : Option Wit :=
  letI := Classical.dec
  if h : ∃ w : Wit, Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8) w then
    some (Classical.choose h)
  else none

private theorem guardGate4_FInner4Concrete_eq (hKs : ksRegAffInner4B = true) :
    guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
  funext π acc
  simp [guardGate4, FInner4Concrete, hKs]

private inductive AllLeavesFalse4 : OProg Bool → Prop where
  | ret : AllLeavesFalse4 (.ret false)
  | query (q : ByteArray) (k : Digest → OProg Bool) :
      (∀ a, AllLeavesFalse4 (k a)) → AllLeavesFalse4 (.query q k)

private theorem AllLeavesFalse4.runLog_ne_true {p : OProg Bool} (h : AllLeavesFalse4 p) :
    ∀ {L : Log}, p.runLog L ≠ some true := by
  induction h with
  | ret => intro _; simp [OProg.runLog]
  | query q k _ ih =>
    intro L; simp only [OProg.runLog]
    cases hfind : L.find? (fun e => decide (e.1 = q)) with
    | none => simp
    | some e => exact ih e.2

private theorem allLeavesFalse4_absorbCapChunks4 (π : ByteArray) :
    ∀ (rem : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ st' o, AllLeavesFalse4 (k st' o)) → AllLeavesFalse4 (absorbCapChunks4 π rem st off k)
  | 0, st, off, k, hk => hk st off
  | rem + 1, st, off, k, hk => by
    unfold absorbCapChunks4; dsimp only; split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse4_absorbCapChunks4 π rem a (off + 32 * capChunkRoots4) k hk

private theorem allLeavesFalse4_climbN4W (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ d' o, AllLeavesFalse4 (k d' o)) → AllLeavesFalse4 (climbN4W π rem d q off k)
  | 0, d, _, off, k, hk => hk d off
  | rem + 1, d, q, off, k, hk => by
    unfold climbN4W; split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse4_climbN4W π rem a (q / 4) (off + 96) k hk

private theorem allLeavesFalse4_openN4W (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (∀ o os, AllLeavesFalse4 (k o os)) → AllLeavesFalse4 (openN4W π co ht lv lb ps off k)
  | [], off, k, hk => hk off []
  | p :: ps, off, k, hk => by
    unfold openN4W; split
    · exact .ret
    · exact .query _ _ fun d₀ =>
        allLeavesFalse4_climbN4W π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) _ fun top off' => by
          split
          · exact allLeavesFalse4_openN4W π co ht lv lb ps off' _ fun off'' os => hk off'' (off :: os)
          · exact .ret

private theorem allLeavesFalse4_posRest4 (π : ByteArray) (ht : ℕ) :
    ∀ (cs : List ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse4 (k ns')) → AllLeavesFalse4 (posRest4 π ht cs ns k)
  | [], ns, k, hk => hk ns
  | c :: cs, ns, k, hk => by
    unfold posRest4; split
    · exact .query _ _ fun a => allLeavesFalse4_posRest4 π ht cs _ k hk
    · exact .ret

private theorem allLeavesFalse4_rdStep4 (π : ByteArray) (w : ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse4 (k ns')) :
    AllLeavesFalse4 (rdStep4 π w ns k) := by
  unfold rdStep4; split
  · exact .ret
  · exact hk _

private theorem allLeavesFalse4_drawStep4 (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse4 (k ns')) :
    AllLeavesFalse4 (drawStep4 chk upd ns k) := by
  unfold drawStep4; split
  · exact .query _ _ fun a => by dsimp only; split; exact hk _; exact .ret
  · exact .ret

private theorem allLeavesFalse4_repStep4 (f : NStep4)
    (hf : ∀ ns k, (∀ ns', AllLeavesFalse4 (k ns')) → AllLeavesFalse4 (f ns k)) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse4 (k ns')) → AllLeavesFalse4 (repStep4 f m ns k)
  | 0, ns, _k, hk => hk ns
  | m + 1, ns, k, hk => hf ns _ fun ns' => allLeavesFalse4_repStep4 f hf m ns' k hk

private theorem allLeavesFalse4_stepItem4 (π : ByteArray) (L : List Lev4) (it : Item4) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse4 (k ns')) :
    AllLeavesFalse4 (stepItem4 π L it ns k) := by
  cases it with
  | E m => exact allLeavesFalse4_repStep4 _ (allLeavesFalse4_rdStep4 π 16) m ns k hk
  | K m => exact allLeavesFalse4_repStep4 _ (allLeavesFalse4_rdStep4 π 8) m ns k hk
  | cap4 i =>
    unfold stepItem4; dsimp only; split
    · exact .ret
    · exact allLeavesFalse4_absorbCapChunks4 π capChunkCount4 ns.st ns.off _ fun _ _ => hk _
  | G g =>
    exact allLeavesFalse4_rdStep4 π 8 ns _ fun ns' => allLeavesFalse4_drawStep4 (Lvm6.V.pw g) Lvm6.V.keepPs ns' k hk
  | D m => exact allLeavesFalse4_repStep4 _ (allLeavesFalse4_drawStep4 Lvm6.V.tt Lvm6.V.keepPs) m ns k hk
  | B => exact allLeavesFalse4_drawStep4 Lvm6.V.tt Lvm6.V.keepPs ns k hk
  | pos i g =>
    unfold stepItem4; dsimp only
    exact allLeavesFalse4_rdStep4 π 8 _ _ fun ns' =>
      allLeavesFalse4_drawStep4 (Lvm6.V.pw g) _ ns' _ fun ns'' => allLeavesFalse4_posRest4 π _ _ ns'' k hk
  | open4 i =>
    unfold stepItem4; dsimp only
    cases ns.caps[i]? with
    | none => exact .ret
    | some c =>
      rcases c with ⟨co, ht, lv, lb⟩
      dsimp only; split
      · exact allLeavesFalse4_openN4W π co ht lv lb ns.ps ns.off _ fun _ _ => hk _
      · exact .ret

private theorem allLeavesFalse4_walk4 (π : ByteArray) (L : List Lev4) :
    ∀ (s : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse4 (k ns')) → AllLeavesFalse4 (walk4 π L s ns k)
  | [], ns, _k, hk => hk ns
  | it :: r, ns, k, hk =>
    allLeavesFalse4_stepItem4 π L it ns _ fun ns' => allLeavesFalse4_walk4 π L r ns' k hk

private theorem ksRegAffInner4B_of_accept {vk c : Digest} {π : Proof} {L : Log}
    (h : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true) :
    ksRegAffInner4B = true := by
  by_contra hf
  have hfalse : ksRegAffInner4B = false := Bool.eq_false_iff.mpr hf
  have hleaf : AllLeavesFalse4 (VInner4Fast (guardGate4 FInner4Concrete) vk c π) := by
    unfold VInner4Fast; dsimp only
    by_cases h16 : π.size < 16
    · simp only [h16, ↓reduceIte]; exact .ret
    · simp only [h16, ↓reduceIte]
      set hlen := if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44
      by_cases hsz : π.size < hlen
      · simp only [hsz, ↓reduceIte]; exact .ret
      · simp only [hsz, ↓reduceIte]
        cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 hlen)
        · simp only [Bool.not_false, ↓reduceIte]; exact .ret
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine .query _ _ fun _ => .query _ _ fun _ => ?_
          have hfin : ∀ ns' : NS4, AllLeavesFalse4 (.ret (guardGate4 FInner4Concrete π ns'.acc && decide (π.size ≤ ns'.off))) :=
            fun ns' => by simp only [guardGate4, FInner4Concrete, hfalse, Bool.false_and, Bool.and_false]; exact .ret
          by_cases hb0 : (Lvm.u64At π 8 == 0) = true
          · simp only [ite_eq_left hb0]; exact allLeavesFalse4_walk4 π _ _ _ _ hfin
          · simp only [ite_eq_right hb0]
            by_cases hb12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true
            · simp only [ite_eq_left hb12]; exact allLeavesFalse4_walk4 π _ _ _ _ hfin
            · simp only [ite_eq_right hb12]; exact .ret
  exact hleaf.runLog_ne_true h

/-- Helper: extract witness from `extInner4Rel` whenever any `Inner4ModeWitness` exists. -/
private theorem extInner4Rel_of_exists {vk c : Digest} {π : Proof} {L : Log}
    (hex : ∃ w : Wit, Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8) w) :
    ∃ w, extInner4Rel vk c π L = some w ∧
      Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8) w := by
  classical
  refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
  unfold extInner4Rel
  simp only [dif_pos hex]

/-- Helper: decode `hdrOkWith4 = true` into statement/header equalities for all 3 modes (`b ∈ {0, 1, 2}`). -/
private theorem hdrOkWith4_elim {vk c : Digest} {hdr : ByteArray}
    (hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c hdr = true) :
    Lvm.digestAt hdr 88 = vk ∧
    (Lvm.u64At hdr 8 = 0 →
      Lvm.u64At hdr 16 = 2 ^ 17 ∧ Lvm.digestAt hdr 56 = Lvm.zeroDigest ∧
      c = leafStmt (Lvm.digestAt hdr 24) (2 ^ 17)) ∧
    ((Lvm.u64At hdr 8 = 1 ∨ Lvm.u64At hdr 8 = 2) →
      Lvm.u64At hdr 16 = 0 ∧ c = nodeStmt (Lvm.digestAt hdr 56) (Lvm.digestAt hdr 24)) := by
  unfold hdrOkWith4 at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
  obtain ⟨⟨_, hvk⟩, hmode⟩ := hhdr
  refine ⟨hvk, fun hb0 => ?_, fun hb12 => ?_⟩
  · simp only [hb0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hmode
    exact ⟨hmode.1, hmode.2.1, hmode.1 ▸ hmode.2.2⟩
  · rcases hb12 with hb1 | hb2
    · simp only [hb1, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Bool.true_or, decide_eq_true_eq] at hmode
      exact hmode
    · simp only [hb2, show (2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, Bool.or_true, decide_eq_true_eq] at hmode
      exact hmode

private theorem u64At_extract_8 {π : Proof} {n : ℕ} (hn : 16 ≤ n) (hsz : n ≤ π.size) :
    Lvm.u64At (π.extract 0 n) 8 = Lvm.u64At π 8 := by
  show (Lvm.laneAt (π.extract 0 n) 8).toNat = (Lvm.laneAt π 8).toNat
  rw [Lvm.VEq.toNat_laneAt, Lvm.VEq.toNat_laneAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 8 + i.val < n := by omega
  have h1 : (π.extract 0 n).size = n := by simp [ByteArray.size_extract, hsz]
  have hget : ∀ (b : ByteArray) (k : ℕ) (hk : k < b.size), b.get! k = b[k]'hk := fun b k hk => by
    change b.data.getD k 0 = b.data[k]'hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
  rw [hget (π.extract 0 n) (8 + i.val) (by rw [h1]; exact hi), hget π (8 + i.val) (by omega),
    ByteArray.getElem_extract]
  simp

private theorem z2Of4_0_false (lyL lyP : Lay) (x : Hdr4) (q : Stack) :
    z2Of4 lyL lyP false x q 0 =
      zViewOf4 (tiLeaf4At 0 lyL) (pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 lyL))) q := rfl

private theorem z2Of4_0_true (lyL lyP : Lay) (x : Hdr4) (q : Stack) :
    z2Of4 lyL lyP true x q 0 =
      zViewOf4 (tiPure4Of lyL lyP) (pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiPure4Of lyL lyP))) q := rfl

private theorem z2Of4_1 (lyL lyP : Lay) (isB2 : Bool) (x : Hdr4) (q : Stack) :
    z2Of4 lyL lyP isB2 x q 1 =
      zViewOf4 (tiLeaf4At 1 lyL) (pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 lyL))) q := rfl

private theorem hdr4OfProof_digests (π : Proof) :
    (hdr4OfProof π).h = Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24 ∧
    (hdr4OfProof π).c' = Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 56 ∧
    (hdr4OfProof π).vk = Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 88 := by
  have hrdD : ∀ (b : ByteArray) (o : ℕ), Lvm6.rdD (Lvm.Replay.bl b) o = Lvm.digestAt b o := fun b o => by
    apply Vector.ext; intro i hi
    simp only [Lvm6.rdD, Lvm.FS.dg, Lvm.digestAt, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, Lvm.Replay.get!_bl]
  unfold hdr4OfProof hdrView4 modeHdrLen4
  split_ifs <;> exact ⟨hrdD _ 24, hrdD _ 56, hrdD _ 88⟩

/-- **Complete Milestone B3-4 `Inner4B34Obligations` bundle for `VInner4Fast (guardGate4 FInner4Concrete) vk`**. -/
noncomputable def inner4B34Obligations (vk : Digest) :
    Inner4B34Obligations (VInner4Acc vk) FInner4Concrete (extInner4Rel vk) vk ε4_nn where
  μI    := μI_inner4
  empty := μI_inner4_empty
  step  := fun L q hlen hnb hμ hq => μI_inner4_step L q hlen hnb hμ hq
  leafCase := fun L c π _ hnb hμ _ hhdr hb0 hacc => by
    have hKs : ksRegAffInner4B = true := ksRegAffInner4B_of_accept hacc
    have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
      rwa [guardGate4_FInner4Concrete_eq hKs] at hacc
    obtain ⟨_, hszM, _, _, _⟩ := VInner4Fast_guardGate_accept hacc'
    obtain ⟨_, _, _, _, hEv, hExt⟩ := μI_inner4_extract hnb hμ hacc'
    have hml : modeHdrLen4 π = hdrLen4 43 := by simp [modeHdrLen4, hb0]
    rw [hb0] at hExt
    obtain ⟨q, -, hTreeOk⟩ := hExt
    have hroot : dataRoot (Lvm6.blocksOfAt 17 q) = (hdr4OfProof π).h := Lvm6.K.treeOkG_sound hTreeOk
    have hlenB : (Lvm6.blocksOfAt 17 q).length = 2 ^ 17 := by simp [Lvm6.blocksOfAt]
    have hu8H : Lvm.u64At (π.extract 0 (hdrLen4 43)) 8 = 0 := by
      rw [u64At_extract_8 (by unfold hdrLen4; decide) (hml ▸ hszM), hb0]
    have hCStmt := ((hdrOkWith4_elim hhdr).2.1 hu8H).2.2
    have hxH : (hdr4OfProof π).h = Lvm.digestAt (π.extract 0 (hdrLen4 43)) 24 := by
      simpa [hml] using (hdr4OfProof_digests π).1
    have hW : Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8)
        (.leaf (Lvm6.blocksOfAt 17 q)) := by
      rw [hml, hb0]
      exact ⟨hlenB, by rw [hlenB]; unfold leafCap; decide, hroot.trans hxH,
        by rw [hroot, hxH, hlenB]; exact hCStmt⟩
    obtain ⟨w, hE, hMw⟩ := extInner4Rel_of_exists ⟨_, hW⟩
    rw [hml, hb0] at hMw
    exact ⟨w, hE, hMw⟩
  step2Case := fun L c π _ hnb hμ _ _ hhdr hb1 hacc => by
    have hKs : ksRegAffInner4B = true := ksRegAffInner4B_of_accept hacc
    have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
      rwa [guardGate4_FInner4Concrete_eq hKs] at hacc
    obtain ⟨_, hszM, _, _, hGuard⟩ := VInner4Fast_guardGate_accept hacc'
    obtain ⟨_, _, _, _, hEv, hExt⟩ := μI_inner4_extract hnb hμ hacc'
    have hml : modeHdrLen4 π = hdrLen4 44 := by simp [modeHdrLen4, hb1]
    rw [hb1] at hExt
    obtain ⟨q, -, hS, hT⟩ := hExt
    set x := hdr4OfProof π
    have hu8H : Lvm.u64At (π.extract 0 (hdrLen4 44)) 8 = 1 := by
      rw [u64At_extract_8 (by unfold hdrLen4; decide) (hml ▸ hszM), hb1]
    obtain ⟨hvkH, -, hNode⟩ := hdrOkWith4_elim hhdr
    have hCStmt : c = nodeStmt (Lvm.digestAt (π.extract 0 (hdrLen4 44)) 56) (Lvm.digestAt (π.extract 0 (hdrLen4 44)) 24) :=
      (hNode (Or.inl hu8H)).2
    have hxH : x.h = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 24 := by simpa [hml] using (hdr4OfProof_digests π).1
    have hxCp : x.c' = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 56 := by simpa [hml] using (hdr4OfProof_digests π).2.1
    have hxVk : x.vk = vk := by rw [show x.vk = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 88 by simpa [hml] using (hdr4OfProof_digests π).2.2, hvkH]
    -- Copy 0 (`Leaf4`, `c'`) & Copy 1 (`Leaf4`, `h`) via `leaf4_childOk_of_wiring`!
    obtain ⟨hW0, hW1, -⟩ := hT
    rw [qCopy0_false, layCopy0_false, z2Of4_0_false] at hW0
    rw [z2Of4_1] at hW1
    have hpw0_1 : pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 1) = 1 := by unfold pwCopy0; rw [ite_eq_left rfl]
    have hpw0_C : ∀ l < 4, pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 7 + l) = digWordK x.c' l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_left (by omega), show Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 7) = l by omega]
    have hpw0_V : ∀ l < 4, pwCopy0 false x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 0 layLeaf4) + 11) = l by omega, hxVk]
    obtain ⟨ws0, σ0, hCh0⟩ := leaf4_childOk_of_wiring (copy := 0) (isB2 := false) (Or.inl rfl) hGuard hS
      (fun _ => rfl) hpw0_1 hpw0_C hpw0_V hW0
    have hpw1_1 : pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 1) = 1 := by unfold pwCopy1; rw [ite_eq_left rfl]
    have hpw1_C : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l) = digWordK x.h l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_left (by omega), show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7) = l by omega]
    have hpw1_V : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11) = l by omega, hxVk]
    obtain ⟨ws1, σ1, hCh1⟩ := leaf4_childOk_of_wiring (copy := 1) (isB2 := false) (Or.inr rfl) hGuard hS
      (fun hc => by omega) hpw1_1 hpw1_C hpw1_V hW1
    rw [← guardGate4_FInner4Concrete_eq hKs] at hCh0 hCh1
    have hAcc0 : VInner4Acc vk x.c' ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws0), decode6 planLeaf4_t8 ws0, σ0⟩ = true :=
      accWith_VInner4Fast_of_childOk4 hCh0
    have hAcc1 : VInner4Acc vk x.h ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws1), decode6 planLeaf4_t8 ws1, σ1⟩ = true :=
      accWith_VInner4Fast_of_childOk4 hCh1
    have hW : Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8)
        (.node x.c' x.h
          ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws0), decode6 planLeaf4_t8 ws0, σ0⟩
          ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws1), decode6 planLeaf4_t8 ws1, σ1⟩) := by
      rw [hml, hb1]
      exact ⟨hxCp, hxH, by rw [hxCp, hxH]; exact hCStmt, hAcc0, hAcc1⟩
    obtain ⟨w, hE, hMw⟩ := extInner4Rel_of_exists ⟨_, hW⟩
    rw [hml, hb1] at hMw
    exact ⟨w, hE, hMw⟩
  recCase := fun L c π _ hnb hμ _ _ hhdr hb2 hacc => by
    have hKs : ksRegAffInner4B = true := ksRegAffInner4B_of_accept hacc
    have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
      rwa [guardGate4_FInner4Concrete_eq hKs] at hacc
    obtain ⟨_, hszM, _, _, hGuard⟩ := VInner4Fast_guardGate_accept hacc'
    obtain ⟨_, _, _, _, hEv, hExt⟩ := μI_inner4_extract hnb hμ hacc'
    have hml : modeHdrLen4 π = hdrLen4 44 := by simp [modeHdrLen4, hb2]
    rw [hb2] at hExt
    obtain ⟨q, -, hS, hT⟩ := hExt
    set x := hdr4OfProof π
    have hu8H : Lvm.u64At (π.extract 0 (hdrLen4 44)) 8 = 2 := by
      rw [u64At_extract_8 (by unfold hdrLen4; decide) (hml ▸ hszM), hb2]
    obtain ⟨hvkH, -, hNode⟩ := hdrOkWith4_elim hhdr
    have hCStmt : c = nodeStmt (Lvm.digestAt (π.extract 0 (hdrLen4 44)) 56) (Lvm.digestAt (π.extract 0 (hdrLen4 44)) 24) :=
      (hNode (Or.inr hu8H)).2
    have hxH : x.h = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 24 := by simpa [hml] using (hdr4OfProof_digests π).1
    have hxCp : x.c' = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 56 := by simpa [hml] using (hdr4OfProof_digests π).2.1
    have hxVk : x.vk = vk := by rw [show x.vk = Lvm.digestAt (π.extract 0 (hdrLen4 44)) 88 by simpa [hml] using (hdr4OfProof_digests π).2.2, hvkH]
    have hxAccLen : x.accIn.1.length = phiVarsBoth := by
      unfold x hdr4OfProof modeHdrLen4
      simp only [hb2, show (2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, hdrView4, List.length_map, List.length_range, phiVarsBoth]
    -- Copy 0 (`Pure4`, `c'`) via `pure4_childOk_of_wiring` & Copy 1 (`Leaf4`, `h`) via `leaf4_childOk_of_wiring`!
    obtain ⟨hW0, hW1, hPhi⟩ := hT
    rw [qCopy0_true, layCopy0_true, z2Of4_0_true, ← tiPure4_eq_of] at hW0
    rw [z2Of4_1] at hW1
    have hpw0_1 : pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 1) = 1 := by unfold pwCopy0; rw [ite_eq_left rfl]
    have hpw0_C : ∀ l < 4, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 7 + l) = digWordK x.c' l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_left (by omega), show Lvm6.QD.pubBase tiPure4 + 7 + l - (Lvm6.QD.pubBase tiPure4 + 7) = l by omega]
    have hpw0_V : ∀ l < 4, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase tiPure4 + 11 + l - (Lvm6.QD.pubBase tiPure4 + 11) = l by omega, hxVk]
    have hpw0_Acc : ∀ j < 90, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
        (Lvm6.QD.pubBase tiPure4 + 15 + j) =
        (((List.range 44).flatMap fun i => e2WordsFK (x.accIn.1.getD i 0)) ++ e2WordsFK x.accIn.2).getD j 0 := fun j hj => by
      unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by simp; omega),
        show Lvm6.QD.pubBase tiPure4 + 15 + j - (Lvm6.QD.pubBase tiPure4 + 15) = j by omega]; rfl
    obtain ⟨ws0, σ0, hCh0⟩ := pure4_childOk_of_wiring hGuard hKs hxAccLen hPhi hS hpw0_1 hpw0_C hpw0_V hpw0_Acc hW0
    have hpw1_1 : pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 1) = 1 := by unfold pwCopy1; rw [ite_eq_left rfl]
    have hpw1_C : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l) = digWordK x.h l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_left (by omega), show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7) = l by omega]
    have hpw1_V : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
        (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l) = digWordK vk l := fun l hl => by
      unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11) = l by omega, hxVk]
    obtain ⟨ws1, σ1, hCh1⟩ := leaf4_childOk_of_wiring (copy := 1) (isB2 := true) (Or.inr rfl) hGuard hS
      (fun hc => by omega) hpw1_1 hpw1_C hpw1_V hW1
    rw [← guardGate4_FInner4Concrete_eq hKs] at hCh0 hCh1
    have hAcc0 : VInner4Acc vk x.c' ⟨reassemble4 planPure4_t7 (decode6 planPure4_t7 ws0), decode6 planPure4_t7 ws0, σ0⟩ = true :=
      accWith_VInner4Fast_of_childOk4 hCh0
    have hAcc1 : VInner4Acc vk x.h ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws1), decode6 planLeaf4_t8 ws1, σ1⟩ = true :=
      accWith_VInner4Fast_of_childOk4 hCh1
    have hW : Inner4ModeWitness (VInner4Acc vk) c (π.extract 0 (modeHdrLen4 π)) (Lvm.u64At π 8)
        (.node x.c' x.h
          ⟨reassemble4 planPure4_t7 (decode6 planPure4_t7 ws0), decode6 planPure4_t7 ws0, σ0⟩
          ⟨reassemble4 planLeaf4_t8 (decode6 planLeaf4_t8 ws1), decode6 planLeaf4_t8 ws1, σ1⟩) := by
      rw [hml, hb2]
      exact ⟨hxCp, hxH, by rw [hxCp, hxH]; exact hCStmt, hAcc0, hAcc1⟩
    obtain ⟨w, hE, hMw⟩ := extInner4Rel_of_exists ⟨_, hW⟩
    rw [hml, hb2] at hMw
    exact ⟨w, hE, hMw⟩

/-- **Concrete, zero-hypothesis, zero-`sorry` `RecursionFast.KS (RecursionFast.Rel (VInner4Acc vk))`
for ALL 3 modes of `VInner4` at `logCap ≤ 2^96` (`errorCap = 2^-128`, `qV = 1,440`)!** -/
theorem VInner4_ks_rel_96 (vk : Digest) (hcap : logCap ≤ 2 ^ 96) :
    KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
      (extInner4Rel vk) errorCap 1440 :=
  (inner4B34Obligations vk).toKS_96 hcap ε4_le_96

/-- **Concrete, zero-hypothesis, zero-`sorry` `RecursionFast.KS (RecursionFast.Rel (VInner4Acc vk))`
for ALL 3 modes of `VInner4` at `logCap ≤ 2^120` (`errorCap = 2^-128`, `qV = 1,440`)!** -/
theorem VInner4_ks_rel_120 (vk : Digest) (hcap : logCap ≤ 2 ^ 120) :
    KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
      (extInner4Rel vk) errorCap 1440 :=
  (inner4B34Obligations vk).toKS_120 hcap ε4_le_120

/-- **Concrete, zero-hypothesis, zero-`sorry` `RecursionFast.KS (RecursionFast.Rel (VInner4Acc vk))`
for ALL 3 modes of `VInner4` at active contract `logCap` (`2^96` or `2^120`, `qVlvm = 16,384`)!** -/
theorem VInner4_ks_rel (vk : Digest) :
    KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
      (extInner4Rel vk) errorCap Lvm.T.qVlvm :=
  (inner4B34Obligations vk).toKS ε4_le_120

end Lvm6.Inner4Ary.Node

namespace Lvm6.Inner4Ary

open RecursionFast
open Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Node

/-- **Top-level Milestone B3-4b kernel-verified export (`b3_4b_vinner4_rel_verified`)**:
bundles concrete, zero-hypothesis, zero-`sorry` `RecursionFast.KS (RecursionFast.Rel (VInner4Acc vk))`
for ALL 3 modes of `VInner4` (`Leaf4` `b = 0` + Step-2 `Pure4` `b = 1` + Steps-3..15 `Pure4` `b = 2`)
at BOTH `logCap ≤ 2^96` and `logCap ≤ 2^120` (`qV = 1,440`) as well as active contract `(logCap, qVlvm)`! -/
theorem b3_4b_vinner4_rel_verified :
    (∀ vk, logCap ≤ 2 ^ 96 →
      KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
        (extInner4Rel vk) errorCap 1440) ∧
    (∀ vk, logCap ≤ 2 ^ 120 →
      KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
        (extInner4Rel vk) errorCap 1440) ∧
    (∀ vk,
      KS (RecursionFast.Rel (VInner4Acc vk)) (VInner4Fast (guardGate4 FInner4Concrete) vk)
        (extInner4Rel vk) errorCap Lvm.T.qVlvm) :=
  ⟨VInner4_ks_rel_96, VInner4_ks_rel_120, VInner4_ks_rel⟩

end Lvm6.Inner4Ary
