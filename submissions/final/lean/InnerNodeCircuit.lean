import InnerNodePlan
import Lvm6Inner4Whir4Ext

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


end Lvm6.Inner4Ary.Node
