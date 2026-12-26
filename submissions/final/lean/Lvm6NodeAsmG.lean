import Lvm6NodeAsmChk
import Lvm6NodeTi
import LvmE2TWiring
import Lvm6NodeCells
import Lvm6NodeBits
import Lvm6TyStmt

section
-- Lvm6NodeAsmR
-- New for lvm6 (WP NODE5b, RV4 M2). `ReaddOk` of the deployed instance: every `readd` instance of `Ti.Q` reads its
-- cell. A static (QLT) read by the layout's alias target (season 1's `readdOk_of_chkL`, static branch); a cap read by
-- the mini-bus (MBT's `mbRead_seeded6`, the bus half) and the stream cells (the seed half). The run-time part is one
-- pass over the program's template rows (`readdChk6B`), per `readd` row its iterations; no `Φ_Q` entry is expanded.

/-!
# `ReaddOk` from the mini-bus and the alias targets (WP NODE5b, RV4 M2)

* **`readdChk6B Ti`** (run time): for every `readd` template row of `Ti.Q` (one pass over the blocks' templates), at
  every iteration `jf`:
  - the layout aliases the row (`CSrc.alias tgt`): target `e = tgt[jf]` an existing cell, `e` and the result cell
    no constant, the same word, the address cell the constant `g^e` or QLT's address row `g^l · g^(e−l)`
    (`aliasInstB`, season 1's `aliasOkB` on `lay.cst?`/`lay.wordK`);
  - otherwise a cap read: for some read table `k` of `Ti.mbT` (index: the number of seeds plus `k`), `jf < 2^τ_k`, the address and
    result cells are committed words mapped to its address and value columns plus `jf` (`capInstB`).
* **`readdOk_of_chk6`** (generic in the instance, the tables' words, the pair): the check, the bus fact (every cap
  read row reads a seed row: `mbRead_seeded6`'s conclusion), the seed fact (stream cell `sb + j` holds stack word
  `streamIdx j`) and the non-`readd` rows give `ReaddOk Ti.Q (memOf Ti.lay (Ti.zOf L pw qm qr))`.
* **`nonReadd_of_tgoodE`**: the non-`readd` rows hold on a good pair's memory without `ReaddOk`
  (`rowDef_of_wiringX`).
-/

set_option autoImplicit false

namespace Lvm6.Node.Asm

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE NoE3 wiringRelE_iff)

/-! ## Soundness -/

/-- **The non-`readd` rows hold** on a memory. -/
def NonReaddHolds (Q : Program) (M : Mem) : Prop :=
  ∀ i ∈ Q.insts, (∀ lo m, i.row.op ≠ .readd lo m) → Q.RowDef M i

/-- `zipIdx`'s `all` at an index. -/
theorem all_zipIdx6 {α : Type} {l : List α} {f : α × ℕ → Bool} (h : l.zipIdx.all f = true) {i : ℕ}
    (hi : i < l.length) : f (l[i], i) = true :=
  List.all_eq_true.mp h _ (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))

theorem memOf_k6 (lay : Lay) (z : ℕ → FK) (n : ℕ) : (memOf lay z).k n = (lay.cst? n).getD (z (lay.wordK n)) := rfl

theorem memOf_cst6 (lay : Lay) (z : ℕ → FK) {n : ℕ} {v : FK} (h : lay.cst? n = some v) : (memOf lay z).k n = v := by
  rw [memOf_k6, h, Option.getD_some]

theorem cells_ge_nInK6 (Q : Program) : Q.nInK ≤ Q.cells .K := by
  simp only [Program.cells, Program.start, Program.nIn]; omega

section
variable (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK) (qm : Column L.nuMain) (qr : Column L.nuRec)

/-- **`ReaddOk` from the check**: with `readdChk6B` passing (every `readd` instance is a static alias read) and the
non-`readd` rows (`hlin`), every `readd` instance has its `RowDef`. -/
theorem readdOk_of_chk6 (hchk : readdChk6B Ti = true)
    (hlin : NonReaddHolds Ti.Q (memOf Ti.lay (Ti.zOf L pw qm qr))) :
    ReaddOk Ti.Q (memOf Ti.lay (Ti.zOf L pw qm qr)) := by
  intro i hi lo m hop
  obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := (Ti.Q.mem_insts i).mp hi
  set M := memOf Ti.lay (Ti.zOf L pw qm qr) with hMdef
  have hB : Ti.Q.blk b = Ti.Q.blocks[b] := by simp [Program.blk, List.getD_eq_getElem?_getD, hb]
  have hrow : (Ti.Q.blk b).tpl.getD t default = (Ti.Q.blk b).tpl[t] := by
    simp [List.getD_eq_getElem?_getD, ht]
  have h1 := all_zipIdx6 hchk hb
  rw [← hB] at h1
  have h2 := all_zipIdx6 h1 ht
  have hop' : ((Ti.Q.blk b).tpl[t]).op = .readd lo m := by rw [← hrow]; exact hop
  simp only [rdRowB, hop'] at h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨⟨hty, haty⟩, hj⟩ := h2
  set A := ((Ti.Q.blk b).tpl[t]).args.getD 0 default with hA
  have harg : (M.arg (Ti.Q.inst b jf t) 0).c₀ = M.k (A.at (unflat (Ti.Q.blk b).dims jf)) := by
    simp only [Mem.arg, Inst.arg, Program.inst, hrow, ← hA, haty, Mem.rd]; rfl
  have hres : M.res (Ti.Q.inst b jf t) = FE.ofK (M.k (Ti.Q.start .K b + (Ti.Q.blk b).tw .K * jf + (Ti.Q.blk b).rank .K t)) := by
    simp only [Mem.res, Program.inst, hrow, hty, Inst.clock, Mem.rd]
  unfold Program.RowDef
  simp only [Program.inst, hrow, hop', hty]
  simp only [Program.inst, hrow] at harg hres
  revert hj
  split
  · -- a static read: the layout's alias target
    rename_i tgt _
    intro hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hlen, hall⟩ := hj
    have hjt : jf < tgt.length := by rw [hlen]; exact hjf
    have hx := all_zipIdx6 hall hjt
    simp only [aliasInstB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Option.isNone_iff_eq_none] at hx
    obtain ⟨⟨⟨⟨he, hce⟩, hcc⟩, hw⟩, hadr⟩ := hx
    refine ⟨tgt[jf], he, ?_, ?_⟩
    · rw [harg]
      rcases hadr with hc | hl
      · rw [memOf_cst6 _ _ hc]; rfl
      · -- QLT's address row: `a = g^l·α`, `α = g^(e − l)` a constant
        simp only [linOk6B, List.any_eq_true] at hl
        obtain ⟨⟨r', t'⟩, hmem, hx⟩ := hl
        have hr' := List.mk_mem_zipIdx_iff_getElem?.mp hmem
        have ht' : t' < (Ti.Q.blk b).tpl.length := (List.getElem?_eq_some_iff.mp hr').1
        have hrw : (Ti.Q.blk b).tpl.getD t' default = r' := by
          simp [List.getD_eq_getElem?_getD, hr']
        rcases hop1 : r'.op with _ | ⟨k, k'⟩ | _ | _ | _ | ⟨lo', m'⟩ <;>
          simp only [hop1, Bool.false_eq_true] at hx
        rcases hargs : r'.args with _ | ⟨α₀, _ | ⟨α₁, _ | ⟨_, _⟩⟩⟩ <;>
          simp only [hargs, Bool.false_eq_true] at hx
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_cons, List.mem_nil_iff,
          or_false, decide_eq_true_eq] at hx
        obtain ⟨⟨⟨⟨⟨⟨hty', hk'⟩, h0⟩, h1⟩, hα⟩, hck⟩, l, -, ⟨hle, hkl⟩, hcα⟩ := hx
        have hi' : Ti.Q.inst b jf t' ∈ Ti.Q.insts := (Ti.Q.mem_insts _).mpr ⟨b, hb, jf, hjf, t', ht', rfl⟩
        have hop2 : ∀ lo m, (Ti.Q.inst b jf t').row.op ≠ .readd lo m := by
          intro lo m h; simp only [Program.inst, hrw, hop1] at h; cases h
        have hR := hlin _ hi' hop2
        unfold Program.RowDef at hR
        simp only [Program.inst, hrw, hop1, Mem.res, Mem.arg, Inst.arg, hargs, hty', Inst.clock, hck,
          List.getD_cons_zero, List.getD_cons_succ, h0, h1, Mem.rd, hα, hk'] at hR
        have hg : M.k (α₁.at (unflat (Ti.Q.blk b).dims jf)) = Build.gpow (tgt[jf] - l) := by
          rw [← hα]; exact memOf_cst6 _ _ hcα
        have hg0 : M.k (α₀.at (unflat (Ti.Q.blk b).dims jf)) = Build.gpow (tgt[jf] - l) := memOf_cst6 _ _ hcα
        rw [hg, hkl, ← Build.ofK_mul, ← Build.ofK_add, ← Build.ofK_add] at hR
        have hv := Build.ofK_inj hR
        try rw [hg0] at hv
        rw [gpow_scale l (tgt[jf] - l), Nat.sub_add_cancel hle] at hv
        exact hv.symm
    · rw [hres]
      show FE.ofK (M.k _) = FE.ofK (M.k _)
      rw [memOf_k6, memOf_k6, hcc, hce, hw]
  · -- no non-alias `readd` allowed
    intro hj
    simp at hj

end

/-- **The non-`readd` rows hold on a good pair's memory** (the wiring relation without `ReaddOk`). -/
theorem nonReadd_of_tgoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true)
    (hE3 : NoE3 Ti.Q Ti.lay) (hok : Ti.Ok) (hg : TGoodE Ti L pw p) :
    NonReaddHolds Ti.Q (memOf Ti.lay (Ti.zOf L pw p.1 p.2)) := by
  have hone : Ti.zOf L pw p.1 p.2 Ti.lay.one = 1 := by
    unfold TInst6.zOf
    rw [hok.2]
  have hX := (wiringRelT_iff Ti.Q Ti.lay hok.1 _).mp ((wiringRelE_iff hok.1 hE3).mp hg)
  intro i hi hnr
  exact (rowDef_of_wiringX Ti.Q Ti.lay _ hwf htw hok.1 hone hX hi fun lo m h ↦ absurd h (hnr lo m)).1

end Lvm6.Node.Asm

end

section
-- Lvm6NodeBitsSound
-- New for lvm6 (WP NODE3 phase 3, RV4 m5). The deployed `BITS` rows' outputs from the guard (`bitsAuxInB`) and the
-- auxiliary rows: season 1's typed-`BITS` soundness (`chunk_sound`, `sigBits_of_outs`, copied from the parked
-- `LvmNodeSoundTBV`, unchanged) at one row (`rowBlk6`), then `SigBits`, `SigBitsC` and `Q_link`'s position bits.

/-!
# The `BITS` outputs of the deployed circuit (WP NODE3, RV4 m5)

The aux rows are not gated: the prover fills them at `b = 0` too. Copied from season 1 (`lean-s1-parked/
LvmNodeSoundTBV`): `lsum_succ`, `sum_range_ofK`, `sum_filter_eq`, `arow_bool`, `arow_D`, `chunk_sound`, and
`sigBits_of_outs`. New:
* **`rowBlk6_sound`**: a row's two blocks (`boolBlk6`, `outBlk6`) whose rows hold give the class row's word and outputs.
* **`bitsOuts6`**: with `bitsAuxInB lay` and every aux row holding (N4-cells' `blkRows_of_tgoodE`), every row of every
  class of `bitsSpecs6 lay`.
* **`sigBits6`**, **`sigBitsC6`**: `Q_sig`'s `SigBits sigI o` and `SigBitsC sigIl pa` on `memOf lay z`.
* **`posOut6`**: `Q_link`'s position-bit cells hold bit `n mod 64` of answer lane `n / 64` (the `QIn6.bits` form
  modulo the stream lanes).
-/

set_option autoImplicit false

namespace Lvm6.Node.BitsS

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QTyped Lvm.QSig Lvm.SigBits

/-! ## A chunk's rows -/

section Rows

variable (lay : Typed.Lay) (z : ℕ → FK) (j : ℕ)

theorem lsum_succ (g : ℕ → FK) (n : ℕ) : lsum g (n + 1) = lsum g n + g n := rfl

/-- A sum over `range n` of embedded words is the embedded `lsum`. -/
theorem sum_range_ofK (g : ℕ → FK) : ∀ n, ((List.range n).map fun i ↦ FE.ofK (g i)).sum = FE.ofK (lsum g n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ofK g n, lsum_succ, Build.ofK_add]
    simp

/-- Terms dropped by a filter that vanish do not change the sum. -/
theorem sum_filter_eq {α β : Type} [AddCommMonoid β] (l : List α) (p : α → Bool) (g : α → β)
    (h : ∀ a ∈ l, p a = false → g a = 0) : ((l.filter p).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, ih']
    · simp only [Bool.not_eq_true] at hp
      simp [List.filter_cons, hp, ih', h a List.mem_cons_self hp]

/-- A booleanity row holds: its word is a bit's square-sum. -/
theorem arow_bool {op : AOp} (h : ARowHolds lay z j ⟨[(0, op, 1), (1, op, 1), (2, op, 1)]⟩) :
    aopVal lay z j op * aopVal lay z j op + aopVal lay z j op = 0 := by
  simpa [ARowHolds, aRowMat] using h

/-- A row of `D` entries only holds: its entries sum to `0`. -/
theorem arow_D {ops : List (ℕ × AOp × FE)} (hD : ∀ e ∈ ops, e.1 = 2) (h : ARowHolds lay z j ⟨ops⟩) :
    (ops.map fun e ↦ e.2.2 * aopVal lay z j e.2.1).sum = 0 := by
  have h0 : ∀ o, o ≠ 2 → ops.filter (fun e ↦ e.1 == o) = [] := by
    intro o ho
    rw [List.filter_eq_nil_iff]
    intro e he; simp [hD e he, Ne.symm ho]
  have h2 : ops.filter (fun e ↦ e.1 == 2) = ops := by
    rw [List.filter_eq_self]; intro e he; simp [hD e he]
  simpa [ARowHolds, aRowMat, h0 0 (by decide), h0 1 (by decide), h0 3 (by decide), h2] using h

end Rows

/-- **A chunk's rows give its real rows' outputs** (`row_sound`): where every row of the chunk at `x₀` holds at
iteration `j` and its cell operands read the cell functions at `x₀ + j`, row `x₀ + j` has a word `w` (its cell's
value when `rd`) whose output cells hold `o.word w`. -/
theorem chunk_sound (lay : Typed.Lay) (z : ℕ → FK) (S : BSpec) (bw x₀ l j : ℕ)
    (hrows : ∀ r ∈ S.chunkRows bw x₀ l, ARowHolds lay z j r)
    (hwc : S.rd = true → (cellAddr S.wc x₀ l).at [j] = S.wc (x₀ + j))
    (hoc : ∀ i < S.outs.length, (cellAddr (S.oc i) x₀ l).at [j] = S.oc i (x₀ + j)) :
    ∃ w : FK, (S.rd = true → (memOf lay z).k (S.wc (x₀ + j)) = w) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i (x₀ + j)) = ⟨(S.out i).word w.val⟩ := by
  set β : ℕ → FK := fun y ↦ z (bw + 64 * x₀ + y + 64 * j) with hβ
  have hval : ∀ y, aopVal lay z j (bitOp bw x₀ y) = FE.ofK (β y) := fun y ↦ rfl
  -- booleanity
  have hbool : ∀ y < 64, β y * β y + β y = 0 := by
    intro y hy
    have h := arow_bool lay z j (hrows _ (by
      simp only [BSpec.chunkRows, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨y, hy, rfl⟩)))
    rw [hval, ← Build.ofK_mul, ← Build.ofK_add] at h
    exact Build.ofK_inj (h.trans Build.ofK_zero.symm)
  -- the word
  set w : FK := if S.rd then (memOf lay z).k (S.wc (x₀ + j)) else lsum (fun y ↦ wt y * β y) 64 with hw
  have hsum : ∀ (g : ℕ → FK), (((List.range 64).map fun y ↦ (2, bitOp bw x₀ y, FE.ofK (g y))).map
      fun e ↦ e.2.2 * aopVal lay z j e.2.1).sum = FE.ofK (lsum (fun y ↦ g y * β y) 64) := by
    intro g
    rw [List.map_map, ← sum_range_ofK]
    congr 1
    refine List.map_congr_left fun y _ ↦ ?_
    simp only [Function.comp_apply, hval, Build.ofK_mul]
  have hcon : Row.Constraints ⟨w, β⟩ := by
    refine ⟨hbool, ?_⟩
    show w + lsum (fun y ↦ wt y * β y) 64 = 0
    by_cases hrd : S.rd = true
    · have hmem : (⟨(2, .cell (cellAddr S.wc x₀ l), 1) ::
          (List.range 64).map fun y ↦ (2, bitOp bw x₀ y, FE.ofK (wt y))⟩ : ARow) ∈ S.chunkRows bw x₀ l := by
        simp [BSpec.chunkRows, hrd]
      have h := arow_D lay z j (by
        intro e he
        simp only [List.mem_cons, List.mem_map, List.mem_range] at he
        rcases he with rfl | ⟨y, -, rfl⟩ <;> rfl) (hrows _ hmem)
      rw [List.map_cons, List.sum_cons, hsum] at h
      have hty : (cellAddr S.wc x₀ l).ty = .K := by unfold cellAddr; split <;> rfl
      simp only [aopVal, hty, hwc hrd, Mem.rd, one_mul] at h
      rw [← Build.ofK_add] at h
      have h' := Build.ofK_inj (h.trans Build.ofK_zero.symm)
      rw [hw, if_pos hrd]; exact h'
    · simp only [Bool.not_eq_true] at hrd
      rw [hw, hrd]; exact CharTwo.add_self_eq_zero _
  obtain ⟨-, hout⟩ := row_sound hcon
  refine ⟨w, fun hrd ↦ by rw [hw, if_pos hrd], fun i hi hv ↦ ?_⟩
  have hmem : (⟨(2, .cell (cellAddr (S.oc i) x₀ l), 1) ::
      ((List.range 64).filter fun y ↦ (S.out i).coef y != 0).map fun y ↦ (2, bitOp bw x₀ y, FE.ofK ((S.out i).coef y))⟩ :
      ARow) ∈ S.chunkRows bw x₀ l := by
    simp only [BSpec.chunkRows, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨i, hi, rfl⟩
  have h := arow_D lay z j (by
    intro e he
    simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_range] at he
    rcases he with rfl | ⟨y, -, rfl⟩ <;> rfl) (hrows _ hmem)
  rw [List.map_cons, List.sum_cons, List.map_map] at h
  have hf : (((List.range 64).filter fun y ↦ (S.out i).coef y != 0).map
      ((fun e : ℕ × AOp × FE ↦ e.2.2 * aopVal lay z j e.2.1) ∘ fun y ↦ (2, bitOp bw x₀ y, FE.ofK ((S.out i).coef y)))).sum =
      FE.ofK (lsum (fun y ↦ (S.out i).coef y * β y) 64) := by
    rw [sum_filter_eq _ _ _ (fun y _ hy ↦ by
      simp only [bne_eq_false_iff_eq] at hy
      simp [Function.comp_apply, hy, Build.ofK_zero])]
    rw [← sum_range_ofK]
    congr 1
    refine List.map_congr_left fun y _ ↦ ?_
    simp only [Function.comp_apply, hval, Build.ofK_mul]
  rw [hf] at h
  have hty : (cellAddr (S.oc i) x₀ l).ty = .K := by unfold cellAddr; split <;> rfl
  simp only [aopVal, hty, hoc i hi, Mem.rd, one_mul] at h
  rw [← Build.ofK_add] at h
  have h' := FK.eq_neg_of_add (Build.ofK_inj (h.trans Build.ofK_zero.symm))
  rw [h']
  exact hout _ hv


/-- **Q_sig's `BITS` outputs from the classes' outputs** (roll 7's `sigBitsOk`, its case analysis, on any memory). -/
theorem sigBits_of_outs (v : ℕ → FK) (I : SigIn) (o : SigOut) (bpl : Nat → Nat → Bool × Nat) (Ss : List BSpec)
    (hT : ∀ B ∈ sigSpecs I o bpl, B ∈ Ss) (hln : 1 ≤ I.ln ∧ I.ln ≤ 62)
    (hws : ∀ B ∈ Ss, ∀ y < B.n, ∃ w : FK, (B.rd = true → v (B.wc y) = w) ∧
      ∀ j < B.outs.length, (B.out j).Valid → v (B.oc j y) = ⟨(B.out j).word w.val⟩) :
    SigBits I o v := by
  have o1 : ∀ (B : BSpec), B ∈ Ss → B.rd = true → ∀ (y j : ℕ), y < B.n → j < B.outs.length →
      ∀ {A Bc : ℕ} {b : BOut}, B.wc y = A → B.oc j y = Bc → B.out j = b → b.Valid → Out1 v A b Bc := by
    intro B hB hrd y j hy hj A Bc b hA hBc hb hv
    obtain ⟨w, h1, h2⟩ := hws B hB y hy
    have := h2 j hj (hb ▸ hv)
    unfold Out1
    rw [← hA, ← hBc, this, h1 hrd, hb]
  have tI := hT (sIdx I (bpl 0)) (by simp [sigSpecs])
  have tM := hT (sMd I (bpl 1)) (by simp [sigSpecs])
  have tC := hT (sCs I (bpl 2)) (by simp [sigSpecs])
  have t24 := hT (s24 I o (bpl 3)) (by simp [sigSpecs])
  have t8 := hT (s8 I o (bpl 4)) (by simp [sigSpecs])
  have tN := hT (sN I (bpl 5)) (by simp [sigSpecs])
  have x0 : ∀ {S : BSpec}, S.n = 1 → 0 < S.n := fun h => by (clear * - h; omega)
  refine ⟨?_, fun z hz => ?_, ?_, fun r hr => ?_, ?_, fun i hi s hs l hl => ⟨?_, ?_⟩,
    fun i hi l hl => ⟨?_, ?_⟩, fun t ht u hu l hl => ⟨?_, ?_⟩, fun l hl => ⟨?_, ?_⟩, ?_, ?_,
    fun z hz => ?_, ?_, ?_, fun l hl => ⟨?_, ?_⟩, fun l hl => ⟨?_, ?_⟩⟩
  -- idx: `shl 8`, bits, `shr 16`
  · exact o1 _ tI rfl 0 0 (x0 rfl) (by simp [sIdx]) rfl (by simp [sIdx]) rfl
      (by simp [BOut.Valid])
  · exact o1 _ tI rfl 0 (1 + z) (x0 rfl) (by simp [sIdx] <;> (clear * - hz; omega)) rfl
      (by simp [sIdx] <;> (clear * -; omega)) (getD_idx hz) (show z < 64 by (clear * - hz; omega))
  · exact o1 _ tI rfl 0 17 (x0 rfl) (by simp [sIdx]) rfl (by simp [sIdx]) rfl
      (by simp [BOut.Valid])
  -- md: 256 bits
  · exact o1 _ tM rfl (r / 64) (r % 64) (by simp [sMd] <;> (clear * - hr; omega)) (by simp [sMd] <;> (clear * -; omega))
      rfl (by simp only [sMd] <;> (clear * -; omega))
      (getD_bit (Nat.mod_lt _ (by norm_num))) (Nat.mod_lt _ (by norm_num))
  -- cs: ten bits of a free word
  · obtain ⟨w, -, h2⟩ := hws _ tC 0 (by simp [sCs])
    refine ⟨w.val, fun k hk => ?_⟩
    have hb : (sCs I (bpl 2)).out k = .bit k := getD_bit hk
    have := h2 k (by simp [sCs, hk]) (by rw [hb]; show k < 64; (clear * - hk; omega))
    rw [hb] at this
    exact this
  -- step inputs: `shl 24`, `shr 40`
  · exact o1 _ t24 rfl (4 * (3 * i + s) + l) 0 (by simp only [s24] <;> (clear * - hi hs hl; omega)) (by simp [s24])
      (by simp only [s24]; rw [show (4 * (3 * i + s) + l) / 12 = i by (clear * - hs hl; omega),
        show (4 * (3 * i + s) + l) / 4 % 3 = s by (clear * - hs hl; omega), show (4 * (3 * i + s) + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s24] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  · exact o1 _ t24 rfl (4 * (3 * i + s) + l) 1 (by simp only [s24] <;> (clear * - hi hs hl; omega)) (by simp [s24])
      (by simp only [s24]; rw [show (4 * (3 * i + s) + l) / 12 = i by (clear * - hs hl; omega),
        show (4 * (3 * i + s) + l) / 4 % 3 = s by (clear * - hs hl; omega), show (4 * (3 * i + s) + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s24] <;> omega) rfl (by simp [BOut.Valid])
  -- chain ends
  · exact o1 _ t8 rfl (4 * i + l) 0 (by simp only [s8] <;> (clear * - hi hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega)), show (4 * i + l) / 4 = i by (clear * - hl; omega),
        show (4 * i + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega))] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (4 * i + l) 1 (by simp only [s8] <;> (clear * - hi hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega)), show (4 * i + l) / 4 = i by (clear * - hl; omega),
        show (4 * i + l) % 4 = l by (clear * - hl; omega)])
      (by simp only [s8]; rw [if_pos (by (clear * - hi hl; omega))] <;> omega) rfl (by simp [BOut.Valid])
  -- path node halves
  · exact o1 _ t8 rfl (532 + (8 * t + 4 * u + l)) 0 (by simp only [s8] <;> (clear * - ht hu hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega)), Nat.add_sub_cancel_left,
        show (8 * t + 4 * u + l) / 4 % 2 = u by (clear * - hu hl; omega), show (8 * t + 4 * u + l) % 4 = l by (clear * - hl; omega),
        show (8 * t + 4 * u + l) / 8 = t by (clear * - hu hl; omega)])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega))] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (532 + (8 * t + 4 * u + l)) 1 (by simp only [s8] <;> (clear * - ht hu hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega)), Nat.add_sub_cancel_left,
        show (8 * t + 4 * u + l) / 4 % 2 = u by (clear * - hu hl; omega), show (8 * t + 4 * u + l) % 4 = l by (clear * - hl; omega),
        show (8 * t + 4 * u + l) / 8 = t by (clear * - hu hl; omega)])
      (by simp only [s8]; rw [if_neg (by (clear * - ht hu hl; omega)), if_pos (by (clear * - ht hu hl; omega))] <;> (clear * -; omega)) rfl (by simp [BOut.Valid])
  -- h'
  · exact o1 _ t8 rfl (660 + l) 0 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (660 + l) 1 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  -- n': `shl 8`, `shr 56`, bits, top, low
  · exact o1 _ tN rfl 0 0 (x0 rfl) (by simp [sN]) rfl (by simp [sN]) rfl
      (by simp [BOut.Valid])
  · exact o1 _ tN rfl 0 1 (x0 rfl) (by simp [sN]) rfl (by simp [sN]) rfl
      (by simp [BOut.Valid])
  · exact o1 _ tN rfl 0 (2 + z) (x0 rfl) (by simp [sN] <;> (clear * - hz; omega)) rfl
      (by simp [sN] <;> (clear * -; omega)) (getD_n hz) (show z < 64 by (clear * - hln hz; omega))
  · exact o1 _ tN rfl 0 (I.ln + 3) (x0 rfl) (by simp [sN]) rfl
      (by simp only [sN] <;> (clear * -; omega)) getD_n_top (by simp only [BOut.Valid]; (clear * - hln; omega))
  · exact o1 _ tN rfl 0 (I.ln + 4) (x0 rfl) (by simp [sN]) rfl
      (by simp only [sN] <;> (clear * -; omega)) getD_n_low (by simp only [BOut.Valid]; (clear * - hln; omega))
  -- c_L'
  · exact o1 _ t8 rfl (664 + l) 0 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (664 + l) 1 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_pos (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  -- leafStmt lanes
  · exact o1 _ t8 rfl (668 + l) 0 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])
  · exact o1 _ t8 rfl (668 + l) 1 (by simp only [s8] <;> (clear * - hl; omega)) (by simp [s8])
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      (by simp only [s8]; rw [if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)), if_neg (by (clear * - hl; omega)),
        if_neg (by (clear * - hl; omega))] <;> (clear * - hl; omega))
      rfl (by simp [BOut.Valid])



/-! ## The deployed rows -/

open Lvm6.Node.Dep
open Lvm6.Q (qsig6 opensP17 ansLane6)

theorem cellAddr00 (f : ℕ → ℕ) : (cellAddr f 0 0).at [0] = f 0 := by
  simp [cellAddr, affOn, Addr.at, Loop.dot]

/-- **A row's two blocks whose rows hold** give the class row's word and outputs. -/
theorem rowBlk6_sound (lay : Typed.Lay) (z : ℕ → FK) (S : BSpec) (w x : ℕ)
    (hb : ∀ r ∈ (boolBlk6 S w x).rows, ARowHolds lay z 0 r) (ho : ∀ r ∈ (outBlk6 S w x).rows, ARowHolds lay z 0 r) :
    ∃ wv : FK, (S.rd = true → (memOf lay z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  have hrows : ∀ r ∈ rowRows6 S w x, ARowHolds lay z 0 r := by
    intro r hr
    rw [← List.take_append_drop 64 (rowRows6 S w x), List.mem_append] at hr
    rcases hr with hr | hr
    · exact hb r hr
    · exact ho r hr
  exact chunk_sound lay z _ w 0 0 0 hrows (fun _ ↦ cellAddr00 _) (fun _ _ ↦ cellAddr00 _)

/-- **Every row of every class** of the deployed `BITS` classes, from the guard and the aux rows. -/
theorem bitsOuts6 {lay : Typed.Lay} {z : ℕ → FK} (h : bitsAuxInB lay = true)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) :
    ∀ S ∈ bitsSpecs6 lay, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf lay z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  intro S hS x hx
  obtain ⟨w, hb, ho⟩ := bitsAuxInB_sound h S hS x hx
  exact rowBlk6_sound lay z S w x (hrow _ hb) (hrow _ ho)

/-- **`Q_sig`'s `SigBits`** on the deployed layout's memory. -/
theorem sigBits6 {lay : Typed.Lay} {z : ℕ → FK} (h : bitsAuxInB lay = true)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) :
    SigBits sigI (qsig6 sigI sigIl sbC (pS lay ⟨nK, 0⟩)).1.1 (memOf lay z).k :=
  sigBits_of_outs _ _ _ (fun _ ↦ noPl) (bitsSpecs6 lay)
    (fun B hB ↦ by
      simp only [bitsSpecs6, sigSpecs6]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hB)))
    ⟨by decide, by decide⟩ (bitsOuts6 h hrow)

/-- **The leaf walk's `SigBitsC`** on the deployed layout's memory. -/
theorem sigBitsC6 {lay : Typed.Lay} {z : ℕ → FK} (h : bitsAuxInB lay = true)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) :
    SigBitsC sigIl (qsig6 sigI sigIl sbC (pS lay ⟨nK, 0⟩)).1.2.pa (memOf lay z).k :=
  sigBitsC_of_outs _ sigIl _ (fun _ ↦ noPl) (bitsSpecs6 lay)
    (fun B hB ↦ by
      simp only [bitsSpecs6, sigSpecs6]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hB)))
    (bitsOuts6 h hrow)

theorem posSpec6_oc (k l zz q : ℕ) : (posSpec6 k l).oc zz q = posOut k q (64 * l + zz) := by
  simp only [posSpec6]

theorem posSpec6_wc (k l q : ℕ) :
    (posSpec6 k l).wc q = sbC + ansLane6 P6 ((opensP17.getD k default).pd0 + q) + l := by
  simp only [posSpec6]

/-- **`Q_link`'s position-bit cells** (and the scratch cells): bit `zz` of answer lane `l` of draw `q` of opening `k`.
With `posOut`'s index arithmetic and the stream lanes this is `QIn6.bits`. -/
theorem posOut6 {lay : Typed.Lay} {z : ℕ → FK} (h : bitsAuxInB lay = true)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) {k : ℕ} (hk : k < opensP17.length)
    {l : ℕ} (hl : l < 2) {q : ℕ} (hq : q < nDraws k) {zz : ℕ} (hzz : zz < 64) :
    (memOf lay z).k (posOut k q (64 * l + zz)) =
      ⟨(BOut.bit zz).word ((memOf lay z).k (sbC + ansLane6 P6 ((opensP17.getD k default).pd0 + q) + l)).val⟩ := by
  have hS : posSpec6 k l ∈ bitsSpecs6 lay := by
    simp only [bitsSpecs6]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩))
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp
  obtain ⟨wv, h1, h2⟩ := bitsOuts6 h hrow _ hS q hq
  have hout : (posSpec6 k l).out zz = .bit zz := getD_bit hzz
  have := h2 zz (by simp [posSpec6, hzz]) (by rw [hout]; exact hzz)
  rw [hout, posSpec6_oc] at this
  have e := h1 (by simp only [posSpec6])
  rw [posSpec6_wc] at e
  rw [e]
  exact this

end Lvm6.Node.BitsS

end

-- New for lvm6 (WP NODE5b). `NodeFacts6`'s hypotheses from the static guard (`staticOk6_ok`'s named fields, the
-- regions of `tyLayOkRB`) and the relation `rest x q := SGood6 q ∧ TGood6 (inst6 B h x) q`, on the candidate pair
-- `toPair q`: the stream and signature cells are the stack's `STREAM` words (GRD's `StreamCells`/`SigCells`, the
-- region maps), the readers read the stack, the `KS` aliases hold the stack's sponge columns (KSA), the node's own
-- sponge rows (`OutRel`, `SpongeLink`, `hM`) are `SGood6`'s (RV4 F3), the `BITS` cells (F2) and the position bits.

/-!
# The guard's and the relation's facts at the deployed circuit (WP NODE5b, targets 1 and 3)

Over a `TyBase6` `B` with `staticOk6 B = true`, a header `x`, a stack `q`, the pair `toPair q` and the memory
`M = memTi B.Ti L6 pw (toPair q)` (any public words `pw`):
* **Cells** (`stream_cell6`, `sig_cell6`): stream cell `sbC + j` holds stack word `streamIdx j`, signature cell
  `sgC + i` holds stack word `streamIdx (sB + i)` (GRD's `cells6`, `tyLayOkRB`'s regions, `regW6_affine`).
* **Readers** (`trOfS`, `σOfS`, `σlOfS`: the trace, `σ'` and `σ_leaf` as stored, read off the stack's `STREAM`
  slot) and `wsOf M = wsS q` (`wsOf_eq6`).
* **`KS` aliases** (`ksAlias6`: KSA's `KSAliasOk` field at `X := xOf q`, `Yl := yOf q`); **sponge rows** from
  `SGood6` (`outRel6`, `spongeLink6`), **`hM`** (`hM6`), **`hmd`** (`md_of_alias`).
* **`BITS`** (`sigBits6P`, `sigBitsC6P`, `posOut6P`: NODE3's lemmas from `Deployed6.bits`, the Prop field) and the
  position bits **`posBits6_of`** (`PosBits6`, index arithmetic with `streamOkP17`, `opensOKP17`, `qOkSP17`).
* **`AsmOk6`** (run time, `asmChk6`): `Q.cells .K < 2^64 − 1`, the stream cells exist, `readdChk6B`; with it
  **`readdOk6`** (RV4 M2) and `GInj`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Asm

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3 toPair L6 colOf)
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.Dep
open Lvm6.V (TyBase6 staticOk6 staticOk6_ok StaticOk6 tyLayOkRB)
open LeanVM.Parameters

/-! ## The stack's `STREAM` words and the readers -/

/-- **Stream word `j` of a stack** (`C_rec`'s slot 33). -/
def stW (q : Stack) (j : ℕ) : FK := FK.ofBF64 (q (QD.streamIdx j))

/-- The stream words of a stack. -/
def wsS (q : Stack) : List Word := (List.range (2 ^ 16)).map fun j ↦ (stW q j).val.toBitVec

/-- The signature cells' values read off a stack: cell `sgC + i` is stream word `sB + i`. -/
def sigV (q : Stack) (n : ℕ) : FK := stW q (QD.sB + (n - sgC))

/-- **The child's trace read off a stack.** -/
def trOfS (q : Stack) : Trace := decode6 physicalPlan (wsS q)

/-- **`σ'` read off a stack** (stream words `sB …`, `readSig`'s order). -/
def σOfS (q : Stack) : Sig := sigAt' (sigV q) sgC

/-- **`σ_leaf` read off a stack** (stream words `sB + 597 …`, as stored). -/
def σlOfS (q : Stack) : Sig := sigAt' (sigV q) (sgC + 597)

theorem wsOf_getD (M : Mem) {n : ℕ} (hn : n < 2 ^ 16) : (wsOf M).getD n 0 = (M.k (sbC + n)).val.toBitVec := by
  simp only [wsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
    Option.getD_some]

theorem comCell_rec6 (q : Stack) {n : ℕ} (hn : n < 2 ^ 16) :
    comCell L6 (toPair q).1 (toPair q).2 true n = q (QD.streamIdx n) := by
  simp only [comCell, toPair, colOf, if_true, dif_pos hn, Vector.getElem_ofFn]
  congr 1
  simp only [QD.streamIdx, QD.recSlot, Ty.recOff]
  omega

theorem comCell_main6 (q : Stack) {n : ℕ} (hn : n < 2 ^ 22) :
    comCell L6 (toPair q).1 (toPair q).2 false n = q n := by
  simp only [comCell, toPair, colOf, Bool.false_eq_true, if_false, dif_pos hn, Vector.getElem_ofFn]

/-- The `KS` alias targets lie in `C_main` (KSA's parameters, small data). -/
theorem ksTgt_lt {f : Lvm6.KSP.KSFam} (hf : f ∈ ksP.fams) {r l : ℕ} (hr : r < f.rows) (hl : l < f.w) :
    f.tgt r l < 2 ^ 22 := by
  have hfit : ∀ g ∈ ksP.fams, g.tb + (g.w - 1) * g.ts + g.rows ≤ 2 ^ 22 := by decide
  have := hfit f hf
  have hm : l * f.ts ≤ (f.w - 1) * f.ts := Nat.mul_le_mul_right _ (by omega)
  unfold Lvm6.KSP.KSFam.tgt
  omega

section Static

variable {B : TyBase6} (h : staticOk6 B = true)
include h

/-- **The guard's regions** (`tyLayOkRB`): disjoint, the `S_flat` region at `B.bs`, the `σ` region at `B.bg`. -/
theorem regs_of_static :
    yDisjB B.Ti.lay.yregs = true ∧ (⟨B.bs, Ty.relayRounds, .sflat⟩ : YReg) ∈ B.Ti.lay.yregs ∧
      (⟨B.bg, QD.sigLog, .sigma⟩ : YReg) ∈ B.Ti.lay.yregs :=
  ⟨(staticOk6_ok h).streamRegs.disj, (staticOk6_ok h).streamRegs.sflat, (staticOk6_ok h).streamRegs.sigma⟩

variable (pw : ℕ → FK) (q : Stack)

/-- **Stream cell `sbC + j` holds the stack's stream word `j`.** -/
theorem stream_cell6 {j : ℕ} (hj : j < 2 ^ 16) : (memTi B.Ti L6 pw (toPair q)).k (sbC + j) = stW q j := by
  have hc := (cells6 (staticOk6_ok h).node.grd).1 j hj
  rw [memTi_cell hc.1 hc.2]
  obtain ⟨hd, hr1, -⟩ := regs_of_static h
  have hsrc : B.Ti.src? (B.bs + j) = some .sflat :=
    src?_of_mem hd hr1 ⟨Nat.le_add_right _ _, by simpa [Ty.relayRounds] using hj⟩
  have hw : B.Ti.sflatW (B.bs + j) = j := by
    rw [B.mapsReg.2.1]
    exact (regW6_affine _ hd hr1 rfl hj).trans (Nat.zero_add j)
  simp only [TInst6.zOf, hsrc, hw, comCell_rec6 q hj, stW]

/-- **Signature cell `sgC + i` holds the stack's stream word `sB + i`** (`σ'`, then `σ_leaf` as stored). -/
theorem sig_cell6 {i : ℕ} (hi : i < 2 * 597) :
    (memTi B.Ti L6 pw (toPair q)).k (sgC + i) = stW q (QD.sB + i) := by
  have hc := (cells6 (staticOk6_ok h).node.grd).2 i hi
  rw [memTi_cell hc.1 hc.2]
  obtain ⟨hd, -, hr2⟩ := regs_of_static h
  have hi' : i < 2 ^ QD.sigLog := by simp only [QD.sigLog]; omega
  have hsrc : B.Ti.src? (B.bg + i) = some .sigma :=
    src?_of_mem hd hr2 (y := B.bg + i) ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi' _⟩
  have hw : B.Ti.sigmaW (B.bg + i) = QD.sB + i := by
    rw [B.mapsReg.2.2]
    exact regW6_affine _ hd hr2 rfl hi'
  have hn : QD.sB + i < 2 ^ 16 := by simp only [QD.sB]; omega
  simp only [TInst6.zOf, hsrc, hw, comCell_rec6 q hn, stW]

/-- **The stream words are the stack's.** -/
theorem wsOf_eq6 : wsOf (memTi B.Ti L6 pw (toPair q)) = wsS q :=
  List.map_congr_left fun j hj ↦ by rw [stream_cell6 h pw q (List.mem_range.mp hj)]

theorem wsS_getD (q : Stack) {k : ℕ} (hk : k < 2 ^ 16) : (wsS q).getD k 0 = (stW q k).val.toBitVec := by
  simp only [wsS, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some]

/-- **The trace and `σ'` readers are the cells'.** -/
theorem readers6 :
    trOfS q = decode6 physicalPlan (wsOf (memTi B.Ti L6 pw (toPair q))) ∧
      σOfS q = sigAt' (memTi B.Ti L6 pw (toPair q)).k sigI.sg ∧
      σlOfS q = sigAt' (memTi B.Ti L6 pw (toPair q)).k (sgC + 597) := by
  refine ⟨by rw [wsOf_eq6 h pw q]; rfl, ?_, ?_⟩
  · show sigAt' (sigV q) sgC = sigAt' _ sgC
    refine sigAt'_congr fun i hi ↦ ?_
    rw [sig_cell6 h pw q (by omega), sigV, Nat.add_sub_cancel_left]
  · refine sigAt'_congr fun i hi ↦ ?_
    rw [show sgC + 597 + i = sgC + (597 + i) by omega, sig_cell6 h pw q (by omega), sigV,
      Nat.add_sub_cancel_left]

/-- **CB-4's message rows are the stream** (`hM`, `Mx := mOf q`). -/
theorem hM6 : ∀ i < 3072, ∀ l < 17,
    (SP.mOf q i l).toBitVec.toNat = lw (wsOf (memTi B.Ti L6 pw (toPair q))) (17 * i + l) := by
  intro i hi l hl
  rw [wsOf_eq6 h pw q, lw, wsS_getD h q (by omega)]
  rfl

/-- **The `KS` alias cells hold the stack's sponge columns** (KSA's field; the targets lie in `C_main`). -/
theorem ksAlias6 : KSAlias (memTi B.Ti L6 pw (toPair q)).k (SP.xOf q) (SP.yOf q) :=
  (staticOk6_ok h).node.ks L6 pw (toPair q) q fun _ hf _ hr _ hl ↦ (comCell_main6 q (ksTgt_lt hf hr hl)).symm

end Static

/-! ## The node's sponge rows (RV4 F3: `SGood6`, `ks := spOf q`, `Mx := mOf q`, `X := xOf q`, `Yl := yOf q`) -/

theorem outRel6 {q : Stack} (hS : SP.SGood6 q) : Lvm.KG.OutRel 12 25 (SP.spOf q) (SP.yOf q) := hS.2.1

theorem spongeLink6 {q : Stack} (hS : SP.SGood6 q) :
    Lvm.KG.SpongeLink 12 (rowsBK2 3021 3471 3936) (SP.spOf q) (fun i l ↦ SP.yOf q l i)
      (Lvm.KG.ksMsg 3072 (SP.mOf q) (SP.xOf q)) := by
  have hl := hS.2.2
  unfold SP.LinkRel at hl
  rw [SP.ksSplit_eq, contRows6_eq] at hl
  exact hl

/-! ## `BITS` (F2) from `Deployed6.bits` -/

section Bits

open Lvm6.Node.BitsS Lvm.BitsTab Lvm.QTyped Lvm.SigBits

variable {lay : Typed.Lay} {z : ℕ → FK}
  (hb : ∀ S ∈ bitsSpecs6 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux)
  (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r)
include hb hrow

theorem bitsOuts6P :
    ∀ S ∈ bitsSpecs6 lay, ∀ x < S.n, ∃ wv : FK, (S.rd = true → (memOf lay z).k (S.wc x) = wv) ∧
      ∀ i < S.outs.length, (S.out i).Valid → (memOf lay z).k (S.oc i x) = ⟨(S.out i).word wv.val⟩ := by
  intro S hS x hx
  obtain ⟨w, hbo, hou⟩ := hb S hS x hx
  exact rowBlk6_sound lay z S w x (hrow _ hbo) (hrow _ hou)

/-- `sigBits6` from the guard's Prop field. -/
theorem sigBits6P : SigBits sigI (qsig6 sigI sigIl sbC (pS lay ⟨nK, 0⟩)).1.1 (memOf lay z).k :=
  sigBits_of_outs _ _ _ (fun _ ↦ noPl) (bitsSpecs6 lay)
    (fun B hB ↦ by
      simp only [bitsSpecs6, sigSpecs6]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hB)))
    ⟨by decide, by decide⟩ (bitsOuts6P hb hrow)

/-- `sigBitsC6` from the guard's Prop field. -/
theorem sigBitsC6P : SigBitsC sigIl (qsig6 sigI sigIl sbC (pS lay ⟨nK, 0⟩)).1.2.pa (memOf lay z).k :=
  sigBitsC_of_outs _ sigIl _ (fun _ ↦ noPl) (bitsSpecs6 lay)
    (fun B hB ↦ by
      simp only [bitsSpecs6, sigSpecs6]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hB)))
    (bitsOuts6P hb hrow)

/-- `posOut6` from the guard's Prop field. -/
theorem posOut6P {k : ℕ} (hk : k < opensP17.length) {l : ℕ} (hl : l < 2) {q : ℕ} (hq : q < nDraws k)
    {zz : ℕ} (hzz : zz < 64) :
    (memOf lay z).k (posOut k q (64 * l + zz)) =
      ⟨(BOut.bit zz).word ((memOf lay z).k (sbC + ansLane6 P6 ((opensP17.getD k default).pd0 + q) + l)).val⟩ := by
  have hS : posSpec6 k l ∈ bitsSpecs6 lay := by
    simp only [bitsSpecs6]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩))
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> simp
  obtain ⟨wv, h1, h2⟩ := bitsOuts6P hb hrow _ hS q hq
  have hout : (posSpec6 k l).out zz = .bit zz := getD_bit hzz
  have := h2 zz (by simp [posSpec6, hzz]) (by rw [hout]; exact hzz)
  rw [hout, posSpec6_oc] at this
  have e := h1 (by simp only [posSpec6])
  rw [posSpec6_wc] at e
  rw [e]
  exact this

open Multiproof.Plan in
theorem projectedLinks6P :
    ProjectedLinks Multiproof.SmallCaps.physicalPlan lay6 opensP17 (memOf lay z) := by
  apply projectedLinks_of_bits
  intro o ho x hx
  let S := projectionSpec Multiproof.SmallCaps.physicalPlan lay6 o
  have hS : S ∈ bitsSpecs6 lay := List.mem_append_right _ (List.mem_map_of_mem ho)
  obtain ⟨wv, read, output⟩ := bitsOuts6P hb hrow S hS x hx
  have first : 0 < S.outs.length := by change 0 < 1; decide
  have valid : (S.out 0).Valid := by change (BOut.fld Multiproof.TruncatedMerkle.trimBits (64 - Multiproof.TruncatedMerkle.trimBits)
    Multiproof.TruncatedMerkle.trimBits).Valid; norm_num [BOut.Valid, Multiproof.TruncatedMerkle.trimBits]
  have row := output 0 first valid
  rw [← read rfl] at row
  exact row

end Bits

/-! ## The position bits (`PosBits6`) -/

/-- Every deployed opening has positions per draw. -/
theorem opens_per : opensP17.all (fun o ↦ decide (0 < o.per)) = true :=
  ((Bool.and_eq_true _ _).mp Dep.nodeStaticB_true).1

/-- An entry of a window of a list (KDN: proved at a variable list; at `planOf P17` the kernel evaluated the plan). -/
theorem getD_of_drop_take {P pl : List PE6} {i0 n m : ℕ} (hplan : (P.drop i0).take n = pl) (hm : m < n) :
    P.getD (i0 + m) default = pl.getD m default := by
  rw [← hplan, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hm,
    List.getElem?_drop]

/-- **The draw of position `j` of opening `k` is an entry of the plan before a node entry**, whose bits fit an
answer: `pd0 + j / per < P6.length` and `j % per · h + h ≤ 128` (`opensOKP17`, `qOkSP17`, `streamOkP17`). -/
theorem draw_facts {k : ℕ} (hk : k < opensP17.length) {j : ℕ} (hj : j < (opensP17.getD k default).t) :
    (opensP17.getD k default).pd0 + j / (opensP17.getD k default).per < P6.length ∧
      j % (opensP17.getD k default).per * (opensP17.getD k default).h + (opensP17.getD k default).h ≤ 128 := by
  set o := opensP17.getD k default with ho
  have hmem : o ∈ opensP17 := by
    rw [ho, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  have hOK := opensOKP17
  simp only [opensOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hOK
  obtain ⟨⟨-, hlen⟩, hplan⟩ := hOK.1 o hmem
  have hq := qOkSP17
  simp only [qOkS6, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨hpath, -⟩, -⟩, -⟩, -⟩ := hq.2 o hmem
  have hy : 1 < 1 + o.path := by omega
  have hjt : j * (1 + o.path) + 1 < o.t * (1 + o.path) := by
    have : (j + 1) * (1 + o.path) ≤ o.t * (1 + o.path) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  -- by terms, not `omega` (KDN: `omega`'s certificate over the closed atom `(planOf P17).length` made the kernel
  -- evaluate the plan)
  have hiP : o.i0 + (j * (1 + o.path) + 1) < (planOf Lvm6.P17).length :=
    lt_of_lt_of_le (Nat.add_lt_add_left hjt _) hlen
  have hent := getD_of_drop_take hplan hjt
  rw [Open6Q.plan_getD o hj hy, if_neg (by omega)] at hent
  have he := streamOk6_entry streamOkP17 hiP
  rw [hent] at he
  simp only [entryOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hsh⟩, hpd⟩, -⟩, -⟩ := he
  exact ⟨lt_trans hpd hiP, hsh⟩

/-- **`Q_link`'s position bits** (`QIn6.bits`) from `posOut6`: bit `z` of position `j` of opening `k` is bit
`j % per · h + z` of the answer of draw `pd0 + j / per`. -/
theorem posBits6_of {lay : Typed.Lay} {z : ℕ → FK}
    (hb : ∀ S ∈ bitsSpecs6 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux)
    (hrow : ∀ blk ∈ lay.aux, ∀ r ∈ blk.rows, ARowHolds lay z 0 r) :
    PosBits6 (wsOf (memOf lay z)) (memOf lay z) := by
  intro k hk j hj zb hzb
  obtain ⟨hdraw, hsh⟩ := draw_facts hk hj
  have hmem : opensP17.getD k default ∈ opensP17 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  have hper : 0 < (opensP17.getD k default).per := by
    simpa using List.all_eq_true.mp opens_per _ hmem
  generalize hO : opensP17.getD k default = o at hdraw hsh hper hj hzb ⊢
  have hh : 0 < o.h := by omega
  have hn128 : j % o.per * o.h + zb < 128 := by omega
  have hq : j / o.per < nDraws k := by
    have h1 : (j / o.per + 1) * o.per ≤ o.t + o.per - 1 := by
      have := Nat.div_mul_le_self j o.per
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 := (Nat.le_div_iff_mul_le hper).mpr h1
    unfold nDraws; rw [hO]; omega
  have hl2 : (j % o.per * o.h + zb) / 64 < 2 := by omega
  have hz64 : (j % o.per * o.h + zb) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hP := posOut6P hb hrow hk hl2 hq hz64
  rw [show 64 * ((j % o.per * o.h + zb) / 64) + (j % o.per * o.h + zb) % 64 = j % o.per * o.h + zb by omega,
    hO] at hP
  have hpos : Dep.posOut k (j / o.per) (j % o.per * o.h + zb) = bitBase6 opensP17 lay6 k + o.h * j + zb := by
    have hnu : j % o.per * o.h + zb < usedBits k := by
      unfold usedBits; rw [hO]
      have h3 : (j % o.per + 1) * o.h ≤ o.per * o.h := Nat.mul_le_mul_right _ (Nat.mod_lt _ hper)
      rw [Nat.add_mul, Nat.one_mul] at h3; omega
    have hdiv : (j % o.per * o.h + zb) / o.h = j % o.per := by
      rw [Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt hzb, Nat.add_zero]
    have hmod : (j % o.per * o.h + zb) % o.h = zb := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hzb]
    have hjq : j / o.per * o.per + j % o.per = j := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j o.per
    unfold Dep.posOut; rw [hO, if_pos ⟨hnu, by rw [hdiv, hjq]; exact hj⟩, hdiv, hmod, hjq]
  rw [← hpos, hP]
  have hidx : ansLane6 P6 (o.pd0 + j / o.per) + (j % o.per * o.h + zb) / 64 < 2 ^ 16 := by
    have hw : hashedLen6 P6 ≤ 8 * (wsOf (memOf lay z)).length := by
      rw [wsOf_length, W.blocks_P17.1]; norm_num
    have h4 : ansLane6 P6 (o.pd0 + j / o.per) + 4 ≤ 2 ^ 16 := by
      have := ansLane6_bound streamOkP17 hw hdraw
      rw [wsOf_length] at this; exact this
    omega
  unfold ansBit6
  rw [lw, wsOf_getD _ hidx, ← Nat.add_assoc]
  exact Lvm.QSig.SigH.w64_bit _ hz64

end Lvm6.Node.Asm
