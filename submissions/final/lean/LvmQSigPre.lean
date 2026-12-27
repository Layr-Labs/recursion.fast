import LvmSelfEval
import Std.Data.HashMap.Lemmas
import LvmBits

section BroadPackedBundle0105
section ScopeLvmQBuildLemmas
-- New for lvm (WP-11b-QL): the specifications of `LvmQBuild`'s primitives (no earlier formalisation
-- has WP-10's LoopIR; the `g`-power address lemma follows leanVM's exponent addressing, WP-0 flag 2).


-- (GOLF2: 16 declarations that `certified` does not use moved verbatim to `LvmQTypedHarZOff`, outside its import closure.)

/-!
# Specifications of the builder's primitives

Every lemma has the shape `SegsHold c M p (g p).2 → fact about (g p).1 in M` (and `SegsAssert` for
assertions), so a gadget's proof is a chain of these through `hold_bind`/`assert_bind`.

* `K` embeds in `E`: `ofK_add`, `ofK_mul`, `ofK_inj`.
* Straight-line rows: `mulAdd_spec`, `lin_spec`, `loadE_spec`, `fixmul_spec`, `readd_spec` (with
  `GInj`: the computed address names exactly one cell), `assert0_spec`; on `K` cells
  (`kc`): `mulAddK_spec`, `linK_spec`, `addK_specK`, `assert0K_spec`, `assertEqK_spec`,
  `assertEqKK_spec`.
* Loops: `loop_rel` (row `t` at iteration `jf`: `LRel`, the operation on the resolved operand
  values `LoopOut.arg`), `loop_assert`, `Opd.val_abs`, `Opd.val_cur`, `Opd.val_prev`;
  `loopP_out`, `loopP_prev_zero` (the prologue's copies), `loopP_prev_succ`.
* Addresses from bits: `gpowBits_spec` (`g^(lo + s · Σ β_k 2^k)` from Boolean `K` cells).
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm.Loop

/-! ## `K` inside `E` -/

theorem ofK_add (a b : FK) : FE.ofK (a + b) = FE.ofK a + FE.ofK b := map_add FE.ofKRingHom a b
theorem ofK_mul (a b : FK) : FE.ofK (a * b) = FE.ofK a * FE.ofK b := map_mul FE.ofKRingHom a b
theorem ofK_inj {a b : FK} (h : FE.ofK a = FE.ofK b) : a = b := congrArg FE.c₀ h
theorem ofK_zero : FE.ofK 0 = 0 := rfl
theorem ofK_one : FE.ofK 1 = 1 := rfl

theorem FK.add_self (a : FK) : a + a = 0 := CharTwo.add_self_eq_zero a

/-! ## Straight-line rows -/

theorem dot_nil (s : List Nat) : dot s [] = 0 := by cases s <;> rfl

theorem rowInst_res (M : Mem) (p : Ptr) (r : Row) :
    M.res (rowInst p r) = M.rd r.ty (p.at r.ty) := by
  rcases r with ⟨op, τ, args⟩; cases τ <;> rfl

theorem rowInst_arg (M : Mem) (p : Ptr) (op : Op) (τ : Ty) (args : List Addr) (o : Nat) :
    M.arg (rowInst p ⟨op, τ, args⟩) o = M.rd (args.getD o default).ty (args.getD o default).base := by
  simp [Mem.arg, Inst.arg, rowInst, Addr.at, dot_nil]

theorem segsHold_row {c : Ctx} {M : Mem} {p : Ptr} {r : Row} :
    SegsHold c M p [.row r] ↔ RowRel c M (rowInst p r) := by simp [SegsHold]

theorem segsAssert_row {M : Mem} {p : Ptr} {r : Row} :
    SegsAssert M p [.row r] ↔ Program.RowAssert M (rowInst p r) := by simp [SegsAssert]

section
variable {c : Ctx} {M : Mem} {p : Ptr}

theorem mulAdd_spec {τ : Ty} {a b d : Cell} (h : SegsHold c M p (mulAdd τ a b d p).2) :
    (mulAdd τ a b d p).1.val M = a.val M * b.val M + d.val M := by
  have h1 : M.res (rowInst p ⟨.muladd, τ, [a.addr, b.addr, d.addr]⟩) =
      M.arg (rowInst p ⟨.muladd, τ, [a.addr, b.addr, d.addr]⟩) 0 *
        M.arg (rowInst p ⟨.muladd, τ, [a.addr, b.addr, d.addr]⟩) 1 +
      M.arg (rowInst p ⟨.muladd, τ, [a.addr, b.addr, d.addr]⟩) 2 := segsHold_row.mp h
  rw [rowInst_res, rowInst_arg, rowInst_arg, rowInst_arg] at h1
  exact h1

theorem lin_spec {τ : Ty} {k k' : FK} {a b : Cell} (h : SegsHold c M p (lin τ k k' a b p).2) :
    (lin τ k k' a b p).1.val M = a.val M + FE.ofK k * b.val M + FE.ofK k' := by
  have h1 : M.res (rowInst p ⟨.lin k k', τ, [a.addr, b.addr]⟩) =
      M.arg (rowInst p ⟨.lin k k', τ, [a.addr, b.addr]⟩) 0 +
        FE.ofK k * M.arg (rowInst p ⟨.lin k k', τ, [a.addr, b.addr]⟩) 1 + FE.ofK k' :=
    segsHold_row.mp h
  rw [rowInst_res, rowInst_arg, rowInst_arg] at h1
  exact h1

theorem loadE_spec {a₀ a₁ a₂ : Cell} (h : SegsHold c M p (loadE a₀ a₁ a₂ p).2) :
    (loadE a₀ a₁ a₂ p).1.val M = a₀.val M + FE.y * a₁.val M + FE.y * FE.y * a₂.val M := by
  have h1 : M.res (rowInst p ⟨.loadE, .E, [a₀.addr, a₁.addr, a₂.addr]⟩) =
      M.arg (rowInst p ⟨.loadE, .E, [a₀.addr, a₁.addr, a₂.addr]⟩) 0 +
        FE.y * M.arg (rowInst p ⟨.loadE, .E, [a₀.addr, a₁.addr, a₂.addr]⟩) 1 +
      FE.y * FE.y * M.arg (rowInst p ⟨.loadE, .E, [a₀.addr, a₁.addr, a₂.addr]⟩) 2 :=
    segsHold_row.mp h
  rw [rowInst_res, rowInst_arg, rowInst_arg, rowInst_arg] at h1
  exact h1

theorem assert0_spec {a g : Cell} (h : SegsAssert M p (assert0 a g p).2) :
    g.val M * a.val M = 0 := by
  have h1 : M.arg (rowInst p ⟨.assert0, .K, [a.addr, g.addr]⟩) 1 *
      M.arg (rowInst p ⟨.assert0, .K, [a.addr, g.addr]⟩) 0 = 0 := segsAssert_row.mp h
  rw [rowInst_arg, rowInst_arg] at h1
  exact h1

/-! ### On `K` cells -/

theorem mulAddK_spec {a b d : Nat} (h : SegsHold c M p (mulAdd .K (kc a) (kc b) (kc d) p).2) :
    M.k p.k = M.k a * M.k b + M.k d := by
  have := mulAdd_spec h
  simp only [mulAdd, rowRes, Cell.val, Ptr.at, Mem.rd, kc] at this
  rw [← ofK_mul, ← ofK_add] at this
  exact ofK_inj this

theorem linK_spec {k k' : FK} {a b : Nat} (h : SegsHold c M p (lin .K k k' (kc a) (kc b) p).2) :
    M.k p.k = M.k a + k * M.k b + k' := by
  have := lin_spec h
  simp only [lin, rowRes, Cell.val, Ptr.at, Mem.rd, kc] at this
  rw [← ofK_mul, ← ofK_add, ← ofK_add] at this
  exact ofK_inj this

theorem assert0K_spec {a g : Nat} (h : SegsAssert M p (assert0 (kc a) (kc g) p).2) :
    M.k g * M.k a = 0 := by
  have := assert0_spec h
  simp only [Cell.val, Mem.rd, kc] at this
  rw [← ofK_mul] at this
  exact ofK_inj this

/-- `assertEq` on `K` cells: when the gate is `1`, the cells are equal. -/
theorem assertEqKK_spec {a b g : Nat} (h : SegsHold c M p (assertEq (kc a) (kc b) (kc g) p).2)
    (hA : SegsAssert M p (assertEq (kc a) (kc b) (kc g) p).2) (hg : M.k g = 1) : M.k a = M.k b := by
  rw [assertEq, hold_bind] at h
  rw [assertEq, assert_bind] at hA
  have h1 := linK_spec h.1
  have h2 := assert0K_spec (a := p.k) hA.2
  rw [hg, one_mul, h1, one_mul, add_zero] at h2
  have := congrArg (· + M.k b) h2
  simpa [add_assoc, FK.add_self] using this

end

/-! ## Loops -/

theorem getD_map_default {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (hf : f default = default)
    (l : List α) (t : Nat) : (l.map f).getD t default = f (l.getD t default) := by
  induction l generalizing t with
  | nil => simp [hf]
  | cons x xs ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

/-- A template row with its operands resolved. -/
def resRow (p : Ptr) (dims : List Nat) (tpl : List LRow) (r : LRow) : Row :=
  ⟨r.op, r.ty, r.args.map (Opd.resolve p dims tpl)⟩

theorem mkLoop_row (p : Ptr) (dims : List Nat) (tpl : List LRow) (t : Nat) :
    (mkLoop p dims tpl).tpl.getD t default = resRow p dims tpl (tpl.getD t default) :=
  getD_map_default (resRow p dims tpl) rfl tpl t

theorem mkLoop_tw (p : Ptr) (dims : List Nat) (tpl : List LRow) (τ : Ty) :
    (mkLoop p dims tpl).tw τ = ltw τ tpl := by
  simp only [Block.tw, mkLoop, ltw, List.map_map]
  rfl

theorem mkLoop_rank (p : Ptr) (dims : List Nat) (tpl : List LRow) (τ : Ty) (t : Nat) :
    (mkLoop p dims tpl).rank τ t = lrank τ tpl t := by
  simp only [Block.rank, mkLoop, lrank, ← List.map_take, List.map_map]
  rfl

theorem instAt_clock (p : Ptr) (B : Block) (jf t : Nat) (τ : Ty) :
    (instAt p B jf t).clock τ = p.at τ + B.tw τ * jf + B.rank τ t := by
  cases τ <;> rfl

/-- The value of a template operand at flat iteration `jf` of the loop `o`. -/
def Opd.val (M : Mem) (o : LoopOut) (jf : Nat) (x : Opd) : FE :=
  M.rd (x.resolve o.p o.dims o.tpl).ty ((x.resolve o.p o.dims o.tpl).at (unflat o.dims jf))

/-- Operand `k` of template row `t` at flat iteration `jf`. -/
def LoopOut.arg (M : Mem) (o : LoopOut) (jf t k : Nat) : FE :=
  ((o.tpl.getD t default).args.getD k default).val M o jf

/-- **The relation of template row `t` at flat iteration `jf`** of the loop `o` (`RowRel` on the
resolved operands). -/
def LRel (c : Ctx) (M : Mem) (o : LoopOut) (jf t : Nat) : Prop :=
  match (o.tpl.getD t default).op with
  | .muladd => (o.cell t jf).val M = o.arg M jf t 0 * o.arg M jf t 1 + o.arg M jf t 2
  | .lin k k' => (o.cell t jf).val M = o.arg M jf t 0 + FE.ofK k * o.arg M jf t 1 + FE.ofK k'
  | .assert0 => True
  | .loadE => (o.cell t jf).val M = o.arg M jf t 0 + FE.y * o.arg M jf t 1 + FE.y * FE.y * o.arg M jf t 2
  | .fixmul => (o.cell t jf).val M = FE.ofK (c.fm (unflat o.dims jf)) * o.arg M jf t 0 + o.arg M jf t 1
  | .readd _ _ => ∃ e < c.cells (o.tpl.getD t default).ty,
      FK.x ^ e = (o.arg M jf t 0).c₀ ∧ (o.cell t jf).val M = M.rd (o.tpl.getD t default).ty e
  | .e2 f h => (o.cell t jf).val M = FE.ofK ((f.val fun k => (o.arg M jf t k).c₀).coord h)

/-- The assertion of template row `t` at flat iteration `jf`. -/
def LAssert (M : Mem) (o : LoopOut) (jf t : Nat) : Prop :=
  match (o.tpl.getD t default).op with
  | .assert0 => o.arg M jf t 1 * o.arg M jf t 0 = 0
  | _ => True

/-- The block a loop gadget emits. -/
def LoopOut.blk (o : LoopOut) : Block := mkLoop o.p o.dims o.tpl

theorem loop_apply (dims : List Nat) (tpl : List LRow) (p : Ptr) :
    loop dims tpl p = (⟨p, dims, tpl⟩, [.blk (mkLoop p dims tpl)]) := rfl

theorem instAt_loop_res (M : Mem) (o : LoopOut) (jf t : Nat) :
    M.res (instAt o.p o.blk jf t) = (o.cell t jf).val M := by
  simp only [Mem.res, instAt_clock]
  simp only [instAt, LoopOut.blk, mkLoop_row, resRow, mkLoop_tw, mkLoop_rank, LoopOut.cell,
    Cell.val]
  rw [Nat.add_right_comm]

theorem instAt_loop_arg (M : Mem) (o : LoopOut) (jf t k : Nat) :
    M.arg (instAt o.p o.blk jf t) k = o.arg M jf t k := by
  simp only [Mem.arg, Inst.arg, instAt, LoopOut.blk, mkLoop_row, resRow, LoopOut.arg, Opd.val]
  rw [getD_map_default (Opd.resolve o.p o.dims o.tpl) rfl]
  rfl

/-- **A loop row at an iteration** (`RowRel` of the instance). -/
theorem loop_rel_iff (c : Ctx) (M : Mem) (o : LoopOut) (jf t : Nat) :
    RowRel c M (instAt o.p o.blk jf t) ↔ LRel c M o jf t := by
  have hrow : (instAt o.p o.blk jf t).row = resRow o.p o.dims o.tpl (o.tpl.getD t default) :=
    mkLoop_row _ _ _ _
  have hj : (instAt o.p o.blk jf t).j = unflat o.dims jf := rfl
  unfold RowRel LRel
  rw [hrow]
  simp only [resRow, instAt_loop_res, instAt_loop_arg, hj]
  rfl

theorem loop_assert_iff (M : Mem) (o : LoopOut) (jf t : Nat) :
    Program.RowAssert M (instAt o.p o.blk jf t) ↔ LAssert M o jf t := by
  have hrow : (instAt o.p o.blk jf t).row = resRow o.p o.dims o.tpl (o.tpl.getD t default) :=
    mkLoop_row _ _ _ _
  unfold Program.RowAssert LAssert
  rw [hrow]
  simp only [resRow, instAt_loop_arg]
  exact Iff.rfl

/-- **The rows of a loop hold at every iteration.** -/
theorem loop_rel {c : Ctx} {M : Mem} {dims : List Nat} {tpl : List LRow} {p : Ptr}
    (h : SegsHold c M p (loop dims tpl p).2) {jf t : Nat} (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) : LRel c M (loop dims tpl p).1 jf t := by
  simp only [loop_apply, SegsHold] at h
  exact (loop_rel_iff c M ⟨p, dims, tpl⟩ jf t).mp (h.1 jf hjf t (by simpa [mkLoop] using ht))

theorem loop_assert {M : Mem} {dims : List Nat} {tpl : List LRow} {p : Ptr}
    (h : SegsAssert M p (loop dims tpl p).2) {jf t : Nat} (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) : LAssert M (loop dims tpl p).1 jf t := by
  simp only [loop_apply, SegsAssert] at h
  exact (loop_assert_iff M ⟨p, dims, tpl⟩ jf t).mp (h.1 jf hjf t (by simpa [mkLoop] using ht))

/-! ### A loop row of a known operation -/

section
variable {c : Ctx} {M : Mem} {o : LoopOut} {jf t : Nat}

theorem lrel_muladd {τ : Ty} {args : List Opd} (hr : o.tpl.getD t default = ⟨.muladd, τ, args⟩)
    (h : LRel c M o jf t) : (o.cell t jf).val M =
      (args.getD 0 default).val M o jf * (args.getD 1 default).val M o jf + (args.getD 2 default).val M o jf := by
  unfold LRel LoopOut.arg at h; rw [hr] at h; exact h

theorem lrel_lin {k k' : FK} {τ : Ty} {args : List Opd} (hr : o.tpl.getD t default = ⟨.lin k k', τ, args⟩)
    (h : LRel c M o jf t) : (o.cell t jf).val M =
      (args.getD 0 default).val M o jf + FE.ofK k * (args.getD 1 default).val M o jf + FE.ofK k' := by
  unfold LRel LoopOut.arg at h; rw [hr] at h; exact h

theorem lrel_readd {lo m : Nat} {τ : Ty} {args : List Opd} (hr : o.tpl.getD t default = ⟨.readd lo m, τ, args⟩)
    (h : LRel c M o jf t) : ∃ e < c.cells τ, FK.x ^ e = ((args.getD 0 default).val M o jf).c₀ ∧
      (o.cell t jf).val M = M.rd τ e := by
  unfold LRel LoopOut.arg at h; rw [hr] at h; exact h

theorem lassert_of {τ : Ty} {args : List Opd} (hr : o.tpl.getD t default = ⟨.assert0, τ, args⟩)
    (h : LAssert M o jf t) : (args.getD 1 default).val M o jf * (args.getD 0 default).val M o jf = 0 := by
  unfold LAssert LoopOut.arg at h; rw [hr] at h; exact h

end

theorem Opd.val_absK (M : Mem) (o : LoopOut) (jf : Nat) (base : Nat) (strides : List Nat) :
    (Opd.abs ⟨.K, base, strides⟩).val M o jf = FE.ofK (M.k (base + dot strides (unflat o.dims jf))) := rfl

theorem Cell.val_opd (M : Mem) (o : LoopOut) (jf : Nat) (x : Cell) :
    x.opd.val M o jf = x.val M := by
  simp only [Cell.opd, Opd.val, Opd.resolve, Cell.addr, Addr.at, Cell.val]
  rfl

/-! ### Operand values -/

theorem dot_scaled : ∀ (dims : List Nat) (w : Nat) (j : List Nat),
    dot (scaledStrides dims w) j = w * flat dims j
  | [], _, _ => by simp [scaledStrides, dot, flat]
  | d :: ds, w, [] => by simp [scaledStrides, dot, flat]
  | d :: ds, w, j :: js => by
    simp only [scaledStrides, dot, flat, dot_scaled ds]
    rw [Nat.mul_add, Nat.mul_assoc]

theorem Opd.val_abs (M : Mem) (o : LoopOut) (jf : Nat) (a : Addr) :
    (Opd.abs a).val M o jf = M.rd a.ty (a.at (unflat o.dims jf)) := rfl

theorem LoopOut.cell_val (M : Mem) (o : LoopOut) (t jf : Nat) :
    (o.cell t jf).val M = M.rd (o.tpl.getD t default).ty
      (o.p.at (o.tpl.getD t default).ty + lrank (o.tpl.getD t default).ty o.tpl t +
        ltw (o.tpl.getD t default).ty o.tpl * jf) := rfl

theorem Opd.val_cur (M : Mem) (o : LoopOut) {jf : Nat} (hjf : jf < 2 ^ o.dims.sum) (t : Nat) :
    (Opd.cur t).val M o jf = (o.cell t jf).val M := by
  simp only [Opd.val, Opd.resolve, curAddr, Addr.at, dot_scaled, flat_unflat_of_lt _ hjf,
    LoopOut.cell, Cell.val]

theorem Opd.val_prev (M : Mem) (o : LoopOut) {jf : Nat} (hjf : jf < 2 ^ o.dims.sum) (t : Nat) :
    (Opd.prev t).val M o jf = M.rd (o.tpl.getD t default).ty
      (o.p.at (o.tpl.getD t default).ty + lrank (o.tpl.getD t default).ty o.tpl t -
        ltw (o.tpl.getD t default).ty o.tpl + ltw (o.tpl.getD t default).ty o.tpl * jf) := by
  simp only [Opd.val, Opd.resolve, curAddr, Addr.at, dot_scaled, flat_unflat_of_lt _ hjf]

/-- `prev` at iteration `jf + 1` is the row's result at `jf` (when the loop's pointer is past one
iteration's cells, as after a prologue). -/
theorem Opd.val_prev_succ (M : Mem) (o : LoopOut) {jf : Nat} (hjf : jf + 1 < 2 ^ o.dims.sum) (t : Nat)
    (hp : ltw (o.tpl.getD t default).ty o.tpl ≤ o.p.at (o.tpl.getD t default).ty) :
    (Opd.prev t).val M o (jf + 1) = (o.cell t jf).val M := by
  rw [Opd.val_prev M o hjf, LoopOut.cell_val]
  congr 1
  rw [Nat.mul_succ]
  (clear * - hp; omega)

/-! ### The prologue -/

theorem prologueRow_w (init : Nat → Cell) (t : Nat) (r : LRow) (τ : Ty) :
    segsW τ (prologueRow init t r) = r.w τ := by
  rcases r with ⟨op, ty, args⟩
  cases op <;> simp [prologueRow, segsW_eq_sum, Seg.w, LRow.w, Row.w, Row.writes]

theorem prologueSegs_w (init : Nat → Cell) (τ : Ty) : ∀ (t : Nat) (tpl : List LRow),
    segsW τ (prologueSegs init t tpl) = ltw τ tpl
  | _, [] => rfl
  | t, r :: rs => by
    simp only [prologueSegs, segsW_append, prologueSegs_w init τ (t + 1) rs, ltw, List.map_cons,
      List.sum_cons, prologueRow_w]

/-- The prologue's copies: writing row `t`'s cell of iteration `−1` holds `init t`. -/
theorem prologueSegs_spec {c : Ctx} {M : Mem} (init : Nat → Cell) : ∀ (p : Ptr) (t₀ : Nat)
    (tpl : List LRow), SegsHold c M p (prologueSegs init t₀ tpl) →
    ∀ t < tpl.length, (tpl.getD t default).op ≠ .assert0 →
      M.rd (tpl.getD t default).ty (p.at (tpl.getD t default).ty + lrank (tpl.getD t default).ty tpl t) =
        (init (t₀ + t)).val M
  | _, _, [], _, t, ht, _ => absurd ht (by simp)
  | p, t₀, r :: rs, h, t, ht, hop => by
    simp only [prologueSegs] at h
    rw [segsHold_append] at h
    rcases t with _ | t
    · simp only [List.getD_cons_zero, lrank, List.take_zero, List.map_nil, List.sum_nil,
        Nat.add_zero] at hop ⊢
      rcases r with ⟨op, ty, args⟩
      have h1 : SegsHold c M p [.row ⟨.lin 0 0, ty, [(init t₀).addr, (init t₀).addr]⟩] := by
        cases op <;> first | exact absurd rfl hop | exact h.1
      have h2 := lin_spec (c := c) (M := M) (p := p) (τ := ty) (k := 0) (k' := 0)
        (a := init t₀) (b := init t₀) h1
      simp only [lin, rowRes, Cell.val, ofK_zero, zero_mul, add_zero] at h2
      exact h2
    · have ih := prologueSegs_spec init _ (t₀ + 1) rs h.2 t (by simpa using ht) (by simpa using hop)
      simp only [List.getD_cons_succ] at ih ⊢
      rw [show t₀ + (t + 1) = t₀ + 1 + t by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), ← ih]
      congr 1
      simp only [Ptr.adv, lrank, List.take_succ_cons, List.map_cons, List.sum_cons, prologueRow_w]
      generalize (rs.getD t default).ty = τ
      cases τ <;> simp only [Ptr.at] <;> (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)

theorem loopP_apply (dims : List Nat) (tpl : List LRow) (init : Nat → Cell) (p : Ptr) :
    loopP dims tpl init p =
      (⟨p.adv (prologueSegs init 0 tpl), dims, tpl⟩,
        prologueSegs init 0 tpl ++ [.blk (mkLoop (p.adv (prologueSegs init 0 tpl)) dims tpl)]) := rfl

/-- The loop of `loopP` starts one iteration's cells after the prologue's start. -/
theorem loopP_ptr (dims : List Nat) (tpl : List LRow) (init : Nat → Cell) (p : Ptr) (τ : Ty) :
    (loopP dims tpl init p).1.p.at τ = p.at τ + ltw τ tpl := by
  rw [loopP_apply]; cases τ <;> simp [Ptr.at, Ptr.adv, prologueSegs_w]

/-- **`loopP`'s rows hold** at every iteration (its loop is `(loopP …).1`). -/
theorem loopP_rel {c : Ctx} {M : Mem} {dims : List Nat} {tpl : List LRow} {init : Nat → Cell}
    {p : Ptr} (h : SegsHold c M p (loopP dims tpl init p).2) {jf t : Nat} (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) : LRel c M (loopP dims tpl init p).1 jf t := by
  rw [loopP_apply, segsHold_append] at h
  have := loop_rel (c := c) (M := M) (dims := dims) (tpl := tpl) (p := p.adv (prologueSegs init 0 tpl))
    (by simpa [loop_apply] using h.2) hjf ht
  simpa [loop_apply, loopP_apply] using this

/-- **`prev` at iteration `0` reads the prologue**: `init t`. -/
theorem loopP_prev_zero {c : Ctx} {M : Mem} {dims : List Nat} {tpl : List LRow}
    {init : Nat → Cell} {p : Ptr} (h : SegsHold c M p (loopP dims tpl init p).2) {t : Nat}
    (ht : t < tpl.length) (hop : (tpl.getD t default).op ≠ .assert0) :
    (Opd.prev t).val M (loopP dims tpl init p).1 0 = (init t).val M := by
  rw [loopP_apply, segsHold_append] at h
  have hs := prologueSegs_spec init p 0 tpl h.1 t ht hop
  rw [Nat.zero_add] at hs
  rw [Opd.val_prev M _ (Nat.two_pow_pos _), ← hs]
  have hp := loopP_ptr dims tpl init p (tpl.getD t default).ty
  simp only [loopP_apply] at hp ⊢
  rw [hp]
  congr 1
  (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - p tpl t; omega))

/-- `prev` at iteration `jf + 1` of `loopP` is the row's result at `jf`. -/
theorem loopP_prev_succ (M : Mem) (dims : List Nat) (tpl : List LRow) (init : Nat → Cell) (p : Ptr)
    {jf : Nat} (hjf : jf + 1 < 2 ^ dims.sum) (t : Nat) :
    (Opd.prev t).val M (loopP dims tpl init p).1 (jf + 1) = ((loopP dims tpl init p).1.cell t jf).val M :=
  Opd.val_prev_succ M _ hjf t (by rw [loopP_ptr]; exact Nat.le_add_left _ _)

/-! ## Addresses from bits -/

/-- A Boolean `K` cell. -/
def IsBit (M : Mem) (β : Cell) : Prop := β.ty = .K ∧ (M.k β.n = 0 ∨ M.k β.n = 1)

theorem gpow_add (a b : Nat) : gpow (a + b) = gpow a * gpow b := pow_add FK.x a b

/-- `(1 + β(G + 1))·A = G^β·A` for a bit `β` (characteristic 2). -/
theorem bit_select (A G b : FK) (hb : b = 0 ∨ b = 1) :
    b * (A + G * A + 0) + A = A * (if b = 1 then G else 1) := by
  rcases hb with rfl | rfl
  · simp [show (0 : FK) ≠ 1 from by decide]
  · simp only [one_mul, add_zero, ite_true]
    rw [add_comm A, add_assoc, FK.add_self, add_zero, mul_comm]

end Lvm.Loop.Build

end ScopeLvmQBuildLemmas

section ScopeLvm6LayOkF
-- New for lvm6 (NODE3, G0 item 3): `Lay.okB`'s run-time twin. `blocksOk`/`auxOk` filter all of `lay.xs` once per
-- block (G0: 8,524 aux blocks × 9,669 chunks, 1.1 s); the twin groups the chunks by block in one pass (a hash map)
-- and reads each block's group. `okBF_eq : okBF = okB`; the guard (`staticOk6`) calls the twin. No statement
-- changes.



/-!
# `Lay.okBF`: `Lay.okB` with the chunks grouped once

* `grpX xs`: the chunks by block (`foldr`, so each group keeps `xs`'s order); **`grpX_getD`**: block `k`'s group is
  `xs.filter (·.blk == k)`.
* `blocksOkF`, `auxOkF`: `blocksOk`, `auxOk` reading a block's chunks from a function; **`blocksOk_eq`**,
  **`auxOk_eq`**: at `fun k ↦ xs.filter (·.blk == k)` they are the originals.
* **`okBF_eq : @Lay.okBF = @Lay.okB`**.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

/-- The chunks grouped by block, each group in `xs`'s order. -/
def grpX (xs : List XChunk) : Std.HashMap ℕ (List XChunk) :=
  xs.foldr (fun c m ↦ m.insert c.blk (c :: m.getD c.blk [])) ∅

theorem grpX_getD (xs : List XChunk) (k : ℕ) : (grpX xs).getD k [] = xs.filter (·.blk == k) := by
  induction xs with
  | nil => simp [grpX]
  | cons c cs ih =>
    simp only [grpX, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_insert, List.filter_cons]
    by_cases h : c.blk = k
    · subst h
      simp [ih]
    · simp [h, ih]

/-- `blocksOk`, each block's chunks from `G`. -/
def blocksOkF (nInK : ℕ) (G : ℕ → List XChunk) : ℕ → ℕ → ℕ → List BLay → List Block → Bool
  | _, _, _, [], [] => true
  | b, sK, sE, B :: Bs, Bq :: Bqs =>
    B.dims == Bq.dims && B.stK == sK && B.stE == sE && B.twK == Bq.tw .K && B.twE == Bq.tw .E &&
      tplOk Bq.size nInK Bq.tpl B.cr B.srcK B.srcE 0 &&
      B.chK.all (chFits B.l .K) && B.chE.all (chFits B.l .E) &&
      chunksCover B.l (G b) 0 (nCon Bq) &&
      blocksOkF nInK G (b + 1) (sK + B.twK * Bq.size) (sE + B.twE * Bq.size) Bs Bqs
  | _, _, _, _, _ => false

theorem blocksOk_eq (nInK : ℕ) (xs : List XChunk) : ∀ (b sK sE : ℕ) (Bs : List BLay) (Bqs : List Block),
    blocksOk nInK xs b sK sE Bs Bqs = blocksOkF nInK (fun k ↦ xs.filter (·.blk == k)) b sK sE Bs Bqs
  | _, _, _, [], [] => rfl
  | b, sK, sE, B :: Bs, Bq :: Bqs => by
    rw [blocksOk, blocksOkF, blocksOk_eq nInK xs (b + 1) _ _ Bs Bqs]
  | _, _, _, [], _ :: _ => rfl
  | _, _, _, _ :: _, [] => rfl

/-- `auxOk`, each aux block's chunks from `G`. -/
def auxOkF (G : ℕ → List XChunk) : ℕ → List ABlk → Bool
  | _, [] => true
  | k, A :: As =>
    A.rows.all (fun r ↦ r.ops.all fun e ↦ decide (e.1 < 4) && aopFits A.l e.2.1) &&
      chunksCover A.l (G k) 0 A.rows.length && auxOkF G (k + 1) As

theorem auxOk_eq (xs : List XChunk) : ∀ (k : ℕ) (As : List ABlk),
    auxOk xs k As = auxOkF (fun k ↦ xs.filter (·.blk == k)) k As
  | _, [] => rfl
  | k, A :: As => by rw [auxOk, auxOkF, auxOk_eq xs (k + 1) As]

namespace Lay

variable (lay : Lay)

/-- `okB` with the chunks grouped once (`grpX`). -/
def okBG (G : Std.HashMap ℕ (List XChunk)) (Q : Program) : Bool :=
  lay.nInK == Q.nInK && lay.nInE == Q.nInE && lay.blocks.length == Q.blocks.length &&
    blocksOkF lay.nInK (fun k ↦ G.getD k []) 0 Q.nInK Q.nInE lay.blocks Q.blocks &&
    auxOkF (fun k ↦ G.getD k []) lay.blocks.length lay.aux &&
    xsSorted lay.xs && yregsSorted lay.yregs &&
    lay.inp.all dregFits && lay.dense.all dregFits && decide (lay.one < 2 ^ yVars) &&
    cstOk lay.cst lay.nInK lay.blocks Q.blocks

/-- **`okB`, its chunks grouped by block in one pass.** -/
def okBF (Q : Program) : Bool := lay.okBG (grpX lay.xs) Q

theorem okBF_eq : @okBF = @okB := by
  funext lay Q
  have hG : (fun k ↦ (grpX lay.xs).getD k []) = fun k ↦ lay.xs.filter (·.blk == k) := funext (grpX_getD lay.xs)
  simp only [okBF, okBG, okB, hG, ← blocksOk_eq, ← auxOk_eq]

end Lay

end Lvm.Typed

end ScopeLvm6LayOkF

section ScopeLvm6KSParams
-- New for lvm6 (WP KSA, RV4 B2): the `KS` alias regions as parameters — families of input cells laid by lanes,
-- each lane one `KS` region mapped onto an aligned window of the stack — with their `Ok` interface, the deployed
-- word map they define, and the region targets claim 49 uses.


/-!
# `KS` alias parameters

A **family** `f : KSFam` is the input cells `f.c0 + f.w·r + l` (`l < f.w` lanes, `r < 2^f.cap` rows; the first
`f.rows` rows are aliased). The layout lays it lane by lane (`f.w` regions of `2^f.cap` words, `specOf`'s
multiplicity `f.w`); lane `l`, row `r` is the stack word `f.tgt r l = f.tb + l·f.ts + r`.

* **`KSParams`**: the families; **`KSParams.cellTgt`**: an input cell's stack word (`0` off the families).
* **`cellOfWord lay y`**: the input cell whose word is `y` (the inverse of `DReg.word` on the `K` input regions).
* **`ksWOf P lay`** (`= P.cellTgt ∘ cellOfWord lay`): the deployed `KS` word map. On every lane region it is the
  shift onto `f.tb + l·f.ts`; **`ksTgt P lay r`**: a `KS` region's target base (its first word's image).
* **`KSFam.Ok`**, **`KSParams.Ok`** (the interface an instance proves once): lanes and rows fit (`0 < w`,
  `rows ≤ 2^cap`), every lane's target base is `2^cap`-aligned (CLG's `RegAff` needs aligned shifts), the
  families' cell windows are disjoint. The stack side (which family is which sponge column) is the instance's
  lemma; the guard (`Lvm6NodeKS.ksAliasPB`) and its soundness lemma are generic in `P`.
-/

set_option autoImplicit false

namespace Lvm6.KSP

open Lvm.Typed

/-- **A family of `KS` alias cells**: cells `c0 + w·r + l`, lane `l < w`, row `r < 2^cap` (aliased rows
`r < rows`); lane `l`, row `r` ↦ stack word `tb + l·ts + r`. -/
structure KSFam where
  /-- The first cell. -/
  c0 : ℕ
  /-- The lanes. -/
  w : ℕ
  /-- `log₂` of a lane's words. -/
  cap : ℕ
  /-- The aliased rows. -/
  rows : ℕ
  /-- The stack word of lane `0`, row `0`. -/
  tb : ℕ
  /-- The stack stride between lanes. -/
  ts : ℕ
  deriving Repr, Inhabited, DecidableEq

namespace KSFam

variable (f : KSFam)

/-- The cell after the family's window. -/
def cellHi : ℕ := f.c0 + f.w * 2 ^ f.cap

/-- Cell `n` lies in the family's window. -/
def holds (n : ℕ) : Bool := decide (f.c0 ≤ n ∧ n < f.cellHi)

/-- **The stack word of lane `l`, row `r`.** -/
def tgt (r l : ℕ) : ℕ := f.tb + l * f.ts + r

/-- The stack word of cell `n` (row `(n − c0)/w`, lane `(n − c0) mod w`). -/
def tgtOf (n : ℕ) : ℕ := f.tgt ((n - f.c0) / f.w) ((n - f.c0) % f.w)

/-- **A family's interface**: lanes, rows within a lane, aligned lane targets. -/
structure Ok : Prop where
  w_pos : 0 < f.w
  rows_le : f.rows ≤ 2 ^ f.cap
  aligned : ∀ l < f.w, (f.tb + l * f.ts) % 2 ^ f.cap = 0

instance : Decidable f.Ok :=
  decidable_of_iff (0 < f.w ∧ f.rows ≤ 2 ^ f.cap ∧ ∀ l < f.w, (f.tb + l * f.ts) % 2 ^ f.cap = 0)
    ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Cell `c0 + w·r + l` of the window is lane `l`, row `r`. -/
theorem tgtOf_cell (h : f.Ok) {r l : ℕ} (hl : l < f.w) : f.tgtOf (f.c0 + f.w * r + l) = f.tgt r l := by
  have hw := h.w_pos
  unfold tgtOf
  rw [show f.c0 + f.w * r + l - f.c0 = l + f.w * r by omega, Nat.add_mul_div_left _ _ hw,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, Nat.zero_add]

/-- A row `r < rows` lies in the window. -/
theorem holds_cell (h : f.Ok) {r l : ℕ} (hr : r < f.rows) (hl : l < f.w) : f.holds (f.c0 + f.w * r + l) = true := by
  have h1 : r < 2 ^ f.cap := lt_of_lt_of_le hr h.rows_le
  have h2 : f.w * r + l < f.w * 2 ^ f.cap := by
    calc f.w * r + l < f.w * r + f.w := by omega
      _ = f.w * (r + 1) := by ring
      _ ≤ f.w * 2 ^ f.cap := Nat.mul_le_mul_left _ h1
  unfold holds cellHi
  exact decide_eq_true ⟨Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _), by
    rw [Nat.add_assoc]; exact Nat.add_lt_add_left h2 _⟩

end KSFam

/-- **The `KS` alias parameters**: the families. -/
structure KSParams where
  /-- The families. -/
  fams : List KSFam
  deriving Repr, Inhabited

namespace KSParams

variable (P : KSParams)

/-- **The parameters' interface**: every family is `Ok`, the families' cell windows are disjoint. -/
structure Ok : Prop where
  fams : ∀ f ∈ P.fams, f.Ok
  disjoint : P.fams.Pairwise fun f g ↦ f.cellHi ≤ g.c0 ∨ g.cellHi ≤ f.c0

instance : Decidable P.Ok :=
  decidable_of_iff ((∀ f ∈ P.fams, f.Ok) ∧ P.fams.Pairwise fun f g ↦ f.cellHi ≤ g.c0 ∨ g.cellHi ≤ f.c0)
    ⟨fun ⟨a, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, b⟩⟩

/-- **An input cell's stack word** (the first family holding it). -/
def cellTgt (n : ℕ) : ℕ :=
  match P.fams.find? (·.holds n) with
  | some f => f.tgtOf n
  | none => 0

/-- The `specOf` entries of the families: `(first cell, end, lanes)`. -/
def regs : List (ℕ × ℕ × ℕ) := P.fams.map fun f ↦ (f.c0, f.cellHi, f.w)

/-- With disjoint windows, cell `n` of family `f`'s window has `f`'s stack word. -/
theorem cellTgt_of_mem (h : P.Ok) {f : KSFam} (hf : f ∈ P.fams) {n : ℕ} (hn : f.holds n = true) :
    P.cellTgt n = f.tgtOf n := by
  unfold cellTgt
  have hd := h.disjoint
  generalize P.fams = fs at hf hd
  induction fs with
  | nil => simp at hf
  | cons g gs ih =>
    rw [List.find?_cons]
    by_cases hg : g.holds n = true
    · rw [hg]
      rcases List.mem_cons.mp hf with rfl | hmem
      · rfl
      · have := List.rel_of_pairwise_cons hd hmem
        simp only [KSFam.holds, decide_eq_true_eq] at hg hn
        omega
    · rw [Bool.not_eq_true] at hg
      rw [hg]
      rcases List.mem_cons.mp hf with rfl | hmem
      · rw [hn] at hg; exact absurd hg (by decide)
      · exact ih hmem (List.Pairwise.of_cons hd)

end KSParams

/-! ## The targets and the cells (PFW's `KSTgt`) -/

/-- **The `C_main` targets of the `KS` aliases** (PFW `NodeLay.ks`): `Y` lane `l`, row `x` is the stack word
`yBase + l·yLane + x`, `X` lane `l`, row `i` is `xBase + l·xLane + i`; `ys` starts at `Y`'s row `rowY`, `ysl` at
`rowYl`, `md` is row `rowMd`. -/
structure KSTgt where
  yBase : ℕ
  xBase : ℕ
  yLane : ℕ
  xLane : ℕ
  rowY : ℕ
  rowYl : ℕ
  rowMd : ℕ
  deriving Repr, Inhabited, DecidableEq

/-- **The alias cells**: the four families' first cells, lanes, aliased rows and `log₂` lane lengths. -/
structure KSCells where
  xs : ℕ
  ys : ℕ
  ysl : ℕ
  md : ℕ
  xLanes : ℕ
  xRows : ℕ
  xCap : ℕ
  yLanes : ℕ
  yRows : ℕ
  yCap : ℕ
  ylRows : ℕ
  ylCap : ℕ
  deriving Repr, Inhabited, DecidableEq

namespace KSTgt

variable (T : KSTgt) (C : KSCells)

/-- `xs`: lane `l`, row `r` ↦ `X(r, l)`. -/
def xFam : KSFam := ⟨C.xs, C.xLanes, C.xCap, C.xRows, T.xBase, T.xLane⟩
/-- `ys`: lane `l`, row `r` ↦ `Y_l(rowY + r)`. -/
def yFam : KSFam := ⟨C.ys, C.yLanes, C.yCap, C.yRows, T.yBase + T.rowY, T.yLane⟩
/-- `ysl`: lane `l`, row `r` ↦ `Y_l(rowYl + r)`. -/
def ylFam : KSFam := ⟨C.ysl, C.yLanes, C.ylCap, C.ylRows, T.yBase + T.rowYl, T.yLane⟩
/-- `md`: lane `l` ↦ `Y_l(rowMd)`. -/
def mdFam : KSFam := ⟨C.md, C.yLanes, 0, 1, T.yBase + T.rowMd, T.yLane⟩

/-- **The parameters of `T` on the cells `C`.** -/
def params : KSParams := ⟨[T.xFam C, T.yFam C, T.ylFam C, T.mdFam C]⟩

theorem xFam_tgt (r l : ℕ) : (T.xFam C).tgt r l = T.xBase + l * T.xLane + r := rfl
theorem yFam_tgt (r l : ℕ) : (T.yFam C).tgt r l = T.yBase + l * T.yLane + (T.rowY + r) := by
  simp only [yFam, KSFam.tgt]; omega
theorem ylFam_tgt (r l : ℕ) : (T.ylFam C).tgt r l = T.yBase + l * T.yLane + (T.rowYl + r) := by
  simp only [ylFam, KSFam.tgt]; omega
theorem mdFam_tgt (l : ℕ) : (T.mdFam C).tgt 0 l = T.yBase + l * T.yLane + T.rowMd := by
  simp only [mdFam, KSFam.tgt]; omega

end KSTgt

/-! ## The deployed word map -/

/-- Word `y` lies in lane `l`'s words of input region `d` (all its words if it is not laned). -/
def inLane (d : DReg) (l y : ℕ) : Bool :=
  if d.lanes ≤ 1 then decide (d.bases.headD 0 ≤ y ∧ y < d.bases.headD 0 + d.n)
  else decide (d.laneBases.getD l 0 ≤ y ∧ y < d.laneBases.getD l 0 + d.n / d.lanes)

/-- **The input cell of word `y`** (`K` input regions; the inverse of `DReg.word`). -/
def cellOfWord (lay : Lay) (y : ℕ) : ℕ :=
  match lay.inp.find? (fun d ↦ d.ty == .K && (List.range (max d.lanes 1)).any fun l ↦ inLane d l y) with
  | some d =>
    if d.lanes ≤ 1 then d.lo + (y - d.bases.headD 0)
    else
      let l := ((List.range d.lanes).find? fun l ↦ inLane d l y).getD 0
      d.lo + d.lanes * (y - d.laneBases.getD l 0) + l
  | none => 0

/-- **The deployed `KS` word map**: a word goes to its input cell's stack word. -/
def ksWOf (P : KSParams) (lay : Lay) (y : ℕ) : ℕ := P.cellTgt (cellOfWord lay y)

/-- **A `KS` region's target base** (its first word's image; `ksWOf` is a shift on it when `regAffB` holds). -/
def ksTgt (P : KSParams) (lay : Lay) (r : YReg) : ℕ := ksWOf P lay r.base

end Lvm6.KSP

end ScopeLvm6KSParams

section ScopeLvmQSig



-- ===== merged from `LvmQSigLoop` (GOLF module merge: `LvmQSigLoop.lean` is now a stub importing `LvmQSig`) =====
section

/-!
# Q_sig: `K`-valued loop rows on QL's builder

New for lvm (WP-12), on QL's builder (`LvmQBuild*`, `loop_rel`, `loop_assert`, `Opd.val_cur`): the
relation of a `K` template row of a loop as an equation in `K` (`loopK_lin`, `loopK_mad`,
`loopK_as0`), with operand values `ov` (`ov_abs`, `ov_cur`). Template-row shorthands `lr`, `mr`,
`ar`; operands `oA` (fixed `K` cell), `oS` (`K` cell moving by a stride).
-/

set_option autoImplicit false

namespace Lvm.QSig

open Lvm Lvm.Loop Lvm.Loop.Build

/-- A fixed `K` operand. -/
abbrev oA (n : Nat) : Opd := .abs ⟨.K, n, []⟩

/-- A `K` operand moving by `s` per iteration of a one-dimensional loop. -/
abbrev oS (n s : Nat) : Opd := .abs ⟨.K, n, [s]⟩

/-- Template row `c = a + k·b + k'`. -/
abbrev lr (k k' : FK) (a b : Opd) : LRow := ⟨.lin k k', .K, [a, b]⟩

/-- Template row `c = a·b + d`. -/
abbrev mr (a b d : Opd) : LRow := ⟨.muladd, .K, [a, b, d]⟩

/-- Template row `gate · a = 0`. -/
abbrev ar (a gate : Opd) : LRow := ⟨.assert0, .K, [a, gate]⟩

/-- The `K` value of an operand at an iteration. -/
def ov (M : Mem) (o : LoopOut) (jf : Nat) (x : Opd) : FK :=
  M.k ((x.resolve o.p o.dims o.tpl).at (unflat o.dims jf))

/-- The resolved operand is a `K` cell. -/
def OpdK (o : LoopOut) (x : Opd) : Prop := (x.resolve o.p o.dims o.tpl).ty = .K

theorem opd_val_K {M : Mem} {o : LoopOut} {jf : Nat} {x : Opd} (h : OpdK o x) :
    x.val M o jf = FE.ofK (ov M o jf x) := by
  unfold Opd.val ov; rw [h]; rfl

theorem ov_abs (M : Mem) (o : LoopOut) (jf n : Nat) (s : List Nat) :
    ov M o jf (.abs ⟨.K, n, s⟩) = M.k (n + dot s (unflat o.dims jf)) := rfl

theorem ov_oA (M : Mem) (o : LoopOut) (jf n : Nat) : ov M o jf (oA n) = M.k n := by
  simp [ov, Opd.resolve, Addr.at, dot]

theorem ov_oS (M : Mem) (o : LoopOut) {d jf : Nat} (hd : o.dims = [d]) (hjf : jf < 2 ^ d)
    (n s : Nat) : ov M o jf (oS n s) = M.k (n + s * jf) := by
  simp [ov, Opd.resolve, Addr.at, dot, hd, Nat.mod_eq_of_lt hjf, unflat]

theorem ov_cur (M : Mem) (o : LoopOut) {jf : Nat} (hjf : jf < 2 ^ o.dims.sum) (t : Nat)
    (hK : (o.tpl.getD t default).ty = .K) : ov M o jf (.cur t) = M.k (o.cell t jf).n := by
  have := Opd.val_cur M o hjf t
  have hc : (o.cell t jf).ty = .K := hK
  have h2 : OpdK o (.cur t) := hK
  rw [opd_val_K h2, Cell.val, hc] at this
  exact ofK_inj this

theorem cell_K {M : Mem} {o : LoopOut} {t jf : Nat} (hK : (o.tpl.getD t default).ty = .K) :
    (o.cell t jf).val M = FE.ofK (M.k (o.cell t jf).n) := by
  simp only [Cell.val, LoopOut.cell, hK]; rfl

/-- **A `lin` row of a loop, in `K`.** -/
theorem loopK_lin {c : Ctx} {M : Mem} {dims : List Nat} {tpl : List LRow} {p : Ptr}
    (h : SegsHold c M p (loop dims tpl p).2) {jf t : Nat} (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) {k k' : FK} {a b : Opd} (hr : tpl.getD t default = lr k k' a b)
    (ha : OpdK (loop dims tpl p).1 a) (hb : OpdK (loop dims tpl p).1 b) :
    M.k ((loop dims tpl p).1.cell t jf).n =
      ov M (loop dims tpl p).1 jf a + k * ov M (loop dims tpl p).1 jf b + k' := by
  have hl := loop_rel h hjf ht
  have hK : ((loop dims tpl p).1.tpl.getD t default).ty = .K := by
    show (tpl.getD t default).ty = .K; rw [hr]
  unfold LRel LoopOut.arg at hl
  simp only [loop_apply] at hl hK ha hb ⊢
  rw [hr] at hl
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hl
  rw [cell_K (o := ⟨p, dims, tpl⟩) hK, opd_val_K ha, opd_val_K hb, ← ofK_mul, ← ofK_add,
    ← ofK_add] at hl
  exact ofK_inj hl

/-- **A `muladd` row of a loop, in `K`.** -/
theorem loopK_mad {c : Ctx} {M : Mem} {dims : List Nat} {tpl : List LRow} {p : Ptr}
    (h : SegsHold c M p (loop dims tpl p).2) {jf t : Nat} (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) {a b d : Opd} (hr : tpl.getD t default = mr a b d)
    (ha : OpdK (loop dims tpl p).1 a) (hb : OpdK (loop dims tpl p).1 b)
    (hd : OpdK (loop dims tpl p).1 d) :
    M.k ((loop dims tpl p).1.cell t jf).n =
      ov M (loop dims tpl p).1 jf a * ov M (loop dims tpl p).1 jf b + ov M (loop dims tpl p).1 jf d := by
  have hl := loop_rel h hjf ht
  have hK : ((loop dims tpl p).1.tpl.getD t default).ty = .K := by
    show (tpl.getD t default).ty = .K; rw [hr]
  unfold LRel LoopOut.arg at hl
  simp only [loop_apply] at hl hK ha hb hd ⊢
  rw [hr] at hl
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hl
  rw [cell_K (o := ⟨p, dims, tpl⟩) hK, opd_val_K ha, opd_val_K hb, opd_val_K hd, ← ofK_mul,
    ← ofK_add] at hl
  exact ofK_inj hl

/-- **An `assert0` row of a loop, in `K`.** -/
theorem loopK_as0 {M : Mem} {dims : List Nat} {tpl : List LRow} {p : Ptr}
    (h : SegsAssert M p (loop dims tpl p).2) {jf t : Nat} (hjf : jf < 2 ^ dims.sum)
    (ht : t < tpl.length) {a g : Opd} (hr : tpl.getD t default = ar a g)
    (ha : OpdK (loop dims tpl p).1 a) (hg : OpdK (loop dims tpl p).1 g) :
    ov M (loop dims tpl p).1 jf g * ov M (loop dims tpl p).1 jf a = 0 := by
  have hl := loop_assert h hjf ht
  unfold LAssert LoopOut.arg at hl
  simp only [loop_apply] at hl ha hg ⊢
  rw [hr] at hl
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hl
  rw [opd_val_K ha, opd_val_K hg, ← ofK_mul] at hl
  exact ofK_inj hl

end Lvm.QSig
end
-- ===== end of `LvmQSigLoop` =====

/-!
# `Q_sig`: the child's signature and header checks as a LoopIR gadget (BLUEPRINT §4.6, §11 A2–A3)

New for lvm (WP-12), written with QL's builder (`LvmQBuild`). FR's WOTS circuit rows
(`FRNodeRows4Wots*`) are BLAKE2s-era `GF(2^128)` rows over FR's own circuit IR; their logic is
followed here (three steps per chain selected by `[d < s]`, the selectors `(1 − b₀)(1 − b₁)`,
`1 − b₁`, `1 − b₀b₁`, the multiplicative checksum `Π g^{3 − dᵢ} = Π g^{2^k c_k}`, the path mux), the
rows are new.

**Inputs** (`SigIn`, `K` cells; WP-14 places them): the node flag `flag` (the gate of every
assertion), `vk`, `c_L`, `σ_leaf` (597 lanes) of the current proof; the child's header in the stream
(`hd` = the lane of `b'`, then `vk'`, `c_L'`, `s'`, `n'`, `h'`, `σ_leaf'`, BLUEPRINT §2.1); the
child's signature `σ'` (`sg`: `idx`, 133 × 4 chain lanes, 16 × 4 path lanes); the message digest
`md` (= `traceDigest tr'`); the `KS` digests (`ys` chain steps `4(3i + s) + l`, `yc` the key leaf
then the 16 path nodes `yc + 4(t + 1)`, `yls`, `yns` the statement hashes); and the `BITS`
outputs (`bi`, `bd`, `bc`, `bx`, `be`, `bp`, `bn`, `bh`, `bcl`, `bls`, laid out in `SigBits`); the
`KS` message input array `xs` (7,633 lanes, A19).

**Rows** (all `K`): constants `Z = 0`, `O = 1`; the table `T[i] = i << 8` (`i < 128`, seven
doubling loops); the 128 message chains (one loop of 28 rows) and the 5 checksum chains; the
checksum factors `x^{3 − dᵢ}`, their product tree, the ten factors `x^{2^k c_k}` and the equality;
the path mux (one loop of 12 rows over 16 levels); the header checks; `σ_leaf' = b'·σ_leaf`
(597 lanes in five loops); then **all message lanes, consecutively** (KS row `r`'s lane `l` is the
`(17 r + l)`-th of them): 399 chain steps, the key leaf (544 lanes), 16 path nodes, `leafStmt`,
`nodeStmt`; finally (A19) the gated equalities of the message lanes with the `KS` message input
array `xs` (`gXeq`).
-/

set_option autoImplicit false

namespace Lvm.QSig

open Lvm Lvm.Loop Lvm.Loop.Build

/-- The input cells of `Q_sig`. -/
structure SigIn where
  flag : Nat
  vk : Nat
  cL : Nat
  sl : Nat
  hd : Nat
  sg : Nat
  md : Nat
  ys : Nat
  yc : Nat
  yls : Nat
  yns : Nat
  bi : Nat
  bd : Nat
  bc : Nat
  bx : Nat
  be : Nat
  bp : Nat
  bn : Nat
  bh : Nat
  bcl : Nat
  bls : Nat
  /-- The `KS` message input array: row `r`'s lane `l` at `xs + 17 r + l` (A19). -/
  xs : Nat
  /-- The child's chain-length bound `n' ≤ 2^ln` (A3; `V_S`'s `parseOk` asks `n ≤ 2^logN`, so
  `ln = logN`: 20 at `P20`, 9 at `P8`; `1 ≤ ln ≤ 62`). WP-11b-QL: a parameter, was `LN = 20`. -/
  ln : Nat

/-- A word as a `K` constant. -/
abbrev w64 (u : UInt64) : FK := ⟨u⟩

/-! ## Templates -/

/-- **One WOTS chain** (28 rows): `b₀ + 1`, `b₁ + 1` (= `[d < 2]`), `[d < 1]`, `[d < 3]`; per lane the
step-2 input `[d < 1]·(out₁ + ots) + ots`, the step-3 input `[d < 2]·(out₂ + ots) + ots`, the end
`[d < 3]·(out₃ + ots) + ots`. -/
def chainTpl (d0 d1 Z O : Opd) (ots o1 o2 o3 : Nat → Opd) : List LRow :=
  [lr 0 1 d0 d0, lr 0 1 d1 d1, mr (.cur 0) (.cur 1) Z, mr d0 d1 O] ++
  (List.range 4).map (fun l => lr 1 0 (o1 l) (ots l)) ++
  (List.range 4).map (fun l => mr (.cur 2) (.cur (4 + l)) (ots l)) ++
  (List.range 4).map (fun l => lr 1 0 (o2 l) (ots l)) ++
  (List.range 4).map (fun l => mr (.cur 1) (.cur (12 + l)) (ots l)) ++
  (List.range 4).map (fun l => lr 1 0 (o3 l) (ots l)) ++
  (List.range 4).map (fun l => mr (.cur 3) (.cur (20 + l)) (ots l))

/-- The 128 message chains' operands (loop over `i`). -/
def chainM (I : SigIn) (Zn On : Nat) : List LRow :=
  chainTpl (oS I.bd 2) (oS (I.bd + 1) 2) (oA Zn) (oA On) (fun l => oS (I.sg + 1 + l) 4)
    (fun l => oS (I.ys + l) 12) (fun l => oS (I.ys + 4 + l) 12) (fun l => oS (I.ys + 8 + l) 12)

/-- Checksum chain `u < 5` (chain `128 + u`; digit bits `c_{2u}`, `c_{2u+1}`). -/
def chainC (I : SigIn) (Zn On u : Nat) : List LRow :=
  chainTpl (oA (I.bc + 2 * u)) (oA (I.bc + 2 * u + 1)) (oA Zn) (oA On)
    (fun l => oA (I.sg + 1 + 4 * (128 + u) + l))
    (fun l => oA (I.ys + 4 * (3 * (128 + u)) + l)) (fun l => oA (I.ys + 4 * (3 * (128 + u) + 1) + l))
    (fun l => oA (I.ys + 4 * (3 * (128 + u) + 2) + l))

/-- The checksum factor of a message chain: `x^{1 − b₀}`, `x^{2(1 − b₁)}`, their product. -/
def csfTpl (I : SigIn) (Zn : Nat) : List LRow :=
  [lr (FK.x + 1) FK.x (oA Zn) (oS I.bd 2), lr (FK.x ^ 2 + 1) (FK.x ^ 2) (oA Zn) (oS (I.bd + 1) 2),
    mr (.cur 0) (.cur 1) (oA Zn)]

/-- One level of a product tree: `y ↦ a[2y]·a[2y+1]`, `a[i]` at `src + st·i`. -/
def ptTpl (src st Zn : Nat) : List LRow := [mr (oS src (2 * st)) (oS (src + st) (2 * st)) (oA Zn)]

/-- One doubling level of the table `T`: `T'[2y + t] = T[y] + t·x^{14 − d}`. -/
def tTpl (d : Nat) (src : Opd) (Zn : Nat) : List LRow :=
  [lr 0 0 src (oA Zn), lr 0 (w64 ((1 : UInt64) <<< (14 - d : Nat).toUInt64)) src (oA Zn)]

/-- The path mux of level `t` (12 rows): `δ = cur + sib`, `l = b·δ + cur`, `r = b·δ + sib`. -/
def pathTpl (I : SigIn) : List LRow :=
  (List.range 4).map (fun l => lr 1 0 (oS (I.yc + l) 4) (oS (I.sg + 533 + l) 4)) ++
  (List.range 4).map (fun l => mr (oS (I.bi + 1) 1) (.cur l) (oS (I.yc + l) 4)) ++
  (List.range 4).map (fun l => mr (oS (I.bi + 1) 1) (.cur l) (oS (I.sg + 533 + l) 4))

/-- `σ_leaf'` lanes `[off, off + 2^d)`: `e = b'·σ_leaf + σ_leaf'`, gated `e = 0`. -/
def slTpl (I : SigIn) (off : Nat) : List LRow :=
  [mr (oA I.hd) (oS (I.sl + off) 1) (oS (I.hd + 18 + off) 1), ar (.cur 0) (oA I.flag)]

/-- Constant lanes `6 … 15` (or from `a`) and the final pad lane `0x80 ‖ …` at byte 135. -/
def zeroLanes (Zn n : Nat) : List LRow := (List.range n).map fun _ => lr 0 0 (oA Zn) (oA Zn)

/-- The last lane of a one-block message: the pad bit `0x80` of byte 135. -/
def padLane (Zn : Nat) : LRow := lr 0 (w64 0x8000000000000000) (oA Zn) (oA Zn)

/-- **A chain step's 17 lanes** (`tagWots ‖ enc64 j ‖ i ‖ s ‖ x`): lane 0 `j << 8 + 0x57`, lane 1
`T + x₀ << 24 + c₁`, lanes 2–4 `x_{k−1} >> 40 + x_k << 24`, lane 5 `x₃ >> 40 + 0x01 << 24`, zeros,
the pad lane. `x`'s parts are `BITS` outputs at `xb + 2k` (`shl 24`) and `+ 1` (`shr 40`). -/
def stepLanes (I : SigIn) (Zn : Nat) (T : Opd) (c1 : UInt64) (xb st : Nat) : List LRow :=
  [lr 0 (w64 0x57) (oA I.bi) (oA I.bi), lr 1 (w64 c1) T (oS xb st),
    lr 1 0 (oS (xb + 1) st) (oS (xb + 2) st), lr 1 0 (oS (xb + 3) st) (oS (xb + 4) st),
    lr 1 0 (oS (xb + 5) st) (oS (xb + 6) st), lr 0 (w64 0x1000000) (oS (xb + 7) st) (oS (xb + 7) st)] ++
  zeroLanes Zn 10 ++ [padLane Zn]

/-- The three steps of a chain (51 lanes). -/
def stepsTpl (I : SigIn) (Zn : Nat) (T : Opd) (c1 : Nat → UInt64) (xb st : Nat) : List LRow :=
  stepLanes I Zn T (c1 0) xb st ++ stepLanes I Zn T (c1 1) (xb + 8) st ++
    stepLanes I Zn T (c1 2) (xb + 16) st

/-- **Two digests after a tag** (65 bytes; `sigNode`, `nodeStmt`): parts of `a` at `aB + 2k`, of `b`
at `bB + 2k` (`shl 8`, then `shr 56`). -/
def twoLanes (Zn : Nat) (tag : UInt64) (aB bB st : Nat) : List LRow :=
  [lr 0 (w64 tag) (oS aB st) (oS aB st)] ++
  (List.range 3).map (fun k => lr 1 0 (oS (aB + 2 * k + 1) st) (oS (aB + 2 * k + 2) st)) ++
  [lr 1 0 (oS (aB + 7) st) (oS bB st)] ++
  (List.range 3).map (fun k => lr 1 0 (oS (bB + 2 * k + 1) st) (oS (bB + 2 * k + 2) st)) ++
  [lr 0 (w64 0x100) (oS (bB + 7) st) (oS (bB + 7) st)] ++ zeroLanes Zn 7 ++ [padLane Zn]

/-- **`leafStmt`'s 17 lanes** (`tagLeaf ‖ h' ‖ enc64 n'`). -/
def leafStmtLanes (I : SigIn) (Zn : Nat) : List LRow :=
  [lr 0 (w64 0x4C) (oA I.bh) (oA I.bh)] ++
  (List.range 3).map (fun k => lr 1 0 (oA (I.bh + 2 * k + 1)) (oA (I.bh + 2 * k + 2))) ++
  [lr 1 0 (oA (I.bh + 7)) (oA I.bn), lr 0 (w64 0x100) (oA (I.bn + 1)) (oA (I.bn + 1))] ++
  zeroLanes Zn 10 ++ [padLane Zn]

/-- The key leaf's lanes 0, 1. -/
def leafA (I : SigIn) : List LRow :=
  [lr 0 (w64 0x4B) (oA I.bi) (oA I.bi), lr 0 0 (oA I.be) (oA I.be)]

/-- The key leaf's lanes `2 + m` (`m < 512`): `E_m >> 56 + E_{m+1} << 8`. -/
def leafB (I : SigIn) : List LRow := [lr 1 0 (oS (I.be + 1) 2) (oS (I.be + 2) 2)]

/-- The key leaf's lanes 514 … 543. -/
def leafC (I : SigIn) (Zn : Nat) : List LRow :=
  (List.range 19).map (fun k => lr 1 0 (oA (I.be + 2 * (512 + k) + 1)) (oA (I.be + 2 * (513 + k)))) ++
  [lr 0 (w64 0x100) (oA (I.be + 2 * 531 + 1)) (oA (I.be + 2 * 531 + 1))] ++
  zeroLanes Zn 9 ++ [padLane Zn]

/-- Message lanes `[off, off + 2^d)`: `e = x[x0 + j] + xs[j]`, gated `e = 0` (A19). -/
def xeqTpl (I : SigIn) (x0 off : Nat) : List LRow :=
  [lr 1 0 (oS (x0 + off) 1) (oS (I.xs + off) 1), ar (.cur 0) (oA I.flag)]

/-! ## The gadget -/

/-- A product chain `acc · q₁ · q₂ ⋯` (`mad` with the zero cell). -/
def prodChain (Z : Cell) : Cell → List Cell → BM Cell
  | acc, [] => pure acc
  | acc, q :: qs => do
    let a ← mad acc q Z
    prodChain Z a qs

/-- The checksum side: `acc · Π_{j < n} x^{2^{k+j} c_{k+j}}` (factors `(x^{2^k} + 1)·c_k + 1`). -/
def cbitsGo (I : SigIn) (Z : Cell) : Nat → Nat → Cell → BM Cell
  | _, 0, acc => pure acc
  | k, n + 1, acc => do
    let g ← lin .K (FK.x ^ (2 ^ k) + 1) 1 Z (kc (I.bc + k))
    let a ← mad acc g Z
    cbitsGo I Z (k + 1) n a

/-- The ten checksum bit factors' product, from the one cell. -/
def cbits (I : SigIn) (Z O : Cell) : BM Cell := cbitsGo I Z 0 10 O

/-- The header checks (A3): `vk' = vk`, the root is `vk`, `b' ∈ {0,1}`, `b' = 0 ⇒ c_L' = 0`,
`1 ≤ n' ≤ 2^ln`, and the statement: `c_L = b' ? nodeStmt : leafStmt`. -/
def header (I : SigIn) (Z : Cell) (O : Cell) : BM Unit := do
  let g := kc I.flag
  let _ ← forN 4 fun l => assertEq (kc (I.hd + 1 + l)) (kc (I.vk + l)) g
  let _ ← forN 4 fun l => assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) g
  let bb ← mad (kc I.hd) (kc I.hd) (kc I.hd)
  assert0 bb g
  let nb ← addK (kc I.hd) 1
  let g0 ← mad nb g Z
  let _ ← forN 4 fun l => assert0 (kc (I.hd + 5 + l)) g0
  assert0 (kc (I.bn + 2 + I.ln + 1)) g
  let p ← mad (kc (I.bn + 2 + I.ln)) (kc (I.bn + 2 + I.ln + 2)) Z
  assert0 p g
  let qs ← forN (I.ln + 1) fun z => addK (kc (I.bn + 2 + z)) 1
  let acc ← match qs with
    | [] => pure O
    | q :: rest => prodChain Z q rest
  assert0 acc g
  let _ ← forN 4 fun l => do
    let dl ← add (kc (I.yns + l)) (kc (I.yls + l))
    let sel ← mad (kc I.hd) dl (kc (I.yls + l))
    assertEq sel (kc (I.cL + l)) g
  pure ()

/-- Constants and the table `T[i] = i << 8` (`i < 128`). -/
def gPre (I : SigIn) : BM (Cell × Cell × List LoopOut) := do
  let Z ← const .K 0 (kc I.flag)
  let O ← const .K 1 (kc I.flag)
  let t0 ← loop [0] (tTpl 0 (oA Z.n) Z.n)
  let t1 ← loop [1] (tTpl 1 (oS t0.p.k 1) Z.n)
  let t2 ← loop [2] (tTpl 2 (oS t1.p.k 1) Z.n)
  let t3 ← loop [3] (tTpl 3 (oS t2.p.k 1) Z.n)
  let t4 ← loop [4] (tTpl 4 (oS t3.p.k 1) Z.n)
  let t5 ← loop [5] (tTpl 5 (oS t4.p.k 1) Z.n)
  let t6 ← loop [6] (tTpl 6 (oS t5.p.k 1) Z.n)
  pure (Z, O, [t0, t1, t2, t3, t4, t5, t6])

/-- The checksum: factors, product tree, the ten bit factors, the equality. -/
def gCheck (I : SigIn) (Z O : Cell) : BM (LoopOut × List LoopOut × Cell) := do
  let cs ← loop [7] (csfTpl I Z.n)
  let p6 ← loop [6] (ptTpl (cs.p.k + 2) 3 Z.n)
  let p5 ← loop [5] (ptTpl p6.p.k 1 Z.n)
  let p4 ← loop [4] (ptTpl p5.p.k 1 Z.n)
  let p3 ← loop [3] (ptTpl p4.p.k 1 Z.n)
  let p2 ← loop [2] (ptTpl p3.p.k 1 Z.n)
  let p1 ← loop [1] (ptTpl p2.p.k 1 Z.n)
  let p0 ← loop [0] (ptTpl p1.p.k 1 Z.n)
  let cq ← cbits I Z O
  assertEq (p0.cell 0 0) cq (kc I.flag)
  pure (cs, [p6, p5, p4, p3, p2, p1, p0], cq)

/-- `σ_leaf' = b'·σ_leaf`, gated (597 lanes). -/
def gSl (I : SigIn) : BM Unit := do
  let _ ← loop [9] (slTpl I 0)
  let _ ← loop [6] (slTpl I 512)
  let _ ← loop [4] (slTpl I 576)
  let _ ← loop [2] (slTpl I 592)
  let _ ← loop [0] (slTpl I 596)
  pure ()

/-- **The message lanes are the `KS` inputs** (A19): `x[x0 + j] = xs[j]`, gated, for `j < 7633`
(`7633 = 4096 + 2048 + 1024 + 256 + 128 + 64 + 16 + 1`). -/
def gXeq (I : SigIn) (x0 : Nat) : BM Unit := do
  let _ ← loop [12] (xeqTpl I x0 0)
  let _ ← loop [11] (xeqTpl I x0 4096)
  let _ ← loop [10] (xeqTpl I x0 6144)
  let _ ← loop [8] (xeqTpl I x0 7168)
  let _ ← loop [7] (xeqTpl I x0 7424)
  let _ ← loop [6] (xeqTpl I x0 7552)
  let _ ← loop [4] (xeqTpl I x0 7616)
  let _ ← loop [0] (xeqTpl I x0 7632)
  pure ()

/-- The messages' loops, in KS row order. -/
structure MsgOut where
  xm : LoopOut
  xc : List LoopOut
  la : LoopOut
  lb : LoopOut
  lc : LoopOut
  xp : LoopOut
  xls : LoopOut
  xns : LoopOut

/-- All message lanes, consecutively. -/
def gMsg (I : SigIn) (Zn Tb : Nat) : BM MsgOut := do
  let xm ← loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24)
  let xc ← forN 5 fun u => loop [] (stepsTpl I Zn (oA Zn)
    (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
    (I.bx + 24 * (128 + u)) 0)
  let la ← loop [] (leafA I)
  let lb ← loop [9] (leafB I)
  let lc ← loop [] (leafC I Zn)
  let xp ← loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)
  let xls ← loop [] (leafStmtLanes I Zn)
  let xns ← loop [] (twoLanes Zn 0x4E I.bcl I.bls 0)
  pure ⟨xm, xc, la, lb, lc, xp, xls, xns⟩

/-- What `Q_sig` returns. -/
structure SigOut where
  pre : Cell × Cell × List LoopOut
  cm : LoopOut
  cc : List LoopOut
  ck : LoopOut × List LoopOut × Cell
  pa : LoopOut
  msg : MsgOut
  /-- The first message lane (KS row `r`'s lane `l` is the cell `x0 + 17 r + l`). -/
  x0 : Nat

/-- The cell of `T[0]` (the last doubling level). -/
def Tbase (pre : Cell × Cell × List LoopOut) : Nat := (pre.2.2.getD 6 ⟨⟨0, 0⟩, [], []⟩).p.k

/-- **`Q_sig`.** -/
def qsig (I : SigIn) : BM SigOut := do
  let pre ← gPre I
  let cm ← loop [7] (chainM I pre.1.n pre.2.1.n)
  let cc ← forN 5 fun u => loop [] (chainC I pre.1.n pre.2.1.n u)
  let ck ← gCheck I pre.1 pre.2.1
  let pa ← loop [4] (pathTpl I)
  header I pre.1 pre.2.1
  assert0 (kc (I.bi + 17)) (kc I.flag)
  gSl I
  let px ← getPtr
  let msg ← gMsg I pre.1.n (Tbase pre)
  gXeq I px.k
  pure ⟨pre, cm, cc, ck, pa, msg, px.k⟩

end Lvm.QSig

end ScopeLvmQSig

section ScopeLvm6GspRows
-- New for lvm6 (GSP, guard speed): the template-row counts without lists, and `Lay.okB`'s run-time twin on them.
-- `Block.tw` maps every row through `Row.w` (an `Option` equality) and sums the list: 215 ms for `tw .K` over the
-- deployed program's 282,742 template rows, where one pass that matches the row costs about 20 ms. `okB` takes
-- `tw .K`, `tw .E` and `nCon` of every block; `auxOk` recomputes `2^l` per operand; `cstOk` the constant regions'
-- lengths per alias target. The twins here count by matching, in one accumulated pass. No statement changes.


/-!
# Row counts in one pass, and `okBH` (`Lay.okB`)

* `wF τ r` (`Row.w` by matching; **`wF_eq`**), `twF τ B` (**`twF_eq : twF τ B = B.tw τ`**), `nConF B`
  (**`nConF_eq`**), `cntF B` (the three in one pass; **`cntF_eq`**), `cellsF Q τ` (**`cellsF_eq : cellsF Q τ = Q.cells τ`**).
* `tplOkH` (**`tplOkH_eq`**: `tplOk` with the constraint-rank test and `srcOk`'s `slot` case by matching).
* `blocksOkH`, `auxOkH`, `cstOkH`: `blocksOkF`, `auxOkF`, `cstOk` with those counts and `tplOkH`, `2^l - 1` once per auxiliary
  block, the constant regions as `(start, length)`; each equal to its original.
* **`okBH_eq : okBH lay Q = lay.okB Q`**.
-/

set_option autoImplicit false

namespace Lvm6.Gsp

open Lvm.Loop Lvm.Typed

/-! ## Counts -/

/-- `Row.w τ r` by matching on the row. -/
def wF (τ : Ty) (r : Row) : ℕ :=
  match r.op, r.ty, τ with
  | .assert0, _, _ => 0
  | _, .K, .K => 1
  | _, .E, .E => 1
  | _, _, _ => 0

theorem wF_eq (τ : Ty) (r : Row) : wF τ r = r.w τ := by
  obtain ⟨op, ty, args⟩ := r
  cases op <;> cases ty <;> cases τ <;> simp [wF, Row.w, Row.writes]

/-- `Σ wF τ` over the rows, accumulated. -/
def twGo (τ : Ty) : List Row → ℕ → ℕ
  | [], a => a
  | r :: rs, a => twGo τ rs (a + wF τ r)

theorem twGo_eq (τ : Ty) : ∀ (rs : List Row) (a : ℕ), twGo τ rs a = a + (rs.map (Row.w τ)).sum
  | [], a => by simp [twGo]
  | r :: rs, a => by
    rw [twGo, twGo_eq τ rs, wF_eq, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- **`Block.tw` in one pass.** -/
def twF (τ : Ty) (B : Block) : ℕ := twGo τ B.tpl 0

theorem twF_eq (τ : Ty) (B : Block) : twF τ B = B.tw τ := by
  rw [twF, twGo_eq, Nat.zero_add, Block.tw]

theorem twF_fun (τ : Ty) : twF τ = fun B ↦ B.tw τ := funext (twF_eq τ)

/-- The constraint rows, counted. -/
def conGo : List Row → ℕ → ℕ
  | [], a => a
  | r :: rs, a => conGo rs (if Row.isCon r then a + 1 else a)

theorem conGo_eq : ∀ (rs : List Row) (a : ℕ), conGo rs a = a + (rs.filter Row.isCon).length
  | [], a => by simp [conGo]
  | r :: rs, a => by
    rw [conGo, conGo_eq rs, List.filter_cons]
    split <;> simp [Nat.add_assoc, Nat.add_comm 1]

/-- **`nCon` in one pass.** -/
def nConF (B : Block) : ℕ := conGo B.tpl 0

theorem nConF_eq (B : Block) : nConF B = nCon B := by
  rw [nConF, conGo_eq, Nat.zero_add, nCon]

/-- `(tw .K, tw .E, nCon)` of a template in one pass. -/
def cntGo : List Row → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | [], a, b, c => (a, b, c)
  | r :: rs, a, b, c => cntGo rs (a + wF .K r) (b + wF .E r) (if Row.isCon r then c + 1 else c)

theorem cntGo_eq : ∀ (rs : List Row) (a b c : ℕ), cntGo rs a b c = (twGo .K rs a, twGo .E rs b, conGo rs c)
  | [], _, _, _ => rfl
  | r :: rs, a, b, c => by
    rw [cntGo, twGo, twGo, conGo]
    exact cntGo_eq rs _ _ _

/-- **A block's counts in one pass**: `(tw .K, tw .E, nCon)`. -/
def cntF (B : Block) : ℕ × ℕ × ℕ := cntGo B.tpl 0 0 0

theorem cntF_eq (B : Block) : cntF B = (B.tw .K, B.tw .E, nCon B) := by
  rw [cntF, cntGo_eq, ← twF, ← twF, ← nConF, twF_eq, twF_eq, nConF_eq]

/-- The cells the blocks write, accumulated. -/
def startGo (τ : Ty) : List Block → ℕ → ℕ
  | [], a => a
  | B :: Bs, a => startGo τ Bs (a + twF τ B * B.size)

theorem startGo_eq (τ : Ty) :
    ∀ (Bs : List Block) (a : ℕ), startGo τ Bs a = a + (Bs.map fun B ↦ B.tw τ * B.size).sum
  | [], a => by simp [startGo]
  | B :: Bs, a => by
    rw [startGo, startGo_eq τ Bs, twF_eq, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- **`Program.cells` in one pass.** -/
def cellsF (Q : Program) (τ : Ty) : ℕ := startGo τ Q.blocks (Q.nIn τ)

theorem cellsF_eq (Q : Program) (τ : Ty) : cellsF Q τ = Q.cells τ := by
  rw [cellsF, startGo_eq, Program.cells, Program.start, List.take_length]

/-! ## `okB` -/

/-- `c == (if isC then some rC else none)` by matching. -/
def conOk (c : Option ℕ) (isC : Bool) (rC : ℕ) : Bool :=
  match c, isC with
  | some x, true => x == rC
  | none, false => true
  | _, _ => false

theorem conOk_eq (c : Option ℕ) (isC : Bool) (rC : ℕ) : conOk c isC rC = (c == if isC then some rC else none) := by
  cases c <;> cases isC <;> simp [conOk]

/-- A `loadE` operation. -/
def isLoadE : Op → Bool
  | .loadE => true
  | _ => false

theorem isLoadE_eq (o : Op) : (o.kind != .loadE) = !isLoadE o := by
  rcases o with _ | _ | _ | _ | _ | _ | ⟨f, h⟩
  all_goals try rfl
  cases f <;> rfl

/-- `srcOk`, the `slot` case by `isLoadE`. -/
def srcOkH (r : Row) (size nInK : ℕ) : CSrc → Bool
  | .slot _ => !isLoadE r.op
  | s => srcOk r size nInK s

theorem srcOkH_eq (r : Row) (size nInK : ℕ) (s : CSrc) : srcOkH r size nInK s = srcOk r size nInK s := by
  cases s <;> simp only [srcOkH, srcOk, isLoadE_eq]

/-- `tplOk` with `conOk`, `srcOkH`. -/
def tplOkH (size nInK : ℕ) : List Row → List (Option ℕ) → List CSrc → List CSrc → ℕ → Bool
  | [], cr, sK, sE, _ => cr.isEmpty && sK.isEmpty && sE.isEmpty
  | _ :: _, [], _, _, _ => false
  | r :: rs, c :: cr, sK, sE, rC =>
    let isC := Row.isCon r
    let okC := conOk c isC rC
    let rC' := if isC then rC + 1 else rC
    match r.writes, sK, sE with
    | some .K, s :: sK', _ => okC && srcOkH r size nInK s && tplOkH size nInK rs cr sK' sE rC'
    | some .E, _, s :: sE' => okC && srcOkH r size nInK s && tplOkH size nInK rs cr sK sE' rC'
    | none, _, _ => okC && tplOkH size nInK rs cr sK sE rC'
    | _, _, _ => false

theorem tplOkH_eq (size nInK : ℕ) : ∀ (rs : List Row) (cr : List (Option ℕ)) (sK sE : List CSrc) (rC : ℕ),
    tplOkH size nInK rs cr sK sE rC = tplOk size nInK rs cr sK sE rC
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | r :: rs, c :: cr, sK, sE, rC => by
    simp only [tplOkH, tplOk, conOk_eq, srcOkH_eq, tplOkH_eq size nInK rs]
    rfl

/-- `blocksOkF` with the counts in one pass. -/
def blocksOkH (nInK : ℕ) (G : ℕ → List XChunk) : ℕ → ℕ → ℕ → List BLay → List Block → Bool
  | _, _, _, [], [] => true
  | b, sK, sE, B :: Bs, Bq :: Bqs =>
    let c := cntF Bq
    B.dims == Bq.dims && B.stK == sK && B.stE == sE && B.twK == c.1 && B.twE == c.2.1 &&
      tplOkH Bq.size nInK Bq.tpl B.cr B.srcK B.srcE 0 &&
      B.chK.all (chFits B.l .K) && B.chE.all (chFits B.l .E) &&
      chunksCover B.l (G b) 0 c.2.2 &&
      blocksOkH nInK G (b + 1) (sK + B.twK * Bq.size) (sE + B.twE * Bq.size) Bs Bqs
  | _, _, _, _, _ => false

theorem blocksOkH_eq (nInK : ℕ) (G : ℕ → List XChunk) : ∀ (b sK sE : ℕ) (Bs : List BLay) (Bqs : List Block),
    blocksOkH nInK G b sK sE Bs Bqs = blocksOkF nInK G b sK sE Bs Bqs
  | _, _, _, [], [] => rfl
  | b, sK, sE, B :: Bs, Bq :: Bqs => by
    simp only [blocksOkH, blocksOkF, blocksOkH_eq nInK G (b + 1) _ _ Bs Bqs, cntF_eq, tplOkH_eq]
  | _, _, _, [], _ :: _ => rfl
  | _, _, _, _ :: _, [] => rfl

/-- `aopFits l` with `m = 2^l - 1` given. -/
def aopFitsM (m : ℕ) : AOp → Bool
  | .word base stride => decide (base + stride * m < 2 ^ yVars)
  | _ => true

theorem aopFitsM_eq (l : ℕ) (o : AOp) : aopFitsM (2 ^ l - 1) o = aopFits l o := by
  cases o <;> rfl

/-- `auxOkF`, `2^l - 1` once per block. -/
def auxOkH (G : ℕ → List XChunk) : ℕ → List ABlk → Bool
  | _, [] => true
  | k, A :: As =>
    (let m := 2 ^ A.l - 1
     A.rows.all fun r ↦ r.ops.all fun e ↦ decide (e.1 < 4) && aopFitsM m e.2.1) &&
      chunksCover A.l (G k) 0 A.rows.length && auxOkH G (k + 1) As

theorem auxOkH_eq (G : ℕ → List XChunk) : ∀ (k : ℕ) (As : List ABlk), auxOkH G k As = auxOkF G k As
  | _, [] => rfl
  | k, A :: As => by simp only [auxOkH, auxOkF, aopFitsM_eq, auxOkH_eq G (k + 1) As]

/-- `cstMiss` on the regions' `(start, length)`. -/
def cstMissL (cl : List (ℕ × ℕ)) (lo hi : ℕ) : Bool := cl.all fun r ↦ hi < r.1 || r.1 + r.2 ≤ lo

theorem cstMissL_eq (cst : List (ℕ × List Lvm.FK)) (lo hi : ℕ) :
    cstMissL (cst.map fun r ↦ (r.1, r.2.length)) lo hi = cstMiss cst lo hi := by
  simp only [cstMissL, cstMiss, List.all_map, Function.comp_def]

/-- `cstOk`, the regions' lengths once, `loadE` by matching. -/
def cstOkH (cst : List (ℕ × List Lvm.FK)) (nInK : ℕ) (blocks : List BLay) (Qb : List Block) : Bool :=
  let cl := cst.map fun r ↦ (r.1, r.2.length)
  cl.all (fun r ↦ decide (r.1 + r.2 ≤ nInK)) &&
    (Qb.all fun B ↦ B.tpl.all fun r ↦ !isLoadE r.op || r.args.all fun a ↦
      cstMissL cl a.base (a.base + dot a.strides (B.dims.map fun d ↦ 2 ^ d - 1))) &&
    blocks.all fun B ↦ B.srcK.all fun s ↦ match s with
      | .alias tgt => tgt.all fun n ↦ cstMissL cl n n
      | _ => true

theorem cstOkH_eq (cst : List (ℕ × List Lvm.FK)) (nInK : ℕ) (blocks : List BLay) (Qb : List Block) :
    cstOkH cst nInK blocks Qb = cstOk cst nInK blocks Qb := by
  simp only [cstOkH, cstOk, ← cstMissL_eq, isLoadE_eq, List.all_map, Function.comp_def]
  rfl

/-- **`Lay.okB`, the counts in one pass** (the chunks grouped once, as `okBF`). -/
def okBH (lay : Lay) (Q : Program) : Bool :=
  let G := grpX lay.xs
  lay.nInK == Q.nInK && lay.nInE == Q.nInE && lay.blocks.length == Q.blocks.length &&
    blocksOkH lay.nInK (fun k ↦ G.getD k []) 0 Q.nInK Q.nInE lay.blocks Q.blocks &&
    auxOkH (fun k ↦ G.getD k []) lay.blocks.length lay.aux &&
    xsSorted lay.xs && yregsSorted lay.yregs &&
    lay.inp.all dregFits && lay.dense.all dregFits && decide (lay.one < 2 ^ yVars) &&
    cstOkH lay.cst lay.nInK lay.blocks Q.blocks

theorem okBH_eq (lay : Lay) (Q : Program) : okBH lay Q = lay.okB Q := by
  rw [← Lay.okBF_eq]
  simp only [okBH, Lay.okBF, Lay.okBG, blocksOkH_eq, auxOkH_eq, cstOkH_eq]

end Lvm6.Gsp

end ScopeLvm6GspRows
end BroadPackedBundle0105

section BroadLvmQSigPre
-- ===== merged from `LvmQSigChain` (GOLF module merge: `LvmQSigChain.lean` is now a stub importing `LvmQSigPre`) =====
section

/-!
# `Q_sig`: what the loop templates compute

New for lvm (WP-12). Per template of `LvmQSig`, in every memory where its rows hold:
* `chain_spec`: a WOTS chain's step inputs and end are the mux of `[d < s]` (FR `wots_chain_sound`'s
  `hsel`/`hend` hypotheses);
* `csf_spec`: the checksum factor is `x^{3 − d}`; `pt_spec`: a product-tree level; `t_spec`: a
  doubling level of `T`;
* `path_spec`: the path mux orders `(cur, sib)` by the index bit.
-/

set_option autoImplicit false

namespace Lvm.QSig

open Lvm Lvm.Loop Lvm.Loop.Build

/-- The value of row `t`'s cell at iteration `jf` of a loop. -/
abbrev cv (M : Mem) (o : LoopOut) (t jf : Nat) : FK := M.k (o.cell t jf).n

/-- A Boolean `K` value as a number. -/
def bnat (b : FK) : Nat := if b = 1 then 1 else 0

theorem FK.one_add_one : (1 : FK) + 1 = 0 := FK.add_self 1

theorem mux_eq {s a b : FK} (hs : s = 0 ∨ s = 1) :
    s * (a + b) + b = if s = 1 then a else b := by
  rcases hs with rfl | rfl
  · simp [show ¬ ((0 : FK) = 1) from by decide]
  · simp only [one_mul, if_true]; rw [add_assoc, FK.add_self, add_zero]

section chain

variable {c : Ctx} {M : Mem} {dims : List Nat} {p : Ptr} {d0 d1 Z O : Opd}
  {ots o1 o2 o3 : Nat → Opd}

/-- **One WOTS chain**: with Boolean digit bits `b₀, b₁` (`d = b₀ + 2 b₁`), lane `l`'s step-2 input
is `out₁` if `d < 1`, its step-3 input `out₂` if `d < 2`, its end `out₃` if `d < 3`, else the signed
value `ots`. -/
theorem chain_spec
    (h : SegsHold c M p (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).2)
    {jf : Nat} (hjf : jf < 2 ^ dims.sum)
    (hK : ∀ x ∈ [d0, d1, Z, O], OpdK (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 x)
    (hKl : ∀ l < 4, ∀ x ∈ [ots l, o1 l, o2 l, o3 l],
      OpdK (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 x)
    (hZ : ov M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 jf Z = 0)
    (hO : ov M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 jf O = 1)
    {b0 b1 : FK} (hv0 : ov M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 jf d0 = b0)
    (hv1 : ov M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 jf d1 = b1)
    (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1) {l : Nat} (hl : l < 4) :
    cv M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 (8 + l) jf =
        (if bnat b0 + 2 * bnat b1 < 1 then ov M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 jf (o1 l)
          else ov M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 jf (ots l)) ∧
      cv M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 (16 + l) jf =
        (if bnat b0 + 2 * bnat b1 < 2 then ov M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 jf (o2 l)
          else ov M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 jf (ots l)) ∧
      cv M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 (24 + l) jf =
        (if bnat b0 + 2 * bnat b1 < 3 then ov M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 jf (o3 l)
          else ov M (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 jf (ots l)) := by
  set o := (loop dims (chainTpl d0 d1 Z O ots o1 o2 o3) p).1 with ho
  have hlen : (chainTpl d0 d1 Z O ots o1 o2 o3).length = 28 := by simp [chainTpl]
  have hcur : ∀ t < 28, OpdK o (.cur t) := fun t ht => by
    show ((chainTpl d0 d1 Z O ots o1 o2 o3).getD t default).ty = .K
    have hm : (chainTpl d0 d1 Z O ots o1 o2 o3).map LRow.ty = List.replicate 28 .K := rfl
    rw [← List.getD_map (f := LRow.ty), hm]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact ht), List.getElem_replicate]
  have ovc : ∀ t < 28, ov M o jf (.cur t) = cv M o t jf := fun t ht =>
    ov_cur M o hjf t (hcur t ht)
  have hd0 := hK d0 (by simp); have hd1 := hK d1 (by simp)
  have hZK := hK Z (by simp); have hOK := hK O (by simp)
  obtain ⟨hots, ho1, ho2, ho3⟩ : OpdK o (ots l) ∧ OpdK o (o1 l) ∧ OpdK o (o2 l) ∧ OpdK o (o3 l) :=
    ⟨hKl l hl _ (by simp), hKl l hl _ (by simp), hKl l hl _ (by simp), hKl l hl _ (by simp)⟩
  have r0 := loopK_lin h hjf (t := 0) (by (clear * - hlen; omega)) rfl hd0 hd0
  have r1 := loopK_lin h hjf (t := 1) (by (clear * - hlen; omega)) rfl hd1 hd1
  have r2 := loopK_mad h hjf (t := 2) (by (clear * - hlen; omega)) rfl (hcur 0 (by (clear * -; omega))) (hcur 1 (by (clear * -; omega))) hZK
  have r3 := loopK_mad h hjf (t := 3) (by (clear * - hlen; omega)) rfl hd0 hd1 hOK
  have g4 : (chainTpl d0 d1 Z O ots o1 o2 o3).getD (4 + l) default = lr 1 0 (o1 l) (ots l) := by
    interval_cases l <;> rfl
  have g8 : (chainTpl d0 d1 Z O ots o1 o2 o3).getD (8 + l) default = mr (.cur 2) (.cur (4 + l)) (ots l) := by
    interval_cases l <;> rfl
  have g12 : (chainTpl d0 d1 Z O ots o1 o2 o3).getD (12 + l) default = lr 1 0 (o2 l) (ots l) := by
    interval_cases l <;> rfl
  have g16 : (chainTpl d0 d1 Z O ots o1 o2 o3).getD (16 + l) default =
      mr (.cur 1) (.cur (12 + l)) (ots l) := by
    interval_cases l <;> rfl
  have g20 : (chainTpl d0 d1 Z O ots o1 o2 o3).getD (20 + l) default = lr 1 0 (o3 l) (ots l) := by
    interval_cases l <;> rfl
  have g24 : (chainTpl d0 d1 Z O ots o1 o2 o3).getD (24 + l) default =
      mr (.cur 3) (.cur (20 + l)) (ots l) := by
    interval_cases l <;> rfl
  have r4 := loopK_lin h hjf (by (clear * - hl hlen; omega)) g4 ho1 hots
  have r8 := loopK_mad h hjf (by (clear * - hl hlen; omega)) g8 (hcur 2 (by (clear * -; omega))) (hcur _ (by (clear * - hl; omega))) hots
  have r12 := loopK_lin h hjf (by (clear * - hl hlen; omega)) g12 ho2 hots
  have r16 := loopK_mad h hjf (by (clear * - hl hlen; omega)) g16 (hcur 1 (by (clear * -; omega))) (hcur _ (by (clear * - hl; omega))) hots
  have r20 := loopK_lin h hjf (by (clear * - hl hlen; omega)) g20 ho3 hots
  have r24 := loopK_mad h hjf (by (clear * - hl hlen; omega)) g24 (hcur 3 (by (clear * -; omega))) (hcur _ (by (clear * - hl; omega))) hots
  simp only [← ho] at r0 r1 r2 r3 r4 r8 r12 r16 r20 r24
  simp only [one_mul, zero_mul, add_zero] at r0 r1 r4 r12 r20
  have e2 := ovc 2 (by (clear * -; omega)); have e1 := ovc 1 (by (clear * -; omega)); have e3 := ovc 3 (by (clear * -; omega))
  have e0 := ovc 0 (by (clear * -; omega)); have e4 := ovc (4 + l) (by (clear * - hl; omega))
  have e12 := ovc (12 + l) (by (clear * - hl; omega)); have e20 := ovc (20 + l) (by (clear * - hl; omega))
  simp only [cv] at e0 e1 e2 e3 e4 e12 e20 ⊢
  rw [e0, e1, hZ, add_zero] at r2
  rw [hO] at r3
  rw [e2, e4, r2, r0, r1, r4] at r8
  rw [e1, e12, r1, r12] at r16
  rw [e3, e20, r3, r20] at r24
  rw [r8, r16, r24]
  rw [hv0, hv1] at *
  have h10 : ¬ ((1 : FK) = 0) := by decide
  have h01 : ¬ ((0 : FK) = 1) := by decide
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
    simp [bnat, h01, FK.one_add_one, add_assoc, FK.add_self]

end chain

end Lvm.QSig
end
-- ===== end of `LvmQSigChain` =====

/-!
# `Q_sig`: constants and the table `T[i] = i << 8`

New for lvm (WP-12). `gPre_spec`: in every memory where `gPre`'s rows hold, `Z = 0`, `O = 1` and
the cells `Tbase + i` hold `i << 8` (`i < 128`), the byte `i` a chain step's lane 1 carries.
-/

set_option autoImplicit false

namespace Lvm.QSig

open Lvm Lvm.Loop Lvm.Loop.Build

/-- The doubling levels' values: level `d + 1` at index `q` is level `d` at `q / 2` plus bit
`q mod 2` at `x^{14 − d}`. -/
def tv : Nat → Nat → FK
  | 0, _ => 0
  | d + 1, q => tv d (q / 2) + (if q % 2 = 1 then w64 ((1 : UInt64) <<< (14 - d : Nat).toUInt64) else 0)

/-- `tv` on the words as natural numbers (GOLF3: the kernel computes `ℕ`'s operations natively). -/
private def tvN : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, q => tvN d (q / 2) ^^^ (if q % 2 = 1 then ((1 : UInt64) <<< (14 - d : Nat).toUInt64).toNat else 0)

private theorem tv_toNat : ∀ d q : Nat, (tv d q).val.toNat = tvN d q
  | 0, _ => rfl
  | d + 1, q => by
    rw [tv, tvN, FK.add_toNat, tv_toNat d]
    split_ifs <;> rfl

theorem tv_seven : ∀ q < 128, tv 7 q = w64 (q.toUInt64 <<< (8 : Nat).toUInt64) := by
  have h : ∀ q < 128, tvN 7 q = (q.toUInt64 <<< (8 : Nat).toUInt64).toNat := by decide +kernel
  intro q hq
  rw [FK.eq_iff_toNat, tv_toNat]
  exact h q hq

theorem cell_lin1 (o : LoopOut) (t jf : Nat) (ht : t < o.tpl.length)
    (hw : ∀ r ∈ o.tpl, r.op ≠ .assert0 ∧ r.ty = .K) :
    (o.cell t jf).n = o.p.k + t + o.tpl.length * jf := by
  have hall : ∀ r ∈ o.tpl, LRow.w .K r = 1 := fun r hr => by
    obtain ⟨h1, h2⟩ := hw r hr
    obtain ⟨op, ty, args⟩ := r
    simp only at h1 h2; subst h2
    cases op <;> simp_all [LRow.w, Row.w, Row.writes]
  have hK : (o.tpl.getD t default).ty = .K := by
    rw [List.getD_eq_getElem _ _ ht]; exact (hw _ (List.getElem_mem ht)).2
  have hrank : lrank .K o.tpl t = t := by
    unfold lrank
    rw [List.map_congr_left (l := o.tpl.take t) (g := fun _ => 1)
      (fun r hr => hall r (List.mem_of_mem_take hr))]
    simp; (clear * - ht; omega)
  have htw : ltw .K o.tpl = o.tpl.length := by
    unfold ltw
    rw [List.map_congr_left (g := fun _ => 1) hall]
    simp
  simp only [LoopOut.cell, hK, Ptr.at, hrank, htw]

/-- **One doubling level.** -/
theorem tlev_spec {c : Ctx} {M : Mem} {d : Nat} {src : Opd} {Zn : Nat} {p : Ptr}
    (h : SegsHold c M p (loop [d] (tTpl d src Zn) p).2) (hs : OpdK (loop [d] (tTpl d src Zn) p).1 src)
    (hZ : M.k Zn = 0) {q : Nat} (hq : q < 2 ^ (d + 1)) :
    M.k (p.k + q) = ov M (loop [d] (tTpl d src Zn) p).1 (q / 2) src +
      (if q % 2 = 1 then w64 ((1 : UInt64) <<< (14 - d : Nat).toUInt64) else 0) := by
  have hy : q / 2 < 2 ^ ([d].sum) := by simp; rw [pow_succ] at hq; (clear * - hq; omega)
  have hZK : OpdK (loop [d] (tTpl d src Zn) p).1 (oA Zn) := rfl
  have hc : ∀ t < 2, ((loop [d] (tTpl d src Zn) p).1.cell t (q / 2)).n = p.k + t + 2 * (q / 2) :=
    fun t ht => cell_lin1 _ t _ (by simpa [loop_apply, tTpl] using ht)
      (fun r hr => by simp [loop_apply, tTpl] at hr; rcases hr with rfl | rfl <;> simp)
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
  · have r := loopK_lin h hy (t := 0) (by simp [tTpl]) rfl hs hZK
    rw [hc 0 (by (clear * -; omega)), ov_oA, hZ] at r
    rw [show p.k + q = p.k + 0 + 2 * (q / 2) by (clear * - h0; omega), r, h0]; simp
  · have r := loopK_lin h hy (t := 1) (by simp [tTpl]) rfl hs hZK
    rw [hc 1 (by (clear * -; omega)), ov_oA, hZ] at r
    rw [show p.k + q = p.k + 1 + 2 * (q / 2) by (clear * - h1; omega), r, h1]; simp

end Lvm.QSig

namespace Lvm.QSig
open Lvm Lvm.Loop Lvm.Loop.Build

theorem const_K_spec {c : Ctx} {M : Mem} {p : Ptr} {k' : FK} {a : Nat}
    (h : SegsHold c M p (const .K k' (kc a) p).2) : M.k (const .K k' (kc a) p).1.n = k' := by
  have := linK_spec h
  simp only [const, lin, rowRes, Ptr.at] at this ⊢
  rw [this, one_mul, FK.add_self, zero_add]

/-- **Sequencing, hold only**: a postcondition of `m >>= f` from `m`'s rows and `f`'s at any pointer. -/
theorem seqH {α β : Type} {c : Ctx} {M : Mem} {m : BM α} {f : α → BM β} {p : Ptr} {Q : β → Prop}
    (h : SegsHold c M p ((m >>= f) p).2)
    (k : SegsHold c M p (m p).2 → ∀ p', SegsHold c M p' (f (m p).1 p').2 → Q (f (m p).1 p').1) :
    Q ((m >>= f) p).1 := by
  rw [hold_bind] at h
  rw [bind_apply]
  exact k h.1 _ h.2

/-- **Sequencing**: rows and assertions. -/
theorem seqHA {α β : Type} {c : Ctx} {M : Mem} {m : BM α} {f : α → BM β} {p : Ptr} {Q : β → Prop}
    (h : SegsHold c M p ((m >>= f) p).2) (hA : SegsAssert M p ((m >>= f) p).2)
    (k : SegsHold c M p (m p).2 → SegsAssert M p (m p).2 → ∀ p', SegsHold c M p' (f (m p).1 p').2 →
      SegsAssert M p' (f (m p).1 p').2 → Q (f (m p).1 p').1) :
    Q ((m >>= f) p).1 := by
  rw [hold_bind] at h
  rw [assert_bind] at hA
  rw [bind_apply]
  exact k h.1 hA.1 _ h.2 hA.2

/-- A doubling level read from the previous level's cells. -/
theorem tlev_next {c : Ctx} {M : Mem} {d : Nat} {b Zn : Nat} {p : Ptr}
    (h : SegsHold c M p (loop [d + 1] (tTpl (d + 1) (oS b 1) Zn) p).2) (hZ : M.k Zn = 0)
    (hprev : ∀ q < 2 ^ (d + 1), M.k (b + q) = tv (d + 1) q) :
    ∀ q < 2 ^ (d + 2), M.k (p.k + q) = tv (d + 2) q := by
  intro q hq
  rw [tlev_spec h rfl hZ hq, ov_oS _ _ rfl (by rw [pow_succ] at hq; (clear * - hq; omega)), Nat.one_mul,
    hprev _ (by rw [pow_succ] at hq; (clear * - hq; omega))]
  rfl

/-- What `gPre` gives. -/
def PreOk (M : Mem) (r : Cell × Cell × List LoopOut) : Prop :=
  r.1.ty = .K ∧ r.2.1.ty = .K ∧ M.k r.1.n = 0 ∧ M.k r.2.1.n = 1 ∧
    ∀ i < 128, M.k (Tbase r + i) = w64 (i.toUInt64 <<< (8 : Nat).toUInt64)

theorem gPre_spec {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : SegsHold c M p (gPre I p).2) :
    PreOk M (gPre I p).1 := by
  unfold gPre at h ⊢
  refine seqH (Q := PreOk M) h fun hZ p1 h => ?_
  have eZ := const_K_spec hZ
  have tZ : (const .K 0 (kc I.flag) p).1.ty = .K := rfl
  generalize const .K 0 (kc I.flag) p = rZ at eZ tZ h ⊢
  refine seqH (Q := PreOk M) h fun hO p2 h => ?_
  have eO := const_K_spec hO
  have tO : (const .K 1 (kc I.flag) p1).1.ty = .K := rfl
  generalize const .K 1 (kc I.flag) p1 = rO at eO tO h ⊢
  refine seqH (Q := PreOk M) h fun h0 p3 h => ?_
  have e0 : ∀ q < 2 ^ 1, M.k (p2.k + q) = tv 1 q := fun q hq => by
    rw [tlev_spec h0 rfl eZ hq, ov_oA, eZ]; rfl
  replace e0 : ∀ q < 2 ^ 1, M.k ((loop [0] (tTpl 0 (oA rZ.1.n) rZ.1.n) p2).1.p.k + q) = tv 1 q := e0
  generalize loop [0] (tTpl 0 (oA rZ.1.n) rZ.1.n) p2 = r0 at e0 h ⊢
  refine seqH (Q := PreOk M) h fun h1 p4 h => ?_
  have e1 := tlev_next (d := 0) h1 eZ e0
  replace e1 : ∀ q < 2 ^ 2, M.k ((loop [1] (tTpl 1 (oS r0.1.p.k 1) rZ.1.n) p3).1.p.k + q) = tv 2 q := e1
  generalize loop [1] (tTpl 1 (oS r0.1.p.k 1) rZ.1.n) p3 = r1 at e1 h ⊢
  refine seqH (Q := PreOk M) h fun h2 p5 h => ?_
  have e2 := tlev_next (d := 1) h2 eZ e1
  replace e2 : ∀ q < 2 ^ 3, M.k ((loop [2] (tTpl 2 (oS r1.1.p.k 1) rZ.1.n) p4).1.p.k + q) = tv 3 q := e2
  generalize loop [2] (tTpl 2 (oS r1.1.p.k 1) rZ.1.n) p4 = r2 at e2 h ⊢
  refine seqH (Q := PreOk M) h fun h3 p6 h => ?_
  have e3 := tlev_next (d := 2) h3 eZ e2
  replace e3 : ∀ q < 2 ^ 4, M.k ((loop [3] (tTpl 3 (oS r2.1.p.k 1) rZ.1.n) p5).1.p.k + q) = tv 4 q := e3
  generalize loop [3] (tTpl 3 (oS r2.1.p.k 1) rZ.1.n) p5 = r3 at e3 h ⊢
  refine seqH (Q := PreOk M) h fun h4 p7 h => ?_
  have e4 := tlev_next (d := 3) h4 eZ e3
  replace e4 : ∀ q < 2 ^ 5, M.k ((loop [4] (tTpl 4 (oS r3.1.p.k 1) rZ.1.n) p6).1.p.k + q) = tv 5 q := e4
  generalize loop [4] (tTpl 4 (oS r3.1.p.k 1) rZ.1.n) p6 = r4 at e4 h ⊢
  refine seqH (Q := PreOk M) h fun h5 p8 h => ?_
  have e5 := tlev_next (d := 4) h5 eZ e4
  replace e5 : ∀ q < 2 ^ 6, M.k ((loop [5] (tTpl 5 (oS r4.1.p.k 1) rZ.1.n) p7).1.p.k + q) = tv 6 q := e5
  generalize loop [5] (tTpl 5 (oS r4.1.p.k 1) rZ.1.n) p7 = r5 at e5 h ⊢
  refine seqH (Q := PreOk M) h fun h6 p9 _ => ?_
  have e6 := tlev_next (d := 5) h6 eZ e5
  replace e6 : ∀ q < 2 ^ 7, M.k ((loop [6] (tTpl 6 (oS r5.1.p.k 1) rZ.1.n) p8).1.p.k + q) = tv 7 q := e6
  generalize loop [6] (tTpl 6 (oS r5.1.p.k 1) rZ.1.n) p8 = r6 at e6 ⊢
  refine ⟨tZ, tO, eZ, eO, fun i hi => ?_⟩
  show M.k (r6.1.p.k + i) = _
  rw [e6 i hi, tv_seven i hi]

end Lvm.QSig
end BroadLvmQSigPre
