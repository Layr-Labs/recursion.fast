import LvmFieldCorrect
import PackedBundle0063Part2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.List
import LvmE2QFieldCorrect

section BroadPackedBundle0091
section ScopeLvmLoopInterp

-- (GOLF2: 2 declarations that `certified` does not use moved verbatim to `LvmQAsmHar47Off`, outside its import closure.)

-- ===== merged from `LvmLoopLayout` (GOLF module merge: `LvmLoopLayout.lean` is now a stub importing `LvmLoopInterp`) =====
section

/-!
# LoopIR layout facts

The arithmetic of the dense allocation: loop indices and their flattening, the read bound
`maxExcess`, the instance list (membership, closed-form clocks, the clock chain the interpreter
follows), and the program check read back per instance. Proof-help lemmas for `LvmLoopInterp` and
`LvmLoopSound`; nothing here is load-bearing on its own.
-/

namespace Lvm.Loop

/-! ## Loop indices -/

theorem flat_unflat : ∀ (ds : List Nat) (n : Nat), flat ds (unflat ds n) = n % 2 ^ ds.sum
  | [], n => by simp only [flat, List.sum_nil, pow_zero, Nat.mod_one]
  | d :: ds, n => by
    simp only [unflat, flat, flat_unflat ds, List.sum_cons, Nat.pow_add]
    rw [Nat.mod_mul]

theorem flat_unflat_of_lt (ds : List Nat) {n : Nat} (h : n < 2 ^ ds.sum) :
    flat ds (unflat ds n) = n := by
  rw [flat_unflat, Nat.mod_eq_of_lt h]

/-! ## Template instances -/

/-- Writes of memory `τ` among the rows. -/
def rowsW (τ : Ty) (rs : List Row) : Nat := (rs.map (Row.w τ)).sum

theorem mem_tplInsts {b jf : Nat} {j : List Nat} :
    ∀ (rs : List Row) (t k e : Nat) (i : Inst), i ∈ tplInsts b jf j t k e rs ↔
      ∃ m < rs.length, i = ⟨b, jf, j, t + m, rs.getD m default, k + rowsW .K (rs.take m),
        e + rowsW .E (rs.take m)⟩
  | [], _, _, _, _ => by simp only [tplInsts, List.not_mem_nil, List.length_nil, not_lt_zero,
      List.getD_eq_getElem?_getD, not_false_eq_true, getElem?_neg, Option.getD_none, List.take_nil,
      false_and, exists_const]
  | r :: rs, t, k, e, i => by
    simp only [tplInsts, List.mem_cons, mem_tplInsts rs]
    constructor
    · rintro (h | ⟨m, hm, rfl⟩)
      · exact ⟨0, by simp only [List.length_cons, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le], by simp only [h, add_zero, List.getD_eq_getElem?_getD, List.length_cons, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, getElem?_pos, List.getElem_cons_zero, Option.getD_some, rowsW, List.take_zero, List.map_nil, List.sum_nil]⟩
      · refine ⟨m + 1, by simp only [List.length_cons, Order.lt_add_one_iff, Order.add_one_le_iff]; omega, ?_⟩
        simp only [Nat.add_assoc, Nat.add_comm 1 m, List.getD_eq_getElem?_getD, rowsW,
            List.map_take, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons,
            List.sum_cons]
    · rintro ⟨m, hm, rfl⟩
      cases m with
      | zero => left; simp only [add_zero, List.getD_eq_getElem?_getD, List.length_cons,
          lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, getElem?_pos, List.getElem_cons_zero,
          Option.getD_some, rowsW, List.take_zero, List.map_nil, List.sum_nil]
      | succ m =>
        right
        refine ⟨m, by simpa using hm, ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, rowsW, List.take_succ_cons,
            List.map_cons, List.map_take, List.sum_cons, Nat.add_assoc, Nat.add_comm 1 m]

/-- The rank is the writes of the first rows. -/
theorem Block.rank_eq (B : Block) (τ : Ty) (t : Nat) : B.rank τ t = rowsW τ (B.tpl.take t) := rfl

namespace Program

variable (Q : Program)

theorem blk_eq {b : Nat} (hb : b < Q.blocks.length) : Q.blk b = Q.blocks[b] := by
  simp only [blk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]

theorem mem_blockInsts (b : Nat) (i : Inst) :
    i ∈ Q.blockInsts b (Q.blk b) ↔
      ∃ jf < (Q.blk b).size, ∃ t < (Q.blk b).tpl.length, i = Q.inst b jf t := by
  simp only [blockInsts, List.mem_flatMap, List.mem_range, mem_tplInsts, inst]
  constructor
  · rintro ⟨jf, hjf, m, hm, rfl⟩
    exact ⟨jf, hjf, m, hm, by simp only [zero_add, List.getD_eq_getElem?_getD, Nat.add_assoc, Block.rank_eq]⟩
  · rintro ⟨jf, hjf, t, ht, rfl⟩
    exact ⟨jf, hjf, t, ht, by simp only [List.getD_eq_getElem?_getD, Block.rank_eq, Nat.add_assoc, zero_add]⟩

/-- **Membership in the instance list**: exactly the closed-form instances of valid triples. -/
theorem mem_insts (i : Inst) :
    i ∈ Q.insts ↔ ∃ b < Q.blocks.length, ∃ jf < (Q.blk b).size, ∃ t < (Q.blk b).tpl.length,
      i = Q.inst b jf t := by
  simp only [insts, List.mem_flatMap, List.mem_range, mem_blockInsts]

end Program

namespace Program

variable (Q : Program)

end Program

namespace Program

variable (Q : Program)

end Program

end Lvm.Loop
end
-- ===== end of `LvmLoopLayout` =====

/-!
# LoopIR semantics: the rows as relations on a memory, and the interpreter as their unique solution

A *memory* gives every `K` and `E` cell a value. `RowDef M i` is instance `i`'s operation as a
relation between its result cell and its operand cells (a `readd`: the result is the cell at some
exponent `e < cells` with `g^e` = the address operand's value); `RowAssert M i` is an `assert0`'s
gated assertion. `Holds M`: every instance's relation holds.

* `interp_unique`: a memory with the inputs on which every row relation holds is the interpreter's
  on every cell, and the interpreter's `ok` is then "every assertion holds on it". Hypotheses: the
  program check, every `readd` found its cell (`inb`), and `g`-powers injective below the cell
  counts (for `readd` only: the address names one cell).
* `interp_holds`: the interpreter's memory is such a memory.

The proof follows the instances in execution order: the clocks are the array sizes
(`LvmLoopLayout.chain_insts`), every read is below its clock (`inst_ok`), so the interpreter reads
cells it has already defined, and pushes the one value the relation allows.
-/

namespace Lvm.Loop

open FE

/-- A memory: a value for every cell of each memory. -/
structure Mem where
  /-- The `K` cells. -/
  k : Nat → FK
  /-- The `E` cells. -/
  e : Nat → FE

/-- Cell `n` of memory `τ`, as an `E` value. -/
def Mem.rd (M : Mem) : Ty → Nat → FE
  | .K, n => FE.ofK (M.k n)
  | .E, n => M.e n

/-- `g`-powers are injective below `N`. -/
def GInj (N : Nat) : Prop := ∀ a b, a < N → b < N → FK.x ^ a = FK.x ^ b → a = b

/-- Operand `o` of an instance. -/
def Inst.arg (i : Inst) (o : Nat) : Addr := i.row.args.getD o default

/-- The value of operand `o` of instance `i` in `M`. -/
def Mem.arg (M : Mem) (i : Inst) (o : Nat) : FE := M.rd (i.arg o).ty ((i.arg o).at i.j)

/-- The value of the result cell of instance `i` in `M`. -/
def Mem.res (M : Mem) (i : Inst) : FE := M.rd i.row.ty (i.clock i.row.ty)

namespace Program

variable (Q : Program)

/-- **The relation of an instance** on a memory. -/
def RowDef (M : Mem) (i : Inst) : Prop :=
  match i.row.op with
  | .muladd => M.res i = M.arg i 0 * M.arg i 1 + M.arg i 2
  | .lin k k' => M.res i = M.arg i 0 + FE.ofK k * M.arg i 1 + FE.ofK k'
  | .assert0 => True
  | .loadE => M.res i = M.arg i 0 + FE.y * M.arg i 1 + FE.y * FE.y * M.arg i 2
  | .fixmul => M.res i = FE.ofK (Q.fixMat i.j) * M.arg i 0 + M.arg i 1
  | .readd _ _ => ∃ e < Q.cells i.row.ty, FK.x ^ e = (M.arg i 0).c₀ ∧ M.res i = M.rd i.row.ty e
  | .e2 f h => M.res i = FE.ofK ((f.val fun o => (M.arg i o).c₀).coord h)

/-- **The gated assertion of an instance** on a memory: `gate · a = 0`. -/
def RowAssert (M : Mem) (i : Inst) : Prop :=
  match i.row.op with
  | .assert0 => M.arg i 1 * M.arg i 0 = 0
  | _ => True

/-- Every instance's relation holds. -/
def Holds (M : Mem) : Prop := ∀ i ∈ Q.insts, Q.RowDef M i

/-- Every instance's assertion holds. -/
def Asserts (M : Mem) : Prop := ∀ i ∈ Q.insts, Program.RowAssert M i

end Program

/-! ## One step -/

theorem Inst.clock_K (i : Inst) : i.clock .K = i.ck := rfl
namespace Program

variable (Q : Program)

end Program

end Lvm.Loop

end ScopeLvmLoopInterp

section ScopeLvmQBuildSem
-- New for lvm (WP-11b-QL): the semantics of `LvmQBuild`'s gadgets. No earlier formalisation has a
-- program logic for WP-10's LoopIR; FR's `FRVIRCompileSound` (`compile_sound`) is the analogue for
-- its R1CS compiler and served as the model of the statement shape (rows hold ⇒ values are right).

/-!
# What a gadget's segments mean: a compositional program logic for LoopIR

`Program.RowDef` reads two things of the whole program: the glue matrix (`fixmul`) and the cell
counts (`readd`). `Ctx` abstracts them, so a gadget's rows can be stated **without the program**:

* `RowRel c M i`: instance `i`'s operation holds in memory `M` (`Program.RowDef` with `Q` replaced
  by `c`; `rowDef_iff`);
* `SegsHold c M p δ`: every row instance of the segments `δ`, placed at pointer `p`, holds;
  `SegsAssert M p δ`: every `assert0` of `δ` holds (`gate · a = 0`).

**Composition and frame.** `segsHold_append`: `δ₁ ++ δ₂` holds at `p` iff `δ₁` holds at `p` and
`δ₂` at `p.adv δ₁`; `hold_bind`/`assert_bind` restate it for `m >>= f`. A gadget's correctness is
stated as `SegsHold c M p (g p).2 → SegsAssert M p (g p).2 → Spec (g p).1 M`: it reads only its
own rows, whatever comes before or after it (the frame property), and it holds in any memory:
the committed one (`loopir_sound`'s `WitnessOf`) or the interpreter's.

**The bridge to programs.** `holds_iff`, `asserts_iff`: `Q.Holds M` (`Q.Asserts M`) iff every
block holds at its start pointer. `toProgram_holds`, `toProgram_asserts`: for `Q = toProgram nK nE
m`, `Q.Holds M ↔ SegsHold (ctxOf Q) M ⟨nK, nE⟩ (m ⟨nK, nE⟩).2`, and likewise `Asserts`.
`toProgram_interp`: with the program check, `inb` and `GInj`, the interpreter's memory holds every
segment, and `ok = true` iff every assertion holds in it. `segsOk_wf`: the one-pass check
`segsOk` implies `Q.wf` (for `decide` on concrete programs).

**Primitives.** `mulAdd_spec`, `lin_spec`, `loadE_spec`, `readd_spec`, `add_spec`, `addK_spec`,
`scale_spec`, `const_spec`, `copy_spec`, `assert0_spec`, `assertEq_spec`, `assertEqK_spec`;
`gpowBits_spec` (the address from bits); `loop_rel` (a loop row at an iteration, its operands
resolved), `prologue_spec`.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm.Loop

/-! ## The context a row relation reads -/

/-- What `RowDef` reads of the program: the glue matrix and the cell counts. -/
structure Ctx where
  /-- The glue matrix (`fixmul`'s multiplier at a loop index). -/
  fm : List Nat → FK
  /-- The cell counts (`readd` finds its cell below them). -/
  cells : Ty → Nat

/-- The context of a program. -/
def ctxOf (Q : Program) : Ctx := ⟨Q.fixMat, Q.cells⟩

/-- **The relation of an instance** in context `c` (`Program.RowDef`). -/
def RowRel (c : Ctx) (M : Mem) (i : Inst) : Prop :=
  match i.row.op with
  | .muladd => M.res i = M.arg i 0 * M.arg i 1 + M.arg i 2
  | .lin k k' => M.res i = M.arg i 0 + FE.ofK k * M.arg i 1 + FE.ofK k'
  | .assert0 => True
  | .loadE => M.res i = M.arg i 0 + FE.y * M.arg i 1 + FE.y * FE.y * M.arg i 2
  | .fixmul => M.res i = FE.ofK (c.fm i.j) * M.arg i 0 + M.arg i 1
  | .readd _ _ => ∃ e < c.cells i.row.ty, FK.x ^ e = (M.arg i 0).c₀ ∧ M.res i = M.rd i.row.ty e
  | .e2 f h => M.res i = FE.ofK ((f.val fun o => (M.arg i o).c₀).coord h)

theorem rowDef_iff (Q : Program) (M : Mem) (i : Inst) : Q.RowDef M i ↔ RowRel (ctxOf Q) M i := by
  unfold Program.RowDef RowRel
  rcases i.row.op <;> exact Iff.rfl

/-- The value of a cell in a memory. -/
def Cell.val (M : Mem) (c : Cell) : FE := M.rd c.ty c.n

@[simp] theorem Cell.val_K (M : Mem) (n : Nat) : (kc n).val M = FE.ofK (M.k n) := rfl
/-! ## Segments at a pointer -/

/-- The instance of block `B` at pointer `p`, flat index `jf`, template row `t` (the fields
`RowRel` does not read are `0`). -/
def instAt (p : Ptr) (B : Block) (jf t : Nat) : Inst :=
  ⟨0, 0, unflat B.dims jf, 0, B.tpl.getD t default, p.k + B.tw .K * jf + B.rank .K t,
    p.e + B.tw .E * jf + B.rank .E t⟩

/-- The instance of a straight-line row at pointer `p`. -/
def rowInst (p : Ptr) (r : Row) : Inst := ⟨0, 0, [], 0, r, p.k, p.e⟩

/-- Every instance of block `B` at `p` holds. -/
def BlockHolds (c : Ctx) (M : Mem) (p : Ptr) (B : Block) : Prop :=
  ∀ jf < B.size, ∀ t < B.tpl.length, RowRel c M (instAt p B jf t)

/-- Every assertion of block `B` at `p` holds. -/
def BlockAsserts (M : Mem) (p : Ptr) (B : Block) : Prop :=
  ∀ jf < B.size, ∀ t < B.tpl.length, Program.RowAssert M (instAt p B jf t)

/-- **The segments `δ` at `p` hold in `M`.** -/
def SegsHold (c : Ctx) (M : Mem) : Ptr → List Seg → Prop
  | _, [] => True
  | p, .row r :: δ => RowRel c M (rowInst p r) ∧ SegsHold c M (p.adv [.row r]) δ
  | p, .blk B :: δ => BlockHolds c M p B ∧ SegsHold c M (p.adv [.blk B]) δ

/-- **Every assertion of the segments `δ` at `p` holds in `M`.** -/
def SegsAssert (M : Mem) : Ptr → List Seg → Prop
  | _, [] => True
  | p, .row r :: δ => Program.RowAssert M (rowInst p r) ∧ SegsAssert M (p.adv [.row r]) δ
  | p, .blk B :: δ => BlockAsserts M p B ∧ SegsAssert M (p.adv [.blk B]) δ

theorem segsW_append (τ : Ty) (δ₁ δ₂ : List Seg) : segsW τ (δ₁ ++ δ₂) = segsW τ δ₁ + segsW τ δ₂ := by
  simp [segsW_eq_sum]

@[simp] theorem Ptr.adv_nil (p : Ptr) : p.adv [] = p := by simp [Ptr.adv, segsW_eq_sum]

theorem Ptr.adv_append (p : Ptr) (δ₁ δ₂ : List Seg) : p.adv (δ₁ ++ δ₂) = (p.adv δ₁).adv δ₂ := by
  simp only [Ptr.adv, segsW_append, Nat.add_assoc]

theorem Ptr.adv_cons (p : Ptr) (s : Seg) (δ : List Seg) : p.adv (s :: δ) = (p.adv [s]).adv δ := by
  rw [← Ptr.adv_append]; rfl

/-- **Composition (and frame)**: the segments of two gadgets hold iff each holds at its pointer. -/
theorem segsHold_append (c : Ctx) (M : Mem) : ∀ (p : Ptr) (δ₁ δ₂ : List Seg),
    SegsHold c M p (δ₁ ++ δ₂) ↔ SegsHold c M p δ₁ ∧ SegsHold c M (p.adv δ₁) δ₂
  | p, [], δ₂ => by simp [SegsHold]
  | p, .row r :: δ₁, δ₂ => by
    simp only [List.cons_append, SegsHold]
    rw [segsHold_append c M _ δ₁ δ₂, ← Ptr.adv_cons, and_assoc]
  | p, .blk B :: δ₁, δ₂ => by
    simp only [List.cons_append, SegsHold]
    rw [segsHold_append c M _ δ₁ δ₂, ← Ptr.adv_cons, and_assoc]

theorem segsAssert_append (M : Mem) : ∀ (p : Ptr) (δ₁ δ₂ : List Seg),
    SegsAssert M p (δ₁ ++ δ₂) ↔ SegsAssert M p δ₁ ∧ SegsAssert M (p.adv δ₁) δ₂
  | p, [], δ₂ => by simp [SegsAssert]
  | p, .row r :: δ₁, δ₂ => by
    simp only [List.cons_append, SegsAssert]
    rw [segsAssert_append M _ δ₁ δ₂, ← Ptr.adv_cons, and_assoc]
  | p, .blk B :: δ₁, δ₂ => by
    simp only [List.cons_append, SegsAssert]
    rw [segsAssert_append M _ δ₁ δ₂, ← Ptr.adv_cons, and_assoc]

/-! ## The monad -/

theorem bind_apply {α β : Type} (m : BM α) (f : α → BM β) (p : Ptr) :
    (m >>= f) p = ((f (m p).1 (p.adv (m p).2)).1, (m p).2 ++ (f (m p).1 (p.adv (m p).2)).2) := rfl

theorem pure_apply {α : Type} (x : α) (p : Ptr) : (pure x : BM α) p = (x, []) := rfl

/-- **Sequencing**: `m >>= f` holds iff `m` holds and `f` (on `m`'s output) holds after it. -/
theorem hold_bind {α β : Type} (c : Ctx) (M : Mem) (m : BM α) (f : α → BM β) (p : Ptr) :
    SegsHold c M p ((m >>= f) p).2 ↔
      SegsHold c M p (m p).2 ∧ SegsHold c M (p.adv (m p).2) (f (m p).1 (p.adv (m p).2)).2 := by
  rw [bind_apply]; exact segsHold_append c M _ _ _

theorem assert_bind {α β : Type} (M : Mem) (m : BM α) (f : α → BM β) (p : Ptr) :
    SegsAssert M p ((m >>= f) p).2 ↔
      SegsAssert M p (m p).2 ∧ SegsAssert M (p.adv (m p).2) (f (m p).1 (p.adv (m p).2)).2 := by
  rw [bind_apply]; exact segsAssert_append M _ _ _

/-! ## Blocks of a program -/

/-- The pointer after the blocks `bs`. -/
def Ptr.advBs (p : Ptr) (bs : List Block) : Ptr :=
  ⟨p.k + (bs.map fun B => B.tw .K * B.size).sum, p.e + (bs.map fun B => B.tw .E * B.size).sum⟩

/-- Every block of `bs` holds at its pointer. -/
def BlocksHold (c : Ctx) (M : Mem) : Ptr → List Block → Prop
  | _, [] => True
  | p, B :: bs => BlockHolds c M p B ∧ BlocksHold c M (p.advBs [B]) bs

/-- Every assertion of every block of `bs`. -/
def BlocksAssert (M : Mem) : Ptr → List Block → Prop
  | _, [] => True
  | p, B :: bs => BlockAsserts M p B ∧ BlocksAssert M (p.advBs [B]) bs

theorem Ptr.advBs_cons (p : Ptr) (B : Block) (bs : List Block) :
    p.advBs (B :: bs) = (p.advBs [B]).advBs bs := by
  simp [Ptr.advBs, Nat.add_assoc]

theorem blocksHold_iff (c : Ctx) (M : Mem) : ∀ (p : Ptr) (bs : List Block),
    BlocksHold c M p bs ↔ ∀ b < bs.length, BlockHolds c M (p.advBs (bs.take b)) (bs.getD b default)
  | p, [] => by simp [BlocksHold]
  | p, B :: bs => by
    simp only [BlocksHold, blocksHold_iff c M _ bs, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ b hb
      rcases b with _ | b
      · simpa [Ptr.advBs] using h0
      · have := h b (by (clear * - hb; omega))
        simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this
    · intro h
      refine ⟨by simpa [Ptr.advBs] using h 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - bs; omega))), fun b hb => ?_⟩
      have := h (b + 1) (by (clear * - hb; omega))
      simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this

theorem blocksAssert_iff (M : Mem) : ∀ (p : Ptr) (bs : List Block),
    BlocksAssert M p bs ↔ ∀ b < bs.length, BlockAsserts M (p.advBs (bs.take b)) (bs.getD b default)
  | p, [] => by simp [BlocksAssert]
  | p, B :: bs => by
    simp only [BlocksAssert, blocksAssert_iff M _ bs, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ b hb
      rcases b with _ | b
      · simpa [Ptr.advBs] using h0
      · have := h b (by (clear * - hb; omega))
        simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this
    · intro h
      refine ⟨by simpa [Ptr.advBs] using h 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - bs; omega))), fun b hb => ?_⟩
      have := h (b + 1) (by (clear * - hb; omega))
      simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this

theorem start_ptr (Q : Program) (b : Nat) :
    (⟨Q.start .K b, Q.start .E b⟩ : Ptr) = (⟨Q.nInK, Q.nInE⟩ : Ptr).advBs (Q.blocks.take b) := rfl

/-- `RowRel` does not read an instance's block, flat index or template-row fields. -/
theorem rowRel_inst (c : Ctx) (M : Mem) (Q : Program) (b jf t : Nat) :
    RowRel c M (Q.inst b jf t) ↔
      RowRel c M (instAt ⟨Q.start .K b, Q.start .E b⟩ (Q.blk b) jf t) := Iff.rfl

theorem rowAssert_inst (M : Mem) (Q : Program) (b jf t : Nat) :
    Program.RowAssert M (Q.inst b jf t) ↔
      Program.RowAssert M (instAt ⟨Q.start .K b, Q.start .E b⟩ (Q.blk b) jf t) := Iff.rfl

/-- **`Holds` block by block**: every block holds at its start pointer. -/
theorem holds_iff (Q : Program) (M : Mem) :
    Q.Holds M ↔ BlocksHold (ctxOf Q) M ⟨Q.nInK, Q.nInE⟩ Q.blocks := by
  rw [blocksHold_iff]
  constructor
  · intro h b hb jf hjf t ht
    have hi := (Q.mem_insts (Q.inst b jf t)).mpr ⟨b, hb, jf, by simpa [Program.blk] using hjf, t,
      by simpa [Program.blk] using ht, rfl⟩
    have := (rowDef_iff Q M _).mp (h _ hi)
    simpa [rowRel_inst, start_ptr, Program.blk] using this
  · intro h i hi
    obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := (Q.mem_insts i).mp hi
    rw [rowDef_iff, rowRel_inst, start_ptr]
    exact h b hb jf (by simpa [Program.blk] using hjf) t (by simpa [Program.blk] using ht)

/-- **`Asserts` block by block.** -/
theorem asserts_iff (Q : Program) (M : Mem) :
    Q.Asserts M ↔ BlocksAssert M ⟨Q.nInK, Q.nInE⟩ Q.blocks := by
  rw [blocksAssert_iff]
  constructor
  · intro h b hb jf hjf t ht
    have hi := (Q.mem_insts (Q.inst b jf t)).mpr ⟨b, hb, jf, by simpa [Program.blk] using hjf, t,
      by simpa [Program.blk] using ht, rfl⟩
    simpa [rowAssert_inst, start_ptr, Program.blk] using h _ hi
  · intro h i hi
    obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := (Q.mem_insts i).mp hi
    rw [rowAssert_inst, start_ptr]
    exact h b hb jf (by simpa [Program.blk] using hjf) t (by simpa [Program.blk] using ht)

/-! ## Grouping segments into blocks -/

/-- A run of rows as a glue block (none when empty). -/
def glueB (rs : List Row) (bs : List Block) : List Block :=
  if rs.isEmpty then bs else ⟨[], rs⟩ :: bs

theorem group_eq (δ : List Seg) : group δ = glueB (groupAux δ).1 (groupAux δ).2 := rfl

theorem groupAux_blk (B : Block) (δ : List Seg) :
    groupAux (.blk B :: δ) = ([], B :: glueB (groupAux δ).1 (groupAux δ).2) := rfl

theorem groupAux_row (r : Row) (δ : List Seg) :
    groupAux (.row r :: δ) =
      if decide (glueCap ≤ (groupAux δ).1.length) then
        ([r], glueB (groupAux δ).1 (groupAux δ).2)
      else (r :: (groupAux δ).1, (groupAux δ).2) := rfl

theorem rank_glue_succ (r : Row) (rs : List Row) (τ : Ty) (t : Nat) :
    Block.rank ⟨[], r :: rs⟩ τ (t + 1) = r.w τ + Block.rank ⟨[], rs⟩ τ t := by
  simp [Block.rank, List.take_succ_cons]

theorem advBs_glue (p : Ptr) (rs : List Row) : p.advBs [⟨[], rs⟩] = p.adv (rs.map .row) := by
  simp only [Ptr.advBs, Ptr.adv, segsW_eq_sum, Block.tw, Block.size, Block.lsize, List.sum_nil, pow_zero,
    Nat.mul_one, List.map_cons, List.map_nil, List.sum_cons, Nat.add_zero, List.map_map]
  rfl

theorem instAt_glue_zero (p : Ptr) (r : Row) (rs : List Row) :
    instAt p ⟨[], r :: rs⟩ 0 0 = rowInst p r := by
  simp [instAt, rowInst, Block.rank, unflat]

theorem instAt_glue_succ (p : Ptr) (r : Row) (rs : List Row) (t : Nat) :
    instAt p ⟨[], r :: rs⟩ 0 (t + 1) = instAt (p.adv [.row r]) ⟨[], rs⟩ 0 t := by
  simp only [instAt, rank_glue_succ, Ptr.adv, segsW_eq_sum, Seg.w, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.mul_zero, List.getD_cons_succ, unflat]
  congr 1 <;> (clear * - p r rs t; omega)

/-- A glue block holds iff its rows, as straight-line segments, do. -/
theorem glue_iff (c : Ctx) (M : Mem) : ∀ (p : Ptr) (rs : List Row),
    BlockHolds c M p ⟨[], rs⟩ ↔ SegsHold c M p (rs.map .row)
  | p, [] => by simp [BlockHolds, SegsHold]
  | p, r :: rs => by
    have ih := glue_iff c M (p.adv [.row r]) rs
    simp only [List.map_cons, SegsHold, ← ih, BlockHolds, Block.size, Block.lsize, List.sum_nil,
      pow_zero, Nat.lt_one_iff, forall_eq, List.length_cons]
    constructor
    · intro h
      refine ⟨by simpa [instAt_glue_zero] using h 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - rs; omega))), fun t ht => ?_⟩
      have := h (t + 1) (by (clear * - ht; omega))
      rwa [instAt_glue_succ] at this
    · rintro ⟨h0, h⟩ t ht
      rcases t with _ | t
      · rw [instAt_glue_zero]; exact h0
      · rw [instAt_glue_succ]; exact h t (by (clear * - ht; omega))

theorem glueA_iff (M : Mem) : ∀ (p : Ptr) (rs : List Row),
    BlockAsserts M p ⟨[], rs⟩ ↔ SegsAssert M p (rs.map .row)
  | p, [] => by simp [BlockAsserts, SegsAssert]
  | p, r :: rs => by
    have ih := glueA_iff M (p.adv [.row r]) rs
    simp only [List.map_cons, SegsAssert, ← ih, BlockAsserts, Block.size, Block.lsize, List.sum_nil,
      pow_zero, Nat.lt_one_iff, forall_eq, List.length_cons]
    constructor
    · intro h
      refine ⟨by simpa [instAt_glue_zero] using h 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - rs; omega))), fun t ht => ?_⟩
      have := h (t + 1) (by (clear * - ht; omega))
      rwa [instAt_glue_succ] at this
    · rintro ⟨h0, h⟩ t ht
      rcases t with _ | t
      · rw [instAt_glue_zero]; exact h0
      · rw [instAt_glue_succ]; exact h t (by (clear * - ht; omega))

theorem blocksHold_glueB (c : Ctx) (M : Mem) (p : Ptr) (rs : List Row) (bs : List Block) :
    BlocksHold c M p (glueB rs bs) ↔
      SegsHold c M p (rs.map .row) ∧ BlocksHold c M (p.adv (rs.map .row)) bs := by
  unfold glueB
  rcases rs with _ | ⟨r, rs⟩
  · simp [SegsHold]
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, BlocksHold, glue_iff, advBs_glue]

theorem blocksAssert_glueB (M : Mem) (p : Ptr) (rs : List Row) (bs : List Block) :
    BlocksAssert M p (glueB rs bs) ↔
      SegsAssert M p (rs.map .row) ∧ BlocksAssert M (p.adv (rs.map .row)) bs := by
  unfold glueB
  rcases rs with _ | ⟨r, rs⟩
  · simp [SegsAssert]
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, BlocksAssert, glueA_iff, advBs_glue]

theorem advBs_blk (p : Ptr) (B : Block) : p.advBs [B] = p.adv [.blk B] := by
  simp [Ptr.advBs, Ptr.adv, segsW_eq_sum, Seg.w]

theorem groupAux_hold (c : Ctx) (M : Mem) : ∀ (p : Ptr) (δ : List Seg),
    SegsHold c M p δ ↔ SegsHold c M p ((groupAux δ).1.map .row) ∧
      BlocksHold c M (p.adv ((groupAux δ).1.map .row)) (groupAux δ).2
  | p, [] => by simp [SegsHold, BlocksHold, groupAux]
  | p, .row r :: δ => by
    rw [groupAux_row]
    split
    · simp only [SegsHold, List.map_cons, List.map_nil, and_true]
      rw [groupAux_hold c M _ δ, blocksHold_glueB]
    · simp only [SegsHold, List.map_cons]
      rw [groupAux_hold c M _ δ, Ptr.adv_cons p (.row r) ((groupAux δ).1.map .row), and_assoc]
  | p, .blk B :: δ => by
    rw [groupAux_blk]
    simp only [SegsHold, List.map_nil, Ptr.adv_nil, BlocksHold, true_and]
    rw [groupAux_hold c M _ δ, blocksHold_glueB, advBs_blk]

theorem groupAux_assert (M : Mem) : ∀ (p : Ptr) (δ : List Seg),
    SegsAssert M p δ ↔ SegsAssert M p ((groupAux δ).1.map .row) ∧
      BlocksAssert M (p.adv ((groupAux δ).1.map .row)) (groupAux δ).2
  | p, [] => by simp [SegsAssert, BlocksAssert, groupAux]
  | p, .row r :: δ => by
    rw [groupAux_row]
    split
    · simp only [SegsAssert, List.map_cons, List.map_nil, and_true]
      rw [groupAux_assert M _ δ, blocksAssert_glueB]
    · simp only [SegsAssert, List.map_cons]
      rw [groupAux_assert M _ δ, Ptr.adv_cons p (.row r) ((groupAux δ).1.map .row), and_assoc]
  | p, .blk B :: δ => by
    rw [groupAux_blk]
    simp only [SegsAssert, List.map_nil, Ptr.adv_nil, BlocksAssert, true_and]
    rw [groupAux_assert M _ δ, blocksAssert_glueB, advBs_blk]

/-- **Grouping keeps the meaning**: the blocks of `δ` hold iff its segments do. -/
theorem group_hold (c : Ctx) (M : Mem) (p : Ptr) (δ : List Seg) :
    BlocksHold c M p (group δ) ↔ SegsHold c M p δ := by
  rw [group_eq, blocksHold_glueB, groupAux_hold c M p δ]

theorem group_assert (M : Mem) (p : Ptr) (δ : List Seg) :
    BlocksAssert M p (group δ) ↔ SegsAssert M p δ := by
  rw [group_eq, blocksAssert_glueB, groupAux_assert M p δ]

/-! ## Programs from gadgets -/

/-- **The program of a gadget holds iff the gadget's segments do.** -/
theorem toProgram_holds {α : Type} (nK nE : Nat) (m : BM α) (M : Mem) :
    (toProgram nK nE m).Holds M ↔ SegsHold (ctxOf (toProgram nK nE m)) M ⟨nK, nE⟩ (m ⟨nK, nE⟩).2 := by
  rw [holds_iff]; exact group_hold _ M _ _

theorem toProgram_asserts {α : Type} (nK nE : Nat) (m : BM α) (M : Mem) :
    (toProgram nK nE m).Asserts M ↔ SegsAssert M ⟨nK, nE⟩ (m ⟨nK, nE⟩).2 := by
  rw [asserts_iff]; exact group_assert M _ _

end Lvm.Loop.Build

end ScopeLvmQBuildSem

section ScopeLvmTypedLayout
-- New for lvm2 (roll 8 = B1, B1-S0 skeleton; B-DES §1.1 with B1-G0a's corrections 1–2): the typed layout of a
-- LoopIR program: where each cell's words live in the word vector `z`, where each constraint row's slot lives,
-- and the memory read off `z`. B1-K owns the layout data and its solver (B1-P1P2 §4); L-B proves against it.

/-!
# The typed layout `Lay`

B-DES §1.1: the witness is a vector `z` of `K` words over a word space of `2^21` (`y`), and every constraint row
of the program has a slot in a constraint space of `2^20` (`x`). B1-G0a's corrections: the result regions are
**binary-chunked** (B1-P1P2 §5.1), with **iteration bits low** (word `= chunk base + (slot − s₀)·2^ℓ + jf`;
slot `= chunk base + (rank − r₀)·2^ℓ + jf`), plus **dense regions** in cell order (§2's choice 1).

* **Word space** (`yregs`): aligned regions with their source: committed (`com`, the typed table block of
  `C_main`) or virtual: `S_flat` (the child's trace, one claim on `C_rec` through the relayout), `PUB`, `σ′`,
  the `KS` aliases, `QLT`, the constant `1`. The `BITS` outputs are committed inputs (B1-P1P2 §5.3).
* **Cells.** Per block (a copy of the program's block structure, checked by `okB`): for each rank among the
  block's `τ`-writers its source `CSrc`: a committed slot, a **virtual `loadE`** (limb `m` is the `K` word of
  operand `m` at the iteration: "via limbs"), or a **static `readd` alias** (QLT: the `K` input cell
  `tgt[jf]`). Glue blocks (`dims = []`) are blocks with `ℓ = 0`. Input cells live in input regions, dense
  result runs in dense regions.
* **Slots** (`xs`): the constraint chunks, sorted by base; the constraint rows of a block (`muladd`, `lin`,
  `assert0`, `fixmul`) have consecutive ranks; auxiliary blocks (`BITS` rows, B1-Q) own chunks too.
* `Lay.word τ n m`, `Lay.slot b t jf`, **`memOf lay z`** (an `E` cell is `Σ_m y^m · z(word E n m)`);
  **`Lay.okB Q`** / `Lay.Ok Q`: the decidable check that the layout is one of `Q` and fits `2^20 × 2^21`.

What `Ok` gives (and all that `LvmTyped.holds_of_wiring` needs): the block copies are `Q`'s; every `loadE`
writer is virtual with `Q`'s operands; constraint slots are injective and below `2^20`; every word is below
`2^21`. Words need not be injective (aliasing words is sound, not complete).
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

/-! ## Sizes -/

/-- Variables of the constraint space `x` (B-DES §1.1: `2^20` slots). -/
abbrev xVars : ℕ := 20

/-- Variables of the word space `y` (`2^21` words). -/
abbrev yVars : ℕ := 21

/-! ## The word space -/

/-- What a region of the word space holds. -/
inductive YSrc where
  /-- Committed words: the typed table block of `C_main`. -/
  | com
  /-- `S_flat`: position `p` of the child's trace (virtual; `C_rec` through the relayout). -/
  | sflat
  /-- `PUB` (virtual; V computes it). -/
  | pub
  /-- `σ′` (virtual; `C_rec`'s column 17). -/
  | sigma
  /-- The `KS` aliases `xs`, `ys`, `md` (virtual; `C_main`'s `KS` block). -/
  | ks
  /-- `QLT`'s public table (virtual). -/
  | qlt
  /-- The constant `1` (virtual). -/
  | one
  deriving DecidableEq, Repr, Inhabited

/-- A region of the word space: `2^log` words from `base` (aligned) and their source. -/
structure YReg where
  /-- The first word. -/
  base : ℕ
  /-- `log₂` of the size. -/
  log : ℕ
  /-- The source. -/
  src : YSrc
  deriving DecidableEq, Repr, Inhabited

/-! ## Cells -/

/-- Where the cells of one rank among a block's `τ`-writers live. -/
inductive CSrc where
  /-- Committed: slot `s` of the block's result chunks of its type. -/
  | slot (s : ℕ)
  /-- A virtual `loadE` result: limb `m` is the `K` cell `args[m].at j` (a copy of the row's operands). -/
  | load (args : List Addr)
  /-- A static `readd` (QLT): the `K` input cell `tgt[jf]`. -/
  | alias (tgt : List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- A result chunk: committed slots `[s0, s0 + n)` of one type of a block; limb `m` of slot `s` at iteration
`jf` is word `bases[m] + (s − s0)·2^ℓ + jf`. -/
structure RChunk where
  /-- The first slot. -/
  s0 : ℕ
  /-- The slots. -/
  n : ℕ
  /-- One base per limb. -/
  bases : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A region of cells in cell order: cells `[lo, lo + n)` of memory `ty`, limb `m` of cell `c` at word
`bases[m] + (c − lo)`. The input regions and the dense result regions. -/
structure DReg where
  /-- The memory. -/
  ty : Ty
  /-- The first cell. -/
  lo : ℕ
  /-- The cells. -/
  n : ℕ
  /-- One base per limb. -/
  bases : List ℕ
  /-- B1-IX: `lanes > 1` for an input region whose cells are `lanes` row-major lanes (cell `lo + lanes·x + l`, as the
  program's arrays read `KS`'s `xs`, `ys`): lane `l`'s rows are their own aligned word region, row `x` at word
  `laneBases[l] + x` (so each lane maps affinely onto its `C_main` column). `1`: the cells in order from `bases`. -/
  lanes : ℕ := 1
  /-- The lanes' word regions (`lanes > 1`). -/
  laneBases : List ℕ := []
  deriving DecidableEq, Repr, Inhabited

/-- **The word of limb `m` of cell `n`** in its region `d`: `bases[m] + (n − lo)`, or (`lanes > 1`) its lane's base
plus its row. -/
def DReg.word (d : DReg) (n m : ℕ) : ℕ :=
  if d.lanes ≤ 1 then d.bases.getD m 0 + (n - d.lo)
  else d.laneBases.getD ((n - d.lo) % d.lanes) 0 + (n - d.lo) / d.lanes

/-- **A block's layout**: a copy of its structure (checked against the program) and where its cells live. -/
structure BLay where
  /-- The loop dimensions (copy). -/
  dims : List ℕ
  /-- The first `K` result cell (copy of `Q.start .K b`). -/
  stK : ℕ
  /-- The first `E` result cell. -/
  stE : ℕ
  /-- `K` writers per iteration (copy of `tw .K`). -/
  twK : ℕ
  /-- `E` writers per iteration. -/
  twE : ℕ
  /-- Per rank among the `K` writers: where its cells live. -/
  srcK : List CSrc
  /-- Per rank among the `E` writers. -/
  srcE : List CSrc
  /-- The `K` result chunks. -/
  chK : List RChunk
  /-- The `E` result chunks (three bases each). -/
  chE : List RChunk
  /-- Per template row: its constraint rank, if it is a constraint row (copy, checked). -/
  cr : List (Option ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace BLay

variable (B : BLay)

/-- `log₂` of the iterations. -/
def l : ℕ := B.dims.sum

/-- The first result cell of memory `τ`. -/
def st : Ty → ℕ
  | .K => B.stK
  | .E => B.stE

/-- Writers of memory `τ` per iteration. -/
def tw : Ty → ℕ
  | .K => B.twK
  | .E => B.twE

/-- The result chunks of memory `τ`. -/
def ch : Ty → List RChunk
  | .K => B.chK
  | .E => B.chE

/-- Limb `m` of committed slot `s` of memory `τ` at iteration `jf` (`0` if no chunk holds the slot). -/
def slotWord (τ : Ty) (s jf m : ℕ) : ℕ :=
  match (B.ch τ).find? fun c ↦ decide (c.s0 ≤ s ∧ s < c.s0 + c.n) with
  | some c => c.bases.getD m 0 + (s - c.s0) * 2 ^ B.l + jf
  | none => 0

end BLay

/-! ## Auxiliary rows (`BITS`, B1-Q) -/

/-- An operand of an auxiliary row. -/
inductive AOp where
  /-- The word `base + stride·j` at iteration `j` (a free committed word: `BITS`' bit columns). -/
  | word (base stride : ℕ)
  /-- The cell `a.at [j]` (through the layout). -/
  | cell (a : Addr)
  /-- The constant `1`. -/
  | one
  deriving DecidableEq, Repr, Inhabited

/-- An auxiliary constraint row: its entries `(matrix o, operand, weight)` (`o`: 0 `A`, 1 `B`, 2 `D`, 3 `W`). -/
structure ARow where
  /-- The entries. -/
  ops : List (ℕ × AOp × FE)
  deriving Inhabited

/-- An auxiliary block: `2^l` iterations of its rows (constraint ranks = row indices). -/
structure ABlk where
  /-- `log₂` of the iterations. -/
  l : ℕ
  /-- The rows. -/
  rows : List ARow
  deriving Inhabited

/-! ## Constraint chunks -/

/-- A constraint chunk: ranks `[r0, r0 + n)` of block `blk` (`blk` at or past the block count `nB`: auxiliary
block `blk − nB`) with `2^l` iterations; rank `r` at iteration `jf` is slot `base + (r − r0)·2^l + jf`. -/
structure XChunk where
  /-- The block. -/
  blk : ℕ
  /-- `log₂` of its iterations (copy). -/
  l : ℕ
  /-- The first rank. -/
  r0 : ℕ
  /-- The ranks. -/
  n : ℕ
  /-- The first slot. -/
  base : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The slots after a chunk. -/
def XChunk.top (c : XChunk) : ℕ := c.base + c.n * 2 ^ c.l

/-! ## The layout -/

/-- **The typed layout of a program.** -/
structure Lay where
  /-- Input `K` cells (copy of `Q.nInK`). -/
  nInK : ℕ
  /-- Input `E` cells. -/
  nInE : ℕ
  /-- The input regions (cells below `nIn`). -/
  inp : List DReg
  /-- The dense result regions (committed cells in cell order). -/
  dense : List DReg
  /-- The blocks. -/
  blocks : List BLay
  /-- The auxiliary blocks (`BITS` rows). -/
  aux : List ABlk
  /-- The constraint chunks, sorted by `base`. -/
  xs : List XChunk
  /-- The word of the constant `1`. -/
  one : ℕ
  /-- The word space's regions, sorted by `base`. -/
  yregs : List YReg
  /-- **Constant input cells** (B1-Q/B-DES §1.3: QLT's public table in `Φ_Q`): `K` cells `[lo, lo + |vs|)` with
  the values `vs`. They have no word: an operand naming one is the word `1` with the value as weight. -/
  cst : List (ℕ × List FK) := []
  deriving Inhabited

namespace Lay

variable (lay : Lay)

/-! ### Words -/

/-- The value of `K` cell `n` if it is a constant input cell. -/
def cst? (n : ℕ) : Option FK :=
  (lay.cst.find? fun r ↦ decide (r.1 ≤ n ∧ n < r.1 + r.2.length)).map fun r ↦ r.2.getD (n - r.1) 0

/-- The input or dense region holding cell `n` of memory `τ`. -/
def dreg? (τ : Ty) (n : ℕ) : Option DReg :=
  (lay.dense ++ lay.inp).find? fun d ↦ d.ty == τ && decide (d.lo ≤ n ∧ n < d.lo + d.n)

/-- Limb `m` of cell `n` of memory `τ` in its input or dense region (`0` if none). -/
def wordD (τ : Ty) (n m : ℕ) : ℕ :=
  match lay.dreg? τ n with
  | some d => d.word n m
  | none => 0

/-- The block whose results hold cell `n` of memory `τ`. -/
def owner? (τ : Ty) (n : ℕ) : Option ℕ :=
  (List.range lay.blocks.length).find? fun b ↦
    let B := lay.blocks.getD b default
    decide (B.st τ ≤ n ∧ n < B.st τ + B.tw τ * 2 ^ B.l)

/-- A committed result cell: its dense region, else its slot's chunk. -/
def wordC (B : BLay) (τ : Ty) (n s jf m : ℕ) : ℕ :=
  match lay.dreg? τ n with
  | some d => d.word n m
  | none => B.slotWord τ s jf m

/-- **The word of a `K` cell**: an input cell's region word; a committed result's dense or chunk word; a static
`readd`'s target input cell's word. -/
def wordK (n : ℕ) : ℕ :=
  match lay.owner? .K n with
  | some b =>
    let B := lay.blocks.getD b default
    let off := n - B.stK
    match B.srcK.getD (off % B.twK) default with
    | .slot s => lay.wordC B .K n s (off / B.twK) 0
    | .alias tgt => lay.wordD .K (tgt.getD (off / B.twK) 0) 0
    | .load _ => 0
  | none => lay.wordD .K n 0

/-- **The word of limb `m` of an `E` cell**: an input cell's region word; a committed result's dense or chunk
word; a `loadE` result's operand `m` (a `K` cell at the iteration). -/
def wordE (n m : ℕ) : ℕ :=
  match lay.owner? .E n with
  | some b =>
    let B := lay.blocks.getD b default
    let off := n - B.stE
    match B.srcE.getD (off % B.twE) default with
    | .slot s => lay.wordC B .E n s (off / B.twE) m
    | .load args => lay.wordK ((args.getD m default).at (unflat B.dims (off / B.twE)))
    | .alias _ => 0
  | none => lay.wordD .E n m

/-! ### Slots -/

/-- The chunk of rank `r` of block `b` (constraint or auxiliary). -/
def xchunk? (b r : ℕ) : Option XChunk :=
  lay.xs.find? fun c ↦ c.blk == b && decide (c.r0 ≤ r ∧ r < c.r0 + c.n)

/-- The slot of rank `r` of block `b` at iteration `jf` (`0` if no chunk holds it). -/
def slotR (b r jf : ℕ) : ℕ :=
  match lay.xchunk? b r with
  | some c => c.base + (r - c.r0) * 2 ^ c.l + jf
  | none => 0

/-- **`lay.slot b t jf`**: the constraint slot of template row `t` of block `b` at iteration `jf`. -/
def slot (b t jf : ℕ) : ℕ :=
  match (lay.blocks.getD b default).cr.getD t none with
  | some r => lay.slotR b r jf
  | none => 0

/-- The slot of row `r` of auxiliary block `k` at iteration `j`. -/
def auxSlot (k r j : ℕ) : ℕ := lay.slotR (lay.blocks.length + k) r j

end Lay

/-! ## The memory read off the words -/

/-- **The memory read off `z`** through the layout: `K` cell `n` is its constant (`lay.cst`) or `z(word K n)`;
`E` cell `n` is `Σ_m y^m · z(word E n m)` (a `loadE` cell through its operands' words, which are never constant:
`cstOk`). -/
def memOf (lay : Lay) (z : ℕ → FK) : Mem :=
  ⟨fun n ↦ (lay.cst? n).getD (z (lay.wordK n)), fun n ↦
    FE.ofK (z (lay.wordE n 0)) + FE.y * FE.ofK (z (lay.wordE n 1)) +
      FE.y * FE.y * FE.ofK (z (lay.wordE n 2))⟩

/-! ## The check -/

/-- A constraint row: `muladd`, `lin`, `assert0`, `fixmul`, the first row of an `E2` twin pair (its slot carries
both coordinates, `LvmWiringX`; the second row has none) (`loadE` is virtual; `readd` is the mini-bus's or
static). -/
def Row.isCon (r : Row) : Bool :=
  match r.op with
  | .muladd => true
  | .lin .. => true
  | .assert0 => true
  | .fixmul => true
  | .e2 _ false => true
  | _ => false

/-- The source of a writer fits its operation: `loadE` is virtual with the row's operands (an `E` result of `K`
operands); a `readd` is committed (mini-bus) or a static alias of `size` input cells; every other writer is
committed. -/
def srcOk (r : Row) (size nInK : ℕ) : CSrc → Bool
  | .slot _ => r.op.kind != .loadE
  | .load args => r.op.kind == .loadE && r.ty == .E && args == r.args && args.all (·.ty == .K)
  | .alias tgt => r.op.kind == .readd && r.ty == .K && tgt.length == size && tgt.all (· < nInK)

/-- The template walk: every writer's source fits, the sources are consumed in rank order, and the constraint
ranks are consecutive (`rC` the next one). -/
def tplOk (size nInK : ℕ) : List Row → List (Option ℕ) → List CSrc → List CSrc → ℕ → Bool
  | [], cr, sK, sE, _ => cr.isEmpty && sK.isEmpty && sE.isEmpty
  | _ :: _, [], _, _, _ => false
  | r :: rs, c :: cr, sK, sE, rC =>
    let okC := c == (if Row.isCon r then some rC else none)
    let rC' := if Row.isCon r then rC + 1 else rC
    match r.writes, sK, sE with
    | some .K, s :: sK', _ => okC && srcOk r size nInK s && tplOk size nInK rs cr sK' sE rC'
    | some .E, _, s :: sE' => okC && srcOk r size nInK s && tplOk size nInK rs cr sK sE' rC'
    | none, _, _ => okC && tplOk size nInK rs cr sK sE rC'
    | _, _, _ => false

/-- The constraint rows of a template. -/
def nCon (B : Block) : ℕ := (B.tpl.filter Row.isCon).length

/-- The chunks of block `b` cover its ranks `[r, n)` consecutively, in list order. -/
def chunksCover (l : ℕ) : List XChunk → ℕ → ℕ → Bool
  | [], r, n => r == n
  | c :: cs, r, n => c.l == l && c.r0 == r && 0 < c.n && chunksCover l cs (r + c.n) n

/-- The chunks sorted by base, disjoint, below `2^xVars`. -/
def xsSorted : List XChunk → Bool
  | [] => true
  | [c] => decide (c.top ≤ 2 ^ xVars)
  | c :: c' :: cs => decide (c.top ≤ c'.base) && xsSorted (c' :: cs)

/-- The word regions sorted by base, disjoint, aligned, below `2^yVars`. -/
def yregsSorted : List YReg → Bool
  | [] => true
  | [r] => decide (r.base % 2 ^ r.log = 0 ∧ r.base + 2 ^ r.log ≤ 2 ^ yVars)
  | r :: r' :: rs => decide (r.base % 2 ^ r.log = 0 ∧ r.base + 2 ^ r.log ≤ r'.base) && yregsSorted (r' :: rs)

/-- A region's words are below `2^yVars`. -/
def dregFits (d : DReg) : Bool :=
  if d.lanes ≤ 1 then d.bases.length == d.ty.limbs && d.bases.all fun b ↦ decide (b + d.n ≤ 2 ^ yVars)
  else d.ty == .K && d.n % d.lanes == 0 && d.laneBases.length == d.lanes &&
    d.laneBases.all fun b ↦ decide (b + d.n / d.lanes ≤ 2 ^ yVars)

/-- A block's chunks' words are below `2^yVars`. -/
def chFits (l : ℕ) (τ : Ty) (c : RChunk) : Bool :=
  c.bases.length == τ.limbs && c.bases.all fun b ↦ decide (b + c.n * 2 ^ l ≤ 2 ^ yVars)

/-- The blocks are copies of the program's, with consecutive cell ranges from the inputs. -/
def blocksOk (nInK : ℕ) (xs : List XChunk) : ℕ → ℕ → ℕ → List BLay → List Block → Bool
  | _, _, _, [], [] => true
  | b, sK, sE, B :: Bs, Bq :: Bqs =>
    B.dims == Bq.dims && B.stK == sK && B.stE == sE && B.twK == Bq.tw .K && B.twE == Bq.tw .E &&
      tplOk Bq.size nInK Bq.tpl B.cr B.srcK B.srcE 0 &&
      B.chK.all (chFits B.l .K) && B.chE.all (chFits B.l .E) &&
      chunksCover B.l (xs.filter (·.blk == b)) 0 (nCon Bq) &&
      blocksOk nInK xs (b + 1) (sK + B.twK * Bq.size) (sE + B.twE * Bq.size) Bs Bqs
  | _, _, _, _, _ => false

/-- An auxiliary operand's words are below `2^yVars` (cells: through the layout, always). -/
def aopFits (l : ℕ) : AOp → Bool
  | .word base stride => decide (base + stride * (2 ^ l - 1) < 2 ^ yVars)
  | _ => true

/-- The auxiliary blocks: matrices `o < 4`, words below `2^yVars`, their chunks cover their rows. -/
def auxOk (xs : List XChunk) : ℕ → List ABlk → Bool
  | _, [] => true
  | k, A :: As =>
    A.rows.all (fun r ↦ r.ops.all fun e ↦ decide (e.1 < 4) && aopFits A.l e.2.1) &&
      chunksCover A.l (xs.filter (·.blk == k)) 0 A.rows.length && auxOk xs (k + 1) As

/-- The cells `[lo, hi]` miss every constant region. -/
def cstMiss (cst : List (ℕ × List FK)) (lo hi : ℕ) : Bool := cst.all fun r ↦ hi < r.1 || r.1 + r.2.length ≤ lo

/-- **The constant cells are inputs, never a `loadE` operand nor a static `readd`'s target** (so `memOf`'s `E`
cells and the aliases read words only). -/
def cstOk (cst : List (ℕ × List FK)) (nInK : ℕ) (blocks : List BLay) (Qb : List Block) : Bool :=
  cst.all (fun r ↦ decide (r.1 + r.2.length ≤ nInK)) &&
    (Qb.all fun B ↦ B.tpl.all fun r ↦ r.op.kind != .loadE || r.args.all fun a ↦
      cstMiss cst a.base (a.base + dot a.strides (B.dims.map fun d ↦ 2 ^ d - 1))) &&
    blocks.all fun B ↦ B.srcK.all fun s ↦ match s with
      | .alias tgt => tgt.all fun n ↦ cstMiss cst n n
      | _ => true

namespace Lay

variable (lay : Lay)

/-- **The layout check** (decidable, per block and per template row, no enumeration of instances): `lay` is a
layout of `Q` and fits `2^xVars × 2^yVars`. -/
def okB (Q : Program) : Bool :=
  lay.nInK == Q.nInK && lay.nInE == Q.nInE && lay.blocks.length == Q.blocks.length &&
    blocksOk lay.nInK lay.xs 0 Q.nInK Q.nInE lay.blocks Q.blocks &&
    auxOk lay.xs lay.blocks.length lay.aux &&
    xsSorted lay.xs && yregsSorted lay.yregs &&
    lay.inp.all dregFits && lay.dense.all dregFits && decide (lay.one < 2 ^ yVars) &&
    cstOk lay.cst lay.nInK lay.blocks Q.blocks

/-- **`lay` is a layout of `Q`.** -/
def Ok (Q : Program) : Prop := lay.okB Q = true

end Lay

end Lvm.Typed

end ScopeLvmTypedLayout

section ScopeLvmQBuildWf
-- New for lvm (WP-11b-QL): the one-pass program check of `LvmQBuild` implies WP-10's `Program.wf`.

/-!
# The fast program check

`Program.wf` recomputes `Q.start` per row (`O(rows · blocks)`), which is slow under `decide` on a
large program. `segsOk` (in `LvmQBuild`) walks the segments once with the running pointer.
**`toProgram_wf`**: `segsOk ⟨nK, nE⟩ (m ⟨nK, nE⟩).2 = true → (toProgram nK nE m).wf = true`.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm.Loop

/-- Every block of `bs` passes the check at its pointer. -/
def BlocksOk : Ptr → List Block → Prop
  | _, [] => True
  | p, B :: bs => blockOkAt p B = true ∧ BlocksOk (p.advBs [B]) bs

theorem blocksOk_iff : ∀ (p : Ptr) (bs : List Block),
    BlocksOk p bs ↔ ∀ b < bs.length, blockOkAt (p.advBs (bs.take b)) (bs.getD b default) = true
  | p, [] => by simp [BlocksOk]
  | p, B :: bs => by
    simp only [BlocksOk, blocksOk_iff _ bs, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ b hb
      rcases b with _ | b
      · simpa [Ptr.advBs] using h0
      · have := h b (by omega)
        simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this
    · intro h
      refine ⟨by simpa [Ptr.advBs] using h 0 (by omega), fun b hb => ?_⟩
      have := h (b + 1) (by omega)
      simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this

theorem ptr_at_start (Q : Program) (b : Nat) (τ : Ty) :
    (⟨Q.start .K b, Q.start .E b⟩ : Ptr).at τ = Q.start τ b := by cases τ <;> rfl

theorem rowOk_eq (Q : Program) (b : Nat) (B : Block) (t : Nat) (r : Row) :
    Q.rowOk b B t r = rowOkC (fun τ => (⟨Q.start .K b, Q.start .E b⟩ : Ptr).at τ + B.rank τ t)
      B.dims B.tw r := by
  simp only [ptr_at_start]; rfl

/-- **The block-wise check implies `wf`.** -/
theorem wf_of_blocksOk (Q : Program) (h : BlocksOk ⟨Q.nInK, Q.nInE⟩ Q.blocks) : Q.wf = true := by
  rw [blocksOk_iff] at h
  simp only [Program.wf, List.all_eq_true, List.mem_range]
  intro b hb t ht
  have := h b hb
  rw [← start_ptr] at this
  simp only [blockOkAt, List.all_eq_true, List.mem_range] at this
  rw [rowOk_eq]
  exact this t (by simpa [Program.blk] using ht)

end Lvm.Loop.Build

end ScopeLvmQBuildWf

section ScopeLvmWiringKT
-- New for lvm2 (roll 8 = B1, B1-K): the data types of the wiring's matrix entries and of their operand classes
-- (B1-P1P2 §2), moved out of `LvmWiring` (B1-S0) unchanged so that the kernels and the compiled evaluator
-- (`LvmWiringK`) and the class derivation (`LvmWiringKD`) can be imported by `LvmWiring`.

/-!
# Entries and operand classes

* `Ent`: a matrix entry `(o, x, y, c)`, its index `Ent.idx` on `Φ_Q`'s cube (`o` the low 2 bits, then `x`, then `y`);
* `Aff`: an affine word map of the iteration bits; `Aff.isK1` (a bit injection);
* `OpClass`: the operand classes K1/K3 (`aff`), K2 (`shift`), sub-cube splits (`split`), points;
* `TSrc`, `CTerm`: one term of the matrices (one entry position of one row, at every iteration).
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

/-- A matrix entry: matrix `o` (0 `A`, 1 `B`, 2 `D`, 3 `W`), slot `x`, word `y`, coefficient `c`. -/
structure Ent where
  /-- The matrix. -/
  o : ℕ
  /-- The slot. -/
  x : ℕ
  /-- The word. -/
  y : ℕ
  /-- The coefficient. -/
  c : FE
  deriving DecidableEq, Inhabited

/-- Entries of matrix `o` at slot `x`. -/
def tagE (o x : ℕ) (l : List (ℕ × FE)) : List Ent := l.map fun p ↦ ⟨o, x, p.1, p.2⟩

/-! ## Operand classes (B1-P1P2 §2) -/

/-- Where a term lives: template row `t` of block `b`, or row `r` of auxiliary block `k`. -/
inductive TSrc where
  /-- A template row. -/
  | row (b t : ℕ)
  /-- An auxiliary row. -/
  | aux (k r : ℕ)
  deriving DecidableEq, Repr, Inhabited

end Lvm.Typed

end ScopeLvmWiringKT
end BroadPackedBundle0091

section BroadLvmSelfEval
-- (GOLF2: 15 declarations that `certified` does not use moved verbatim to `LvmQAsmHar47Off`, outside its import closure.)

-- ===== merged from `LvmLoopMle` (GOLF module merge: `LvmLoopMle.lean` is now a stub importing `LvmSelfEval`) =====
section

/-!
# Multilinear extensions and the closed forms of the fixed columns

`mle r f` (`LvmLoopTable`) is the multilinear extension of the table `f` on `[0, 2^|r|)` at `r`, bit
`i` of the row index the variable `r_i`; (`eqW` is the `eq` kernel of the usual form `Σ_x eq(r, x)·f x`.)

* `mle_split`: the extension at `r₁ ++ r₂` is the extension over the high bits of the extensions over
  the low bits (the tensor rule that makes a piece's columns `tpl ⊗ power`).
* `mle_pow`: the power column `x ↦ c^x` has extension `powEval` (`Π_b (1 - r_b + r_b c^{2^b})`).
* `mle_box`: the column `j ↦ g^{dot s (unflat D j)}` has extension `boxEval D s`.
* **`pieceEval_eq`**: for every piece, every address column (result or operand) and every constant
  column, `pieceEval` is the extension of the fixed column (`fval`) at the piece's point.
* `mle_fixmul`: a `fixmul` piece's multiplier column has extension `Σ_c eq(r_c, c)·mle r_x F_c`,
  a combination of the glue columns' extensions (the self-evaluation identity, `LvmSelfEval`).
-/

namespace Lvm.Loop

open FE Program

namespace Program

variable (Q : Program)

end Program

end Lvm.Loop
end
-- ===== end of `LvmLoopMle` =====

/-!
# Self-evaluation: the program evaluates its own glue columns

BLUEPRINT §4.5 (D10). The child's verifier needs the extension of every fixed column of every piece
at its table-sumcheck point. Structured columns have closed forms (`pieceEval_eq`); the glue's
columns (pieces of blocks with no loop dimension, `Program.glue`) are evaluated *by the program*:

* `eqLevel`: one level of an `eq` table, a loop block of two `muladd` rows; `eqLevel_spec`: from
  `eq(pt, ·)` on `2^k` cells to `eq(ρ :: pt, ·)` on `2^(k+1)` cells. `n` levels give `eqW r` for any
  point (`r` reversed into the levels).
* `fixPro`: a prologue writing one zero per glue column (the accumulators' initial values).
* `fixBlock dc dx eb s₀`: dims `[dc, dx]`, one `fixmul` row
  `acc[c, x] = F_c(x)·eq[x] + acc[c, x - 1]` with `F_c(x)` the glue matrix (`fixMat [c, x]`), `eq[x]`
  the cell `eb + x`, `acc[c, x]` the cell `s₀ + c + 2^dc·x`.
* **`fixmul_mle`**: in every memory satisfying the rows, with `eq[x] = eqW r x` and zero initial
  values, the last accumulator of column `c` is `mle r (fixMat [c, ·])`: the extension of glue column
  `c` (zero-extended to `2^dx` rows) at `r`.
* `mle_fixF`: the `fixmul` piece's own multiplier column has extension
  `mle r_c (c ↦ mle r_x (fixMat [c, ·]))`, a combination of the accumulators: no new unstructured
  column appears, so a program that contains its glue's `fixmul` block is a fixed point (the toy in
  `LvmLoopToy` closes it).

All statements are about any memory with `Holds` (the committed one by `loopir_sound`'s proof, or the
interpreter's by `interp_holds`).
-/

namespace Lvm.Loop

open FE Program

end Lvm.Loop
end BroadLvmSelfEval
