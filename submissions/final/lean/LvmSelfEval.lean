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

/-- A loop index lies in the box of `dims`. -/
def InBox : List Nat → List Nat → Prop
  | [], [] => True
  | d :: ds, j :: js => j < 2 ^ d ∧ InBox ds js
  | _, _ => False

theorem unflat_inBox : ∀ (ds : List Nat) (n : Nat), InBox ds (unflat ds n)
  | [], _ => trivial
  | d :: ds, n => ⟨Nat.mod_lt _ (Nat.two_pow_pos d), unflat_inBox ds _⟩

theorem flat_unflat : ∀ (ds : List Nat) (n : Nat), flat ds (unflat ds n) = n % 2 ^ ds.sum
  | [], n => by simp only [flat, List.sum_nil, pow_zero, Nat.mod_one]
  | d :: ds, n => by
    simp only [unflat, flat, flat_unflat ds, List.sum_cons, Nat.pow_add]
    rw [Nat.mod_mul]

theorem flat_unflat_of_lt (ds : List Nat) {n : Nat} (h : n < 2 ^ ds.sum) :
    flat ds (unflat ds n) = n := by
  rw [flat_unflat, Nat.mod_eq_of_lt h]

/-- **The read bound**: on the box, `dot s j ≤ maxExcess s D w + w · flat D j`. -/
theorem dot_le_maxExcess : ∀ (s D j : List Nat) (w : Nat), InBox D j →
    dot s j ≤ maxExcess s D w + w * flat D j
  | [], _, _, _, _ => by simp only [dot, zero_le]
  | _ :: _, [], [], _, _ => by simp only [dot, zero_le]
  | _ :: _, [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | s :: ss, d :: ds, j :: js, w, ⟨hj, h⟩ => by
    have ih := dot_le_maxExcess ss ds js (w * 2 ^ d) h
    simp only [dot, maxExcess, flat]
    have hj' : j ≤ 2 ^ d - 1 := by omega
    have h1 : s * j ≤ (s - w) * (2 ^ d - 1) + w * j := by
      calc s * j ≤ ((s - w) + w) * j := Nat.mul_le_mul_right _ (by omega)
        _ = (s - w) * j + w * j := by ring
        _ ≤ (s - w) * (2 ^ d - 1) + w * j := by
          have := Nat.mul_le_mul_left (s - w) hj'
          omega
    have h2 : w * (j + 2 ^ d * flat ds js) = w * j + w * 2 ^ d * flat ds js := by ring
    rw [h2]
    omega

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

/-! ## The clock chain -/

/-- The clocks of a list of instances start at `k`, `e` and advance by each instance's writes. -/
def Chain : Nat → Nat → List Inst → Prop
  | _, _, [] => True
  | k, e, i :: L => i.ck = k ∧ i.ce = e ∧ Chain (k + i.row.w .K) (e + i.row.w .E) L

/-- Writes of memory `τ` among instances. -/
def instW (τ : Ty) (L : List Inst) : Nat := (L.map fun i => i.row.w τ).sum

theorem chain_append : ∀ (L₁ L₂ : List Inst) (k e : Nat),
    Chain k e (L₁ ++ L₂) ↔ Chain k e L₁ ∧ Chain (k + instW .K L₁) (e + instW .E L₁) L₂
  | [], L₂, k, e => by simp only [List.nil_append, Chain, instW, List.map_nil, List.sum_nil,
      add_zero, true_and]
  | i :: L₁, L₂, k, e => by
    simp only [List.cons_append, Chain, chain_append L₁ L₂, instW, List.map_cons, List.sum_cons,
      Nat.add_assoc, and_assoc]

theorem chain_tplInsts {b jf : Nat} {j : List Nat} :
    ∀ (rs : List Row) (t k e : Nat), Chain k e (tplInsts b jf j t k e rs) ∧
      instW .K (tplInsts b jf j t k e rs) = rowsW .K rs ∧
      instW .E (tplInsts b jf j t k e rs) = rowsW .E rs
  | [], _, _, _ => by simp only [tplInsts, Chain, instW, List.map_nil, List.sum_nil, rowsW,
      and_self]
  | r :: rs, t, k, e => by
    obtain ⟨h1, h2, h3⟩ := chain_tplInsts rs (t + 1) (k + r.w .K) (e + r.w .E)
    refine ⟨⟨rfl, rfl, h1⟩, ?_, ?_⟩
    · simp only [tplInsts, instW, List.map_cons, List.sum_cons, rowsW] at h2 ⊢; rw [h2]
    · simp only [tplInsts, instW, List.map_cons, List.sum_cons, rowsW] at h3 ⊢; rw [h3]

theorem chain_range_flatMap (f : Nat → List Inst) (cK cE : Nat) (k e : Nat)
    (hf : ∀ n, Chain (k + cK * n) (e + cE * n) (f n) ∧ instW .K (f n) = cK ∧ instW .E (f n) = cE) :
    ∀ n, Chain k e ((List.range n).flatMap f) ∧ instW .K ((List.range n).flatMap f) = cK * n ∧
      instW .E ((List.range n).flatMap f) = cE * n
  | 0 => by simp only [List.range_zero, List.flatMap_nil, Chain, instW, List.map_nil, List.sum_nil,
      mul_zero, and_self]
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := chain_range_flatMap f cK cE k e hf n
    obtain ⟨g1, g2, g3⟩ := hf n
    have hW : ∀ τ, instW τ ((List.range n).flatMap f ++ f n) =
        instW τ ((List.range n).flatMap f) + instW τ (f n) := by
      intro τ; simp only [instW, List.map_append, List.sum_append, Nat.add_left_cancel_iff]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, chain_append, hW, hW, h2, h3,
      g2, g3]
    exact ⟨⟨h1, by simpa [h2, h3] using g1⟩, by ring, by ring⟩

namespace Program

variable (Q : Program)

theorem chain_blockInsts (b : Nat) :
    Chain (Q.start .K b) (Q.start .E b) (Q.blockInsts b (Q.blk b)) ∧
      instW .K (Q.blockInsts b (Q.blk b)) = (Q.blk b).tw .K * (Q.blk b).size ∧
      instW .E (Q.blockInsts b (Q.blk b)) = (Q.blk b).tw .E * (Q.blk b).size := by
  have := chain_range_flatMap (fun jf => tplInsts b jf (unflat (Q.blk b).dims jf) 0
      (Q.start .K b + (Q.blk b).tw .K * jf) (Q.start .E b + (Q.blk b).tw .E * jf) (Q.blk b).tpl)
    ((Q.blk b).tw .K) ((Q.blk b).tw .E) (Q.start .K b) (Q.start .E b) (fun n => by
      obtain ⟨h1, h2, h3⟩ := chain_tplInsts (b := b) (jf := n) (j := unflat (Q.blk b).dims n)
        (Q.blk b).tpl 0 (Q.start .K b + (Q.blk b).tw .K * n) (Q.start .E b + (Q.blk b).tw .E * n)
      exact ⟨h1, h2, h3⟩) (Q.blk b).size
  exact this

theorem start_succ (τ : Ty) {b : Nat} (hb : b < Q.blocks.length) :
    Q.start τ (b + 1) = Q.start τ b + (Q.blk b).tw τ * (Q.blk b).size := by
  simp only [start, List.take_add_one, List.getElem?_eq_getElem hb, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Q.blk_eq hb]
  omega

theorem chain_insts_prefix : ∀ n, n ≤ Q.blocks.length →
    Chain Q.nInK Q.nInE ((List.range n).flatMap fun b => Q.blockInsts b (Q.blk b)) ∧
      Q.nInK + instW .K ((List.range n).flatMap fun b => Q.blockInsts b (Q.blk b)) = Q.start .K n ∧
      Q.nInE + instW .E ((List.range n).flatMap fun b => Q.blockInsts b (Q.blk b)) = Q.start .E n
  | 0, _ => by simp only [List.range_zero, List.flatMap_nil, Chain, instW, List.map_nil,
      List.sum_nil, add_zero, start, nIn, List.take_zero, and_self]
  | n + 1, hn => by
    obtain ⟨h1, h2, h3⟩ := chain_insts_prefix n (by omega)
    obtain ⟨g1, g2, g3⟩ := Q.chain_blockInsts n
    have hW : ∀ τ, instW τ ((List.range n).flatMap (fun b => Q.blockInsts b (Q.blk b)) ++
        Q.blockInsts n (Q.blk n)) = instW τ ((List.range n).flatMap fun b => Q.blockInsts b (Q.blk b)) +
          instW τ (Q.blockInsts n (Q.blk n)) := by
      intro τ; simp only [instW, List.map_append, List.sum_append, Nat.add_left_cancel_iff]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, chain_append, hW, hW,
      Q.start_succ .K (by omega), Q.start_succ .E (by omega), ← h2, ← h3, g2, g3]
    refine ⟨⟨h1, ?_⟩, by ring, by ring⟩
    rw [h2, h3]; exact g1

/-- **The interpreter's clock chain**: the instances' clocks are the counts of cells defined before
them, from the inputs to `cells`. -/
theorem chain_insts : Chain Q.nInK Q.nInE Q.insts ∧ Q.nInK + instW .K Q.insts = Q.cells .K ∧
    Q.nInE + instW .E Q.insts = Q.cells .E :=
  Q.chain_insts_prefix Q.blocks.length le_rfl

end Program

theorem chain_clock_le : ∀ (L : List Inst) (k e : Nat), Chain k e L → ∀ i ∈ L,
    k ≤ i.ck ∧ e ≤ i.ce ∧ i.ck + i.row.w .K ≤ k + instW .K L ∧ i.ce + i.row.w .E ≤ e + instW .E L
  | [], _, _, _, _, h => by simp only [List.not_mem_nil] at h
  | j :: L, k, e, ⟨hk, he, hc⟩, i, hi => by
    simp only [instW, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.mp hi with rfl | hi
    · subst hk he; omega
    · have := chain_clock_le L _ _ hc i hi
      simp only [instW] at this
      omega

/-! ## The program check, per instance -/

namespace Program

variable (Q : Program)

theorem inst_clock (b jf t : Nat) (τ : Ty) :
    (Q.inst b jf t).clock τ = Q.start τ b + (Q.blk b).tw τ * jf + (Q.blk b).rank τ t := by
  cases τ <;> rfl

theorem rowOk_of_wf (hwf : Q.wf = true) {b t : Nat} (hb : b < Q.blocks.length)
    (ht : t < (Q.blk b).tpl.length) :
    Q.rowOk b (Q.blk b) t ((Q.blk b).tpl.getD t default) = true := by
  simp only [wf, List.all_eq_true, List.mem_range] at hwf
  exact hwf b hb t ht

/-- The program check gives, per instance: the row is well typed, every operand reads a cell defined
before it, and a `readd`'s region is defined before it. -/
theorem inst_ok (hwf : Q.wf = true) {b jf t : Nat} (hb : b < Q.blocks.length)
    (hjf : jf < (Q.blk b).size) (ht : t < (Q.blk b).tpl.length) :
    (Q.inst b jf t).row.typeOk = true ∧
      (∀ a ∈ (Q.inst b jf t).row.args, a.at (Q.inst b jf t).j < (Q.inst b jf t).clock a.ty) ∧
      (∀ lo m, (Q.inst b jf t).row.op = .readd lo m →
        lo + 2 ^ m ≤ (Q.inst b jf t).clock (Q.inst b jf t).row.ty) := by
  have h := Q.rowOk_of_wf hwf hb ht
  simp only [rowOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun a ha => ?_, fun lo m hop => ?_⟩
  · have hb2 := h2 a ha
    have hd := dot_le_maxExcess a.strides (Q.blk b).dims (unflat (Q.blk b).dims jf)
      ((Q.blk b).tw a.ty) (unflat_inBox _ _)
    rw [flat_unflat_of_lt _ hjf] at hd
    rw [inst_clock]
    simp only [Addr.at, inst]
    omega
  · simp only [inst] at hop
    rw [hop] at h3
    simp only [decide_eq_true_eq] at h3
    rw [inst_clock]; simp only [inst]; omega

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

/-- Two memories agree on the first `nk` `K` cells and `ne` `E` cells. -/
def Mem.Agrees (M M' : Mem) (nk ne : Nat) : Prop :=
  (∀ n < nk, M.k n = M'.k n) ∧ (∀ n < ne, M.e n = M'.e n)

/-- The interpreter state as a memory (`0` past the defined cells). -/
def St.mem (s : St) : Mem := ⟨fun n => s.kc.getD n 0, fun n => s.ec.getD n 0⟩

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

/-- The memory holds the inputs. -/
def Inputs (M : Mem) (inK : Array FK) (inE : Array FE) : Prop :=
  (∀ n < Q.nInK, M.k n = inK.getD n 0) ∧ (∀ n < Q.nInE, M.e n = inE.getD n 0)

/-- The interpreter's memory. -/
def interpMem (inK : Array FK) (inE : Array FE) : Mem := (Q.interp inK inE).mem

end Program

/-! ## One step -/

theorem St.rd_eq_mem (s : St) (τ : Ty) (n : Nat) : s.rd τ n = s.mem.rd τ n := by
  cases τ <;> rfl

theorem Mem.rd_agree {M M' : Mem} {nk ne : Nat} (h : M.Agrees M' nk ne) (τ : Ty) (n : Nat)
    (hn : n < (match τ with | .K => nk | .E => ne)) : M.rd τ n = M'.rd τ n := by
  cases τ
  · simp only [Mem.rd, h.1 n hn]
  · simp only [Mem.rd, h.2 n hn]

theorem Inst.clock_K (i : Inst) : i.clock .K = i.ck := rfl
theorem getD_push_lt {α : Type} (a : Array α) (x d : α) {n : Nat} (h : n < a.size) :
    (a.push x).getD n d = a.getD n d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt h, ↓reduceIte, h,
      getElem?_pos, Option.getD_some]

theorem getD_push_eq {α : Type} (a : Array α) (x d : α) : (a.push x).getD a.size d = x := by
  simp only [Array.getD_eq_getD_getElem?, Array.size_push, lt_add_iff_pos_right, Order.lt_one_iff,
      getElem?_pos, Array.getElem_push_eq, Option.getD_some]

/-- `1` if the memories are the same. -/
def Ty.ind (τ σ : Ty) : Nat := if τ = σ then 1 else 0

/-- The clock of memory `τ` among the two. -/
def Ty.pick (τ : Ty) (k e : Nat) : Nat := match τ with | .K => k | .E => e

theorem Inst.clock_eq_pick (i : Inst) (τ : Ty) : i.clock τ = τ.pick i.ck i.ce := by cases τ <;> rfl

/-- Pushing the memory's own next cell keeps the agreement one cell further. -/
theorem agrees_put {M : Mem} {s : St} {k e : Nat} (hk : s.kc.size = k) (he : s.ec.size = e)
    (h : M.Agrees s.mem k e) (τ : Ty) :
    M.Agrees (s.put τ (M.rd τ (τ.pick k e))).mem (k + τ.ind .K) (e + τ.ind .E) ∧
      (s.put τ (M.rd τ (τ.pick k e))).kc.size = k + τ.ind .K ∧
      (s.put τ (M.rd τ (τ.pick k e))).ec.size = e + τ.ind .E := by
  cases τ
  · refine ⟨⟨fun n hn => ?_, fun n hn => ?_⟩, ?_, ?_⟩
    · simp only [St.put, St.mem, Ty.ind, Ty.pick, Mem.rd, if_pos rfl] at hn ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
      · rw [getD_push_lt _ _ _ (hk ▸ hn)]; exact h.1 n hn
      · rw [← hk, getD_push_eq]; rfl
    · simp only [St.put, St.mem, Ty.ind] at hn ⊢
      exact h.2 n (by simpa using hn)
    · simp only [St.put, Array.size_push, hk, Ty.ind, ↓reduceIte, Nat.add_left_cancel_iff]
    · simp only [St.put, he, Ty.ind, reduceCtorEq, ↓reduceIte, add_zero]
  · refine ⟨⟨fun n hn => ?_, fun n hn => ?_⟩, ?_, ?_⟩
    · simp only [St.put, St.mem, Ty.ind] at hn ⊢
      exact h.1 n (by simpa using hn)
    · simp only [St.put, St.mem, Ty.ind, Ty.pick, Mem.rd, if_pos rfl] at hn ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
      · rw [getD_push_lt _ _ _ (he ▸ hn)]; exact h.2 n hn
      · rw [← he, getD_push_eq]
    · simp only [St.put, hk, Ty.ind, reduceCtorEq, ↓reduceIte, add_zero]
    · simp only [St.put, Array.size_push, he, Ty.ind, ↓reduceIte, Nat.add_left_cancel_iff]

theorem Row.w_of_writes {r : Row} {τ : Ty} (h : r.writes = some τ) (σ : Ty) : r.w σ = τ.ind σ := by
  simp only [Row.w, h, Option.some.injEq, Ty.ind]

/-- The conditions the program check and the instance list give one instance. -/
structure InstOk (Q : Program) (i : Inst) : Prop where
  typeOk : i.row.typeOk = true
  reads : ∀ a ∈ i.row.args, a.at i.j < i.clock a.ty
  region : ∀ lo m, i.row.op = .readd lo m → lo + 2 ^ m ≤ i.clock i.row.ty
  cells : ∀ τ, i.clock τ ≤ Q.cells τ

namespace Program

variable (Q : Program)

@[simp] theorem St.put_inb (s : St) (τ : Ty) (v : FE) : (s.put τ v).inb = s.inb := by
  cases τ <;> rfl

@[simp] theorem St.put_ok (s : St) (τ : Ty) (v : FE) : (s.put τ v).ok = s.ok := by
  cases τ <;> rfl

theorem step_inb (s : St) (i : Inst) (h : (Q.step s i).inb = true) : s.inb = true := by
  rcases hop : i.row.op with _ | ⟨k, k'⟩ | _ | _ | _ | ⟨lo, m⟩ <;>
    simp only [step, hop, St.put_inb] at h <;> try exact h
  split at h
  · simpa using h
  · simp only [Bool.false_eq_true] at h

theorem foldl_inb : ∀ (L : List Inst) (s : St), (L.foldl Q.step s).inb = true → s.inb = true
  | [], _, h => h
  | i :: L, s, h => Q.step_inb s i (foldl_inb L _ h)

theorem findExp_some {α : FK} {lo m e : Nat} (h : findExp α lo m = some e) :
    ∃ i < 2 ^ m, e = lo + i ∧ FK.x ^ (lo + i) = α := by
  simp only [findExp, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hi
  have hp := List.find?_some hi
  simp only [List.mem_range] at hmem
  exact ⟨i, hmem, rfl, by simpa using hp⟩

theorem arg_mem {i : Inst} {o : Nat} (h : o < i.row.args.length) : i.arg o ∈ i.row.args := by
  simp only [Inst.arg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-- A step that defines the result cell as the memory's: the agreement moves one cell. -/
theorem step_put_spec {M : Mem} {s : St} {i : Inst} (hk : s.kc.size = i.ck) (he : s.ec.size = i.ce)
    (hag : M.Agrees s.mem i.ck i.ce) {τ : Ty} (hw : i.row.writes = some τ) (hτ : i.row.ty = τ) :
    M.Agrees (s.put i.row.ty (M.res i)).mem (i.ck + i.row.w .K) (i.ce + i.row.w .E) ∧
      (s.put i.row.ty (M.res i)).kc.size = i.ck + i.row.w .K ∧
      (s.put i.row.ty (M.res i)).ec.size = i.ce + i.row.w .E := by
  rw [Row.w_of_writes hw, Row.w_of_writes hw, Mem.res, hτ, Inst.clock_eq_pick]
  exact agrees_put hk he hag τ

/-- **One interpreter step** on an instance whose relation holds in `M`, from a state that agrees
with `M` below the clocks: the state still agrees with `M` below the new clocks, and `ok` records the
assertion. -/
theorem step_spec (M : Mem) (s : St) (i : Inst) (hk : s.kc.size = i.ck) (he : s.ec.size = i.ce)
    (hag : M.Agrees s.mem i.ck i.ce) (hdef : Q.RowDef M i) (hok : InstOk Q i)
    (hinj : GInj (max (Q.cells .K) (Q.cells .E))) (hinb : (Q.step s i).inb = true) :
    M.Agrees (Q.step s i).mem (i.ck + i.row.w .K) (i.ce + i.row.w .E) ∧
      (Q.step s i).kc.size = i.ck + i.row.w .K ∧ (Q.step s i).ec.size = i.ce + i.row.w .E ∧
      ((Q.step s i).ok = true ↔ s.ok = true ∧ Program.RowAssert M i) := by
  have hR : ∀ o < i.row.args.length,
      s.rd (i.row.args.getD o default).ty ((i.row.args.getD o default).at i.j) = M.arg i o := by
    intro o ho
    have hlt := hok.reads _ (arg_mem ho)
    simp only [Inst.arg] at hlt
    rw [Inst.clock_eq_pick] at hlt
    rw [St.rd_eq_mem, Mem.arg]
    exact (Mem.rd_agree hag _ _ (by cases h : (i.row.args.getD o default).ty <;>
      simp only [h, Ty.pick] at hlt ⊢ <;> exact hlt)).symm
  have ht := hok.typeOk
  have hput : ∀ τ, i.row.writes = some τ → i.row.ty = τ → Q.step s i = s.put i.row.ty (M.res i) →
      M.Agrees (Q.step s i).mem (i.ck + i.row.w .K) (i.ce + i.row.w .E) ∧
      (Q.step s i).kc.size = i.ck + i.row.w .K ∧ (Q.step s i).ec.size = i.ce + i.row.w .E ∧
      ((Q.step s i).ok = true ↔ s.ok = true ∧ Program.RowAssert M i) := by
    intro τ hw hτ hst
    rw [hst]
    obtain ⟨h1, h2, h3⟩ := step_put_spec hk he hag hw hτ
    refine ⟨h1, h2, h3, ?_⟩
    have hna : i.row.op ≠ .assert0 := by
      intro h; simp only [Row.writes, h, reduceCtorEq] at hw
    have hRA : Program.RowAssert M i := by
      unfold Program.RowAssert
      split
      · rename_i h; exact absurd h hna
      · trivial
    have hok' : ∀ (τ : Ty) (v : FE), (s.put τ v).ok = s.ok := fun τ v => by cases τ <;> rfl
    rw [hok']
    exact ⟨fun h => ⟨h, hRA⟩, fun h => h.1⟩
  rcases hop : i.row.op with _ | ⟨k, k'⟩ | _ | _ | _ | ⟨lo, m⟩ | ⟨f, h⟩
  · refine hput _ (by simp only [Row.writes, hop]) rfl ?_
    simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq, List.length_map] at ht
    simp only [step, hop, hR 0 (by omega), hR 1 (by omega), hR 2 (by omega)]
    simp only [RowDef, hop] at hdef; rw [hdef]
  · refine hput _ (by simp only [Row.writes, hop]) rfl ?_
    simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq, List.length_map] at ht
    simp only [step, hop, hR 0 (by omega), hR 1 (by omega)]
    simp only [RowDef, hop] at hdef; rw [hdef]
  · simp only [Row.typeOk, hop, beq_iff_eq, List.length_map] at ht
    have hw : ∀ σ, i.row.w σ = 0 := fun σ => by simp only [Row.w, Row.writes, hop, reduceCtorEq,
        ↓reduceIte]
    simp only [step, hop, hR 0 (by omega), hR 1 (by omega), hw, Nat.add_zero]
    refine ⟨hag, hk, he, ?_⟩
    simp only [mul_eq_zero, Bool.decide_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        RowAssert, hop]
  · refine hput _ (by simp only [Row.writes, hop]) rfl ?_
    simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq] at ht
    have hl : i.row.args.length = 3 := by
      have := congrArg List.length ht.1; simpa using this
    simp only [step, hop, hR 0 (by omega), hR 1 (by omega), hR 2 (by omega)]
    simp only [RowDef, hop] at hdef; rw [hdef]
  · refine hput _ (by simp only [Row.writes, hop]) rfl ?_
    simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq, List.length_map] at ht
    simp only [step, hop, hR 0 (by omega), hR 1 (by omega)]
    simp only [RowDef, hop] at hdef; rw [hdef]
  · refine hput _ (by simp only [Row.writes, hop]) rfl ?_
    simp only [Row.typeOk, hop, beq_iff_eq] at ht
    have hl : i.row.args.length = 1 := by
      have := congrArg List.length ht; simpa using this
    simp only [RowDef, hop] at hdef
    obtain ⟨e, he1, he2, he3⟩ := hdef
    have hinb' := hinb
    simp only [step, hop, hR 0 (by omega)] at hinb' ⊢
    rcases hf : findExp (M.arg i 0).c₀ lo m with _ | e'
    · rw [hf] at hinb'; simp only [Bool.false_eq_true] at hinb'
    · obtain ⟨i', hi', rfl, hpow⟩ := findExp_some hf
      have hreg := hok.region lo m hop
      have hcl := hok.cells i.row.ty
      have hlt : lo + i' < i.clock i.row.ty := by omega
      have hN : ∀ τ, Q.cells τ ≤ max (Q.cells .K) (Q.cells .E) := by
        intro τ; cases τ <;> simp only [le_max_iff, Std.le_refl, true_or, or_true]
      have hee : e = lo + i' := hinj _ _ (lt_of_lt_of_le he1 (hN _))
        (by have := hN i.row.ty; omega) (he2.trans hpow.symm)
      simp only
      rw [he3, hee, St.rd_eq_mem, Mem.rd_agree hag _ _ (by
        rw [Inst.clock_eq_pick] at hlt; cases h : i.row.ty <;> simp only [h, Ty.pick] at hlt ⊢ <;>
          exact hlt)]
  · refine hput _ (by simp only [Row.writes, hop]) rfl ?_
    simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq, List.length_map] at ht
    simp only [step, hop]
    simp only [RowDef, hop] at hdef; rw [hdef]
    congr 3
    exact f.val_congr fun o ho => by rw [hR o (by omega)]

/-- The interpreter over a list of instances whose relations hold in `M`. -/
theorem fold_spec (M : Mem) (hinj : GInj (max (Q.cells .K) (Q.cells .E))) :
    ∀ (L : List Inst) (s : St) (k e : Nat), Chain k e L → s.kc.size = k → s.ec.size = e →
      M.Agrees s.mem k e → (∀ i ∈ L, Q.RowDef M i ∧ InstOk Q i) → (L.foldl Q.step s).inb = true →
      M.Agrees (L.foldl Q.step s).mem (k + instW .K L) (e + instW .E L) ∧
        ((L.foldl Q.step s).ok = true ↔ s.ok = true ∧ ∀ i ∈ L, Program.RowAssert M i)
  | [], s, k, e, _, _, _, hag, _, _ => by simpa [instW] using hag
  | i :: L, s, k, e, ⟨hck, hce, hch⟩, hk, he, hag, hL, hinb => by
    subst hck hce
    have hinb1 := Q.foldl_inb L _ hinb
    obtain ⟨h1, h2, h3, h4⟩ :=
      Q.step_spec M s i hk he hag (hL i (by simp only [List.mem_cons, true_or])).1 (hL i (by simp only [List.mem_cons, true_or])).2 hinj hinb1
    obtain ⟨g1, g2⟩ := fold_spec M hinj L (Q.step s i) _ _ hch h2 h3 h1
      (fun j hj => hL j (by simp only [List.mem_cons, hj, or_true])) hinb
    refine ⟨by simpa [instW, Nat.add_assoc] using g1, ?_⟩
    rw [List.foldl_cons, g2, h4]
    simp only [and_assoc, List.mem_cons, forall_eq_or_imp]

/-- The program check gives every instance its conditions. -/
theorem instOk_of_mem (hwf : Q.wf = true) {i : Inst} (hi : i ∈ Q.insts) : InstOk Q i := by
  obtain ⟨hch, hK, hE⟩ := Q.chain_insts
  have hc := chain_clock_le _ _ _ hch i hi
  obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := (Q.mem_insts i).mp hi
  obtain ⟨h1, h2, h3⟩ := Q.inst_ok hwf hb hjf ht
  refine ⟨h1, h2, h3, fun τ => ?_⟩
  cases τ
  · show (Q.inst b jf t).ck ≤ _; omega
  · show (Q.inst b jf t).ce ≤ _; omega

/-- **The interpreter is the unique solution.** A memory with the inputs on which every row
relation holds agrees with the interpreter on every cell; the interpreter's `ok` is then "every
gated assertion holds in it". -/
theorem interp_unique (hwf : Q.wf = true) (inK : Array FK) (inE : Array FE)
    (hsz : inK.size = Q.nInK ∧ inE.size = Q.nInE) (M : Mem) (hin : Q.Inputs M inK inE)
    (hM : Q.Holds M) (hinj : GInj (max (Q.cells .K) (Q.cells .E)))
    (hinb : (Q.interp inK inE).inb = true) :
    M.Agrees (Q.interpMem inK inE) (Q.cells .K) (Q.cells .E) ∧
      ((Q.interp inK inE).ok = true ↔ Q.Asserts M) := by
  obtain ⟨hch, hK, hE⟩ := Q.chain_insts
  have := Q.fold_spec M hinj Q.insts ⟨inK, inE, true, true⟩ Q.nInK Q.nInE hch hsz.1 hsz.2
    ⟨fun n hn => hin.1 n hn, fun n hn => hin.2 n hn⟩
    (fun i hi => ⟨hM i hi, Q.instOk_of_mem hwf hi⟩) hinb
  rw [hK, hE] at this
  refine ⟨this.1, ?_⟩
  rw [interp, this.2]
  simp only [true_and, Asserts]

/-! ## The interpreter's memory satisfies every row -/

theorem put_size (s : St) (τ : Ty) (v : FE) :
    (s.put τ v).kc.size = s.kc.size + τ.ind .K ∧ (s.put τ v).ec.size = s.ec.size + τ.ind .E := by
  cases τ <;> simp only [St.put, Array.size_push, Ty.ind, ↓reduceIte, Nat.add_left_cancel_iff,
      reduceCtorEq, add_zero, and_self]

theorem put_mem_lt (s : St) (τ : Ty) (v : FE) :
    (∀ n < s.kc.size, (s.put τ v).kc.getD n 0 = s.kc.getD n 0) ∧
      (∀ n < s.ec.size, (s.put τ v).ec.getD n 0 = s.ec.getD n 0) := by
  cases τ
  · exact ⟨fun n hn => getD_push_lt _ _ _ hn, fun _ _ => rfl⟩
  · exact ⟨fun _ _ => rfl, fun n hn => getD_push_lt _ _ _ hn⟩

theorem Mem.rd_agree' {M M' : Mem} {nk ne : Nat} (h : M.Agrees M' nk ne) (τ : Ty) (n : Nat)
    (hn : n < τ.pick nk ne) : M.rd τ n = M'.rd τ n := Mem.rd_agree h τ n (by cases τ <;> exact hn)

theorem pick_lt_add {τ : Ty} {n k e a b : Nat} (h : n < τ.pick k e) : n < τ.pick (k + a) (e + b) := by
  cases τ <;> simp only [Ty.pick] at h ⊢ <;> omega

theorem pick_lt_ind (τ : Ty) (k e : Nat) : τ.pick k e < τ.pick (k + τ.ind .K) (e + τ.ind .E) := by
  cases τ <;> simp only [Ty.pick, Ty.ind, ↓reduceIte, lt_add_iff_pos_right, Order.lt_one_iff]

/-- Reading below the prefix a state kept. -/
theorem St.mem_rd_prefix {s s' : St} {k e : Nat} (hpK : ∀ n < k, s'.kc.getD n 0 = s.kc.getD n 0)
    (hpE : ∀ n < e, s'.ec.getD n 0 = s.ec.getD n 0) (τ : Ty) (n : Nat) (hn : n < τ.pick k e) :
    s'.mem.rd τ n = s.mem.rd τ n := by
  cases τ
  · simp only [Ty.pick] at hn; simp only [Mem.rd, St.mem, hpK n hn]
  · simp only [Ty.pick] at hn; simp only [Mem.rd, St.mem, hpE n hn]

/-- An `E` value that is a `K` value. -/
def IsK (v : FE) : Prop := FE.ofK v.c₀ = v

theorem isK_ofK (a : FK) : IsK (FE.ofK a) := rfl

theorem isK_add {a b : FE} (ha : IsK a) (hb : IsK b) : IsK (a + b) := by
  rw [← ha, ← hb]
  show IsK (ofKRingHom _ + ofKRingHom _)
  rw [← map_add]; exact isK_ofK _

theorem isK_mul {a b : FE} (ha : IsK a) (hb : IsK b) : IsK (a * b) := by
  rw [← ha, ← hb]
  show IsK (ofKRingHom _ * ofKRingHom _)
  rw [← map_mul]; exact isK_ofK _

theorem put_rd_top (s : St) (τ : Ty) (v : FE) (hv : τ = .K → IsK v) :
    (s.put τ v).mem.rd τ (τ.pick s.kc.size s.ec.size) = v := by
  cases τ
  · simp only [St.put, St.mem, Mem.rd, Ty.pick, getD_push_eq]; exact hv rfl
  · simp only [St.put, St.mem, Mem.rd, Ty.pick, getD_push_eq]

theorem argTy_K {r : Row} (h : (r.args.map (·.ty)).all (· == .K) = true) {o : Nat}
    (ho : o < r.args.length) : (r.args.getD o default).ty = .K := by
  simp only [List.all_eq_true, List.mem_map, beq_iff_eq] at h
  apply h
  exact ⟨_, by simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho,
    Option.getD_some]; exact List.getElem_mem ho, rfl⟩

theorem rd_isK (s : St) (n : Nat) : IsK (s.rd .K n) := rfl

/-- **One step defines its result from cells below its clock.** After the step, the arrays grew by
the row's writes and kept their prefix, and every memory that agrees with the new state below the
new clocks satisfies the row's relation. -/
theorem step_holds (s : St) (i : Inst) (hk : s.kc.size = i.ck) (he : s.ec.size = i.ce)
    (hok : InstOk Q i) (hinb : (Q.step s i).inb = true) :
    (Q.step s i).kc.size = i.ck + i.row.w .K ∧ (Q.step s i).ec.size = i.ce + i.row.w .E ∧
      (∀ n < i.ck, (Q.step s i).kc.getD n 0 = s.kc.getD n 0) ∧
      (∀ n < i.ce, (Q.step s i).ec.getD n 0 = s.ec.getD n 0) ∧
      ∀ M' : Mem, M'.Agrees (Q.step s i).mem (i.ck + i.row.w .K) (i.ce + i.row.w .E) →
        Q.RowDef M' i := by
  have ht := hok.typeOk
  -- the reads of the step are the cells of any agreeing memory
  have hread : ∀ (s' : St), (∀ n < i.ck, s'.kc.getD n 0 = s.kc.getD n 0) →
      (∀ n < i.ce, s'.ec.getD n 0 = s.ec.getD n 0) → ∀ M' : Mem,
      M'.Agrees s'.mem (i.ck + i.row.w .K) (i.ce + i.row.w .E) → ∀ o < i.row.args.length,
      M'.arg i o = s.rd (i.row.args.getD o default).ty ((i.row.args.getD o default).at i.j) := by
    intro s' hpK hpE M' hag o ho
    have hlt := hok.reads _ (arg_mem ho)
    simp only [Inst.arg] at hlt
    rw [Inst.clock_eq_pick] at hlt
    simp only [Mem.arg, Inst.arg]
    rw [Mem.rd_agree' hag _ _ (pick_lt_add hlt), St.mem_rd_prefix hpK hpE _ _ hlt, St.rd_eq_mem]
  -- a writer: the step is a put of `v`, and every agreeing memory has `v` as its result
  have hwriter : ∀ (v : FE), Q.step s i = s.put i.row.ty v → i.row.writes = some i.row.ty →
      (i.row.ty = .K → IsK v) →
      (Q.step s i).kc.size = i.ck + i.row.w .K ∧ (Q.step s i).ec.size = i.ce + i.row.w .E ∧
      (∀ n < i.ck, (Q.step s i).kc.getD n 0 = s.kc.getD n 0) ∧
      (∀ n < i.ce, (Q.step s i).ec.getD n 0 = s.ec.getD n 0) ∧
      ∀ M' : Mem, M'.Agrees (Q.step s i).mem (i.ck + i.row.w .K) (i.ce + i.row.w .E) →
        M'.res i = v ∧ ∀ o < i.row.args.length,
          M'.arg i o = s.rd (i.row.args.getD o default).ty ((i.row.args.getD o default).at i.j) := by
    intro v hst hw hv
    rw [hst]
    obtain ⟨hs1, hs2⟩ := put_size s i.row.ty v
    obtain ⟨hp1, hp2⟩ := put_mem_lt s i.row.ty v
    rw [Row.w_of_writes hw, Row.w_of_writes hw]
    refine ⟨by rw [hs1, hk], by rw [hs2, he], fun n hn => hp1 n (hk ▸ hn),
      fun n hn => hp2 n (he ▸ hn), fun M' hag => ⟨?_, ?_⟩⟩
    · have htop := put_rd_top s i.row.ty v hv
      rw [hk, he] at htop
      rw [Mem.res, Inst.clock_eq_pick, ← htop]
      exact Mem.rd_agree' hag _ _ (pick_lt_ind _ _ _)
    · refine hread _ (fun n hn => hp1 n (hk ▸ hn)) (fun n hn => hp2 n (he ▸ hn)) M' ?_
      rw [Row.w_of_writes hw, Row.w_of_writes hw]; exact hag
  set R : Nat → FE := fun o => s.rd (i.row.args.getD o default).ty
    ((i.row.args.getD o default).at i.j) with hR
  rcases hop : i.row.op with _ | ⟨k, k'⟩ | _ | _ | _ | ⟨lo, m⟩ | ⟨f, hh⟩
  · simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq, List.length_map, Bool.or_eq_true] at ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwriter (R 0 * R 1 + R 2) (by simp only [step, hop, hR])
      (by simp only [Row.writes, hop])
      (fun hK => by
        have hall := ht.2.resolve_left (by simp only [hK, reduceCtorEq, not_false_eq_true])
        simp only [hR]
        rw [argTy_K hall (by omega), argTy_K hall (by omega), argTy_K hall (by omega)]
        exact isK_add (isK_mul (rd_isK _ _) (rd_isK _ _)) (rd_isK _ _))
    refine ⟨h1, h2, h3, h4, fun M' hag => ?_⟩
    obtain ⟨hr, ha⟩ := h5 M' hag
    simp only [RowDef, hop, hr, ha 0 (by omega), ha 1 (by omega), ha 2 (by omega)]
    rfl
  · simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq, List.length_map, Bool.or_eq_true] at ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwriter (R 0 + FE.ofK k * R 1 + FE.ofK k')
      (by simp only [step, hop, hR]) (by simp only [Row.writes, hop])
      (fun hK => by
        have hall := ht.2.resolve_left (by simp only [hK, reduceCtorEq, not_false_eq_true])
        simp only [hR]
        rw [argTy_K hall (by omega), argTy_K hall (by omega)]
        exact isK_add (isK_add (rd_isK _ _) (isK_mul (isK_ofK _) (rd_isK _ _))) (isK_ofK _))
    refine ⟨h1, h2, h3, h4, fun M' hag => ?_⟩
    obtain ⟨hr, ha⟩ := h5 M' hag
    simp only [RowDef, hop, hr, ha 0 (by omega), ha 1 (by omega)]
    rfl
  · have hw : ∀ σ, i.row.w σ = 0 := fun σ => by simp only [Row.w, Row.writes, hop, reduceCtorEq,
      ↓reduceIte]
    simp only [step, hop, hw, Nat.add_zero]
    refine ⟨hk, he, fun _ _ => by first | rfl | trivial, fun _ _ => by first | rfl | trivial,
      fun M' _ => ?_⟩
    simp only [RowDef, hop]
  · simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq] at ht
    have hl : i.row.args.length = 3 := by
      have := congrArg List.length ht.1; simpa using this
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwriter (R 0 + FE.y * R 1 + FE.y * FE.y * R 2)
      (by simp only [step, hop, hR]) (by simp only [Row.writes, hop])
      (fun hK => by simp only [ht.2, reduceCtorEq] at hK)
    refine ⟨h1, h2, h3, h4, fun M' hag => ?_⟩
    obtain ⟨hr, ha⟩ := h5 M' hag
    simp only [RowDef, hop, hr, ha 0 (by omega), ha 1 (by omega), ha 2 (by omega)]
    rfl
  · simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq, List.length_map, Bool.or_eq_true] at ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwriter (FE.ofK (Q.fixMat i.j) * R 0 + R 1)
      (by simp only [step, hop, hR]) (by simp only [Row.writes, hop])
      (fun hK => by
        have hall := ht.2.resolve_left (by simp only [hK, reduceCtorEq, not_false_eq_true])
        simp only [hR]
        rw [argTy_K hall (by omega), argTy_K hall (by omega)]
        exact isK_add (isK_mul (isK_ofK _) (rd_isK _ _)) (rd_isK _ _))
    refine ⟨h1, h2, h3, h4, fun M' hag => ?_⟩
    obtain ⟨hr, ha⟩ := h5 M' hag
    simp only [RowDef, hop, hr, ha 0 (by omega), ha 1 (by omega)]
    rfl
  · simp only [Row.typeOk, hop, beq_iff_eq] at ht
    have hl : i.row.args.length = 1 := by
      have := congrArg List.length ht; simpa using this
    have hinb' := hinb
    simp only [step, hop] at hinb'
    rcases hf : findExp (R 0).c₀ lo m with _ | e'
    · rw [hR] at hf; simp only at hf; rw [hf] at hinb'; simp only [Bool.false_eq_true] at hinb'
    obtain ⟨i', hi', rfl, hpow⟩ := findExp_some hf
    have hreg := hok.region lo m hop
    have hlt : lo + i' < i.clock i.row.ty := by omega
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwriter (s.rd i.row.ty (lo + i'))
      (by rw [hR] at hf; simp only at hf; simp only [step, hop, hf]) (by simp only [Row.writes, hop])
      (fun hK => by rw [hK]; exact rd_isK _ _)
    refine ⟨h1, h2, h3, h4, fun M' hag => ?_⟩
    obtain ⟨hr, ha⟩ := h5 M' hag
    simp only [RowDef, hop]
    refine ⟨lo + i', lt_of_lt_of_le hlt (hok.cells _), ?_, ?_⟩
    · rw [ha 0 (by omega), hpow]
    · rw [hr]
      rw [Inst.clock_eq_pick] at hlt
      rw [Mem.rd_agree' hag _ _ (pick_lt_add hlt), St.mem_rd_prefix h3 h4 _ _ hlt, St.rd_eq_mem]
  · simp only [Row.typeOk, hop, Bool.and_eq_true, beq_iff_eq, List.length_map] at ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwriter (FE.ofK ((f.val fun o => (R o).c₀).coord hh))
      (by simp only [step, hop, hR]) (by simp only [Row.writes, hop, ht.2])
      (fun _ => isK_ofK _)
    refine ⟨h1, h2, h3, h4, fun M' hag => ?_⟩
    obtain ⟨hr, ha⟩ := h5 M' hag
    simp only [RowDef, hop, hr]
    rw [f.val_congr (a := fun o => (M'.arg i o).c₀) (b := fun o => (R o).c₀)
      (fun o ho => by rw [ha o (by omega)])]

/-- The interpreter over a list of instances: every instance's relation holds in every memory that
agrees with the final state. -/
theorem fold_holds : ∀ (L : List Inst) (s : St) (k e : Nat), Chain k e L → s.kc.size = k →
    s.ec.size = e → (∀ i ∈ L, InstOk Q i) → (L.foldl Q.step s).inb = true →
    (L.foldl Q.step s).kc.size = k + instW .K L ∧ (L.foldl Q.step s).ec.size = e + instW .E L ∧
      (∀ n < k, (L.foldl Q.step s).kc.getD n 0 = s.kc.getD n 0) ∧
      (∀ n < e, (L.foldl Q.step s).ec.getD n 0 = s.ec.getD n 0) ∧
      ∀ M' : Mem, M'.Agrees (L.foldl Q.step s).mem (k + instW .K L) (e + instW .E L) →
        ∀ i ∈ L, Q.RowDef M' i
  | [], s, k, e, _, hk, he, _, _ => by
    simp only [List.foldl_nil, instW, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨hk, he, fun _ _ => trivial, fun _ _ => trivial, fun _ _ i hi => by simp only [List.not_mem_nil] at hi⟩
  | i :: L, s, k, e, ⟨hck, hce, hch⟩, hk, he, hL, hinb => by
    subst hck hce
    have hinb1 := Q.foldl_inb L _ hinb
    obtain ⟨s1, s2, s3, s4, s5⟩ := Q.step_holds s i hk he (hL i (by simp only [List.mem_cons, true_or])) hinb1
    obtain ⟨g1, g2, g3, g4, g5⟩ := fold_holds L (Q.step s i) _ _ hch s1 s2
      (fun j hj => hL j (by simp only [List.mem_cons, hj, or_true])) hinb
    simp only [List.foldl_cons, instW, List.map_cons, List.sum_cons] at g1 g2 g3 g4 g5 ⊢
    refine ⟨by rw [g1]; ring, by rw [g2]; ring, fun n hn => by rw [g3 n (by omega), s3 n hn],
      fun n hn => by rw [g4 n (by omega), s4 n hn], fun M' hag j hj => ?_⟩
    have hag' : M'.Agrees (L.foldl Q.step (Q.step s i)).mem
        (i.ck + i.row.w .K + instW .K L) (i.ce + i.row.w .E + instW .E L) := by
      simpa [instW, Nat.add_assoc] using hag
    rcases List.mem_cons.mp hj with rfl | hj
    · refine s5 M' ⟨fun n hn => ?_, fun n hn => ?_⟩
      · rw [hag'.1 n (by omega)]; exact g3 n hn
      · rw [hag'.2 n (by omega)]; exact g4 n hn
    · exact g5 M' (by simpa [instW] using hag') j hj

/-- **The interpreter's memory satisfies every row relation** and holds the inputs. -/
theorem interp_holds (hwf : Q.wf = true) (inK : Array FK) (inE : Array FE)
    (hsz : inK.size = Q.nInK ∧ inE.size = Q.nInE) (hinb : (Q.interp inK inE).inb = true) :
    Q.Holds (Q.interpMem inK inE) ∧ Q.Inputs (Q.interpMem inK inE) inK inE := by
  obtain ⟨hch, hK, hE⟩ := Q.chain_insts
  obtain ⟨g1, g2, g3, g4, g5⟩ := Q.fold_holds Q.insts ⟨inK, inE, true, true⟩ Q.nInK Q.nInE hch
    hsz.1 hsz.2 (fun i hi => Q.instOk_of_mem hwf hi) hinb
  exact ⟨fun i hi => g5 _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩ i hi,
    fun n hn => g3 n hn, fun n hn => g4 n hn⟩

end Program

end Lvm.Loop

end ScopeLvmLoopInterp

section ScopeLvmLoopPieces



-- (GOLF2: 10 declarations that `certified` does not use moved verbatim to `LvmQAsmHar47Off`, outside its import closure.)

-- ===== merged from `LvmLoopRows` (GOLF module merge: `LvmLoopRows.lean` is now a stub importing `LvmLoopPieces`) =====
section

/-!
# LoopIR tables: the constraint polynomials state the row relations

`Shape.Rel σ v` is a shape's operation as a relation between the values a table row holds: the
result and operand values assembled from their limb columns (`valOf`), and the fixed constants.
`constraints_sound`: on a well-typed shape, if every constraint polynomial vanishes at a row, the
relation holds (`constraints_complete`: and conversely, for the honest prover). The algebra is the
limb formula of the product in `FE = FK[y]/(y^3 + y + 1)` (`mul_c₀`, `mul_c₁`, `mul_c₂`, from
`LvmFieldE`'s Karatsuba product in characteristic 2).
-/

namespace Lvm.Loop

open FE Program

/-! ## Limbs -/

/-- Limb `l` of an `E` value (`c₂` from `l = 2` on). -/
def limb (x : FE) : Nat → FK
  | 0 => x.c₀
  | 1 => x.c₁
  | _ => x.c₂

theorem two_eq_zero_FK : (2 : FK) = 0 := CharTwo.two_eq_zero

theorem mul_c₀ (x y : FE) : (x * y).c₀ = x.c₀ * y.c₀ + x.c₁ * y.c₂ + x.c₂ * y.c₁ := by
  show (FE.mul x y).c₀ = _
  simp only [FE.mul]
  linear_combination (x.c₁ * y.c₁ + x.c₂ * y.c₂) * two_eq_zero_FK

theorem mul_c₁ (x y : FE) :
    (x * y).c₁ = x.c₀ * y.c₁ + x.c₁ * y.c₀ + x.c₁ * y.c₂ + x.c₂ * y.c₁ + x.c₂ * y.c₂ := by
  show (FE.mul x y).c₁ = _
  simp only [FE.mul]
  linear_combination (x.c₀ * y.c₀ + x.c₁ * y.c₁) * two_eq_zero_FK

theorem mul_c₂ (x y : FE) :
    (x * y).c₂ = x.c₀ * y.c₂ + x.c₁ * y.c₁ + x.c₂ * y.c₀ + x.c₂ * y.c₂ := by
  show (FE.mul x y).c₂ = _
  simp only [FE.mul]
  linear_combination (x.c₀ * y.c₀) * two_eq_zero_FK

@[simp] theorem add_c₀ (x y : FE) : (x + y).c₀ = x.c₀ + y.c₀ := rfl
@[simp] theorem add_c₁ (x y : FE) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp] theorem add_c₂ (x y : FE) : (x + y).c₂ = x.c₂ + y.c₂ := rfl

theorem FE.ext_limb {x y : FE} (h : ∀ l < 3, limb x l = limb y l) : x = y := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  cases x; cases y; simp only [limb] at h0 h1 h2; subst h0 h1 h2; rfl

theorem FK.eq_of_add_eq_zero {a b : FK} (h : a + b = 0) : a = b := by
  linear_combination h - b * two_eq_zero_FK

/-! ## Polynomial evaluation -/

theorem Poly2.ev_append (P R : Poly2) (v : Var → FK) : (P ++ R).ev v = P.ev v + R.ev v := by
  induction P with
  | nil => simp only [ev, List.nil_append, List.foldr_nil, zero_add]
  | cons m P ih =>
    simp only [List.cons_append, Poly2.ev, List.foldr_cons] at ih ⊢
    rw [ih]; ring

@[simp] theorem Poly2.ev_nil (v : Var → FK) : Poly2.ev [] v = 0 := rfl

@[simp] theorem Poly2.ev_var (u : Var) (v : Var → FK) : (Poly2.var u).ev v = v u := by
  simp only [ev, var, List.foldr_cons, List.map_cons, List.map_nil, prodK, mul_one, one_mul,
      List.foldr_nil, add_zero]

@[simp] theorem Poly2.ev_const (c : FK) (v : Var → FK) : (Poly2.const c).ev v = c := by
  simp only [ev, const, List.foldr_cons, List.map_nil, prodK, mul_one, List.foldr_nil, add_zero]

theorem valOf_limb_E (u : Nat → FK) {l : Nat} (hl : l < 3) : limb (valOf .E u) l = u l := by
  interval_cases l <;> rfl

theorem valOf_limb_K (u : Nat → FK) (l : Nat) : limb (valOf .K u) l = if l = 0 then u 0 else 0 := by
  rcases l with _ | _ | l <;> rfl

/-- Limb `l` of an operand column group is the value's limb. -/
theorem limbPoly_ev (τ : Ty) (u : Nat → Var) (v : Var → FK) {l : Nat} (hl : l < 3) :
    (limbPoly u τ.limbs l).ev v = limb (valOf τ (fun i => v (u i))) l := by
  cases τ
  · rw [valOf_limb_K]; simp only [limbPoly, Ty.limbs]
    by_cases h : l = 0
    · subst h; simp only [Order.lt_one_iff, ↓reduceIte, Poly2.ev_var]
    · simp only [show ¬l < 1 by omega, ↓reduceIte, Poly2.ev_nil, h]
  · simp only [limbPoly, Ty.limbs, hl, ↓reduceIte, Poly2.ev_var, valOf_limb_E _ hl]

theorem limbFix_ev (c : FCol) (τ : Ty) (u : Nat → Var) (v : Var → FK) {l : Nat} (hl : l < 3) :
    (limbFix c u τ.limbs l).ev v = v (.fix c) * limb (valOf τ (fun i => v (u i))) l := by
  cases τ
  · rw [valOf_limb_K]; simp only [limbFix, Ty.limbs]
    by_cases h : l = 0
    · subst h; simp only [Poly2.ev, Order.lt_one_iff, ↓reduceIte, List.foldr_cons, List.map_cons,
        List.map_nil, prodK, mul_one, one_mul, List.foldr_nil, add_zero]
    · simp only [show ¬l < 1 by omega, ↓reduceIte, Poly2.ev_nil, h, mul_zero]
  · simp only [Poly2.ev, limbFix, Ty.limbs, hl, ↓reduceIte, List.foldr_cons, List.map_cons,
      List.map_nil, prodK, mul_one, one_mul, List.foldr_nil, add_zero, valOf_limb_E _ hl]

theorem prodTerms_110 : prodTerms 1 1 0 = ([(0, 0)] : List (Nat × Nat)) := rfl
theorem prodTerms_111 : prodTerms 1 1 1 = ([] : List (Nat × Nat)) := rfl
theorem prodTerms_112 : prodTerms 1 1 2 = ([] : List (Nat × Nat)) := rfl
theorem prodTerms_310 : prodTerms 3 1 0 = ([(0, 0)] : List (Nat × Nat)) := rfl
theorem prodTerms_311 : prodTerms 3 1 1 = ([(1, 0)] : List (Nat × Nat)) := rfl
theorem prodTerms_312 : prodTerms 3 1 2 = ([(2, 0)] : List (Nat × Nat)) := rfl
theorem prodTerms_130 : prodTerms 1 3 0 = ([(0, 0)] : List (Nat × Nat)) := rfl
theorem prodTerms_131 : prodTerms 1 3 1 = ([(0, 1)] : List (Nat × Nat)) := rfl
theorem prodTerms_132 : prodTerms 1 3 2 = ([(0, 2)] : List (Nat × Nat)) := rfl
theorem prodTerms_330 : prodTerms 3 3 0 = ([(0, 0), (1, 2), (2, 1)] : List (Nat × Nat)) := rfl
theorem prodTerms_331 : prodTerms 3 3 1 = ([(0, 1), (1, 0), (1, 2), (2, 1), (2, 2)] : List (Nat × Nat)) := rfl
theorem prodTerms_332 : prodTerms 3 3 2 = ([(0, 2), (1, 1), (2, 0), (2, 2)] : List (Nat × Nat)) := rfl

/-- **The product limb formula**: limb `l` of `a·b` from the limb columns of `a` and `b`. -/
theorem prodPoly_ev (τa τb : Ty) (u w : Nat → Var) (v : Var → FK) {l : Nat} (hl : l < 3) :
    (prodPoly u w τa.limbs τb.limbs l).ev v =
      limb (valOf τa (fun i => v (u i)) * valOf τb (fun i => v (w i))) l := by
  cases τa <;> cases τb <;> interval_cases l <;>
    simp only [Poly2.ev, prodPoly, Ty.limbs, prodTerms_110, List.map_cons, List.map_nil, List.foldr_cons, prodK, mul_one, one_mul, List.foldr_nil, add_zero, limb, valOf, ofK, mul_c₀, mul_zero, prodTerms_111, mul_c₁, zero_mul, prodTerms_112, mul_c₂, prodTerms_130, prodTerms_131, prodTerms_132, prodTerms_310, prodTerms_311, zero_add, prodTerms_312, prodTerms_330, prodTerms_331, prodTerms_332] <;> ring

/-! ## The relation of a shape -/

namespace Shape

variable (σ : Shape)

/-- Operand `o`'s value at a row. -/
def argV (v : Var → FK) (o : Nat) : FE := valOf (σ.args.getD o .K) fun l => v (.arg o l)

/-- The result's value at a row. -/
def resV (v : Var → FK) : FE := valOf σ.ty fun l => v (.res l)

/-- **The relation a row of the shape states.** -/
def Rel (v : Var → FK) : Prop :=
  match σ.kind with
  | .muladd => σ.resV v = σ.argV v 0 * σ.argV v 1 + σ.argV v 2
  | .lin => σ.resV v = σ.argV v 0 + FE.ofK (v (.fix .k)) * σ.argV v 1 + FE.ofK (v (.fix .k'))
  | .assert0 => σ.argV v 1 * σ.argV v 0 = 0
  | .loadE => σ.resV v = σ.argV v 0 + FE.y * σ.argV v 1 + FE.y * FE.y * σ.argV v 2
  | .fixmul => σ.resV v = FE.ofK (v (.fix .F)) * σ.argV v 0 + σ.argV v 1
  | .readd => True
  | .e2mul h => σ.resV v = FE.ofK ((E2Fn.mul.val fun o => v (.arg o 0)).coord h)
  | .e2lin h =>
    -- the `k'` column holds `k_h` (`fvalBasic`), the only constant coordinate `h` reads: `k₀ = k₁ = k'` here
    σ.resV v = FE.ofK (((E2Fn.lin (v (.fix .k)) (v (.fix .k')) (v (.fix .k'))).val fun o => v (.arg o 0)).coord h)

/-- A well-typed shape: arities, and a `K` result only from `K` operands. -/
def TypeOk : Prop :=
  match σ.kind with
  | .muladd => σ.args.length = 3 ∧ (σ.ty = .E ∨ ∀ t ∈ σ.args, t = .K)
  | .lin => σ.args.length = 2 ∧ (σ.ty = .E ∨ ∀ t ∈ σ.args, t = .K)
  | .assert0 => σ.args.length = 2
  | .loadE => σ.args = [.K, .K, .K] ∧ σ.ty = .E
  | .fixmul => σ.args.length = 2 ∧ (σ.ty = .E ∨ ∀ t ∈ σ.args, t = .K)
  | .readd => σ.args = [.K]
  | .e2mul _ => σ.args.length = 6 ∧ (∀ t ∈ σ.args, t = .K) ∧ σ.ty = .K
  | .e2lin _ => σ.args.length = 4 ∧ (∀ t ∈ σ.args, t = .K) ∧ σ.ty = .K

end Shape

theorem argLimbs_eq (σ : Shape) (o : Nat) : σ.argLimbs o = (σ.args.getD o .K).limbs := rfl

theorem isK_valOf_K (u : Nat → FK) : IsK (valOf .K u) := rfl

theorem argV_isK {σ : Shape} (h : ∀ t ∈ σ.args, t = .K) (v : Var → FK) (o : Nat) :
    IsK (σ.argV v o) := by
  unfold Shape.argV
  by_cases ho : o < σ.args.length
  · rw [show σ.args.getD o .K = .K by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho, Option.getD_some]
      exact h _ (List.getElem_mem ho)]
    exact isK_valOf_K _
  · rw [List.getD_eq_default _ _ (by omega)]; exact isK_valOf_K _

theorem isK_limb_pos {x : FE} (h : IsK x) {l : Nat} (hl : 0 < l) : limb x l = 0 := by
  rw [← h]; rcases l with _ | _ | l
  · omega
  · rfl
  · rfl

/-- The result value is `rhs` when its limb columns are `rhs`'s (and `rhs` is a `K` value when the
result is a `K` cell). -/
theorem resV_eq (σ : Shape) (v : Var → FK) (rhs : FE)
    (h : ∀ l < σ.ty.limbs, v (.res l) = limb rhs l) (hK : σ.ty = .K → IsK rhs) :
    σ.resV v = rhs := by
  apply FE.ext_limb
  intro l hl
  unfold Shape.resV
  cases hσ : σ.ty
  · rw [valOf_limb_K]
    rw [hσ] at h
    by_cases h0 : l = 0
    · subst h0; simp only [if_true]; exact h 0 (by simp only [Ty.limbs, Order.lt_one_iff])
    · rw [if_neg h0, isK_limb_pos (hK hσ) (by omega)]
  · rw [valOf_limb_E _ hl]; rw [hσ] at h; exact h l (by simpa [Ty.limbs] using hl)

theorem mem_constraints_map {f : Nat → Poly2} {n : Nat} {v : Var → FK}
    (h : ∀ C ∈ (List.range n).map f, C.ev v = 0) : ∀ l < n, (f l).ev v = 0 :=
  fun l hl => h _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

theorem limbs_le (τ : Ty) : τ.limbs ≤ 3 := by cases τ <;> simp only [Ty.limbs, Nat.one_le_ofNat,
    Std.le_refl]

theorem limb_add (x y : FE) (l : Nat) : limb (x + y) l = limb x l + limb y l := by
  rcases l with _ | _ | l <;> rfl

theorem limb_ofK_mul (c : FK) (x : FE) (l : Nat) : limb (FE.ofK c * x) l = c * limb x l := by
  rcases l with _ | _ | l <;> simp only [limb, ofK, mul_c₀, zero_mul, add_zero, zero_add, mul_c₁,
      mul_c₂]

theorem limb_ofK (c : FK) (l : Nat) : limb (FE.ofK c) l = if l = 0 then c else 0 := by
  rcases l with _ | _ | l <;> rfl

theorem Shape.ev_limbArg (σ : Shape) (v : Var → FK) (o : Nat) {l : Nat} (hl : l < 3) :
    (limbPoly (Var.arg o) (σ.argLimbs o) l).ev v = limb (σ.argV v o) l := limbPoly_ev _ _ _ hl

theorem Shape.ev_fixArg (σ : Shape) (c : FCol) (v : Var → FK) (o : Nat) {l : Nat} (hl : l < 3) :
    (limbFix c (Var.arg o) (σ.argLimbs o) l).ev v = v (.fix c) * limb (σ.argV v o) l :=
  limbFix_ev _ _ _ _ hl

theorem Shape.ev_prodArg (σ : Shape) (v : Var → FK) {l : Nat} (hl : l < 3) :
    (prodPoly (Var.arg 0) (Var.arg 1) (σ.argLimbs 0) (σ.argLimbs 1) l).ev v =
      limb (σ.argV v 0 * σ.argV v 1) l := prodPoly_ev _ _ _ _ _ hl

theorem argV_K {σ : Shape} {o : Nat} (h : σ.args.getD o .K = .K) (v : Var → FK) :
    σ.argV v o = FE.ofK (v (.arg o 0)) := by
  unfold Shape.argV; rw [h]; rfl

/-- **The constraints state the relation.** -/
theorem constraints_sound (σ : Shape) (hσ : σ.TypeOk) (v : Var → FK)
    (h : ∀ C ∈ σ.constraints, C.ev v = 0) : σ.Rel v := by
  have h3 := limbs_le σ.ty
  rcases hk : σ.kind with _ | _ | _ | _ | _ | _ | hh | hh
  · simp only [Shape.constraints, hk] at h
    simp only [Shape.TypeOk, hk] at hσ
    have hl := mem_constraints_map h
    simp only [Shape.Rel, hk]
    refine resV_eq σ v _ (fun l hlt => ?_) (fun hK => isK_add (isK_mul (argV_isK
      (hσ.2.resolve_left (by simp only [hK, reduceCtorEq, not_false_eq_true])) _ _) (argV_isK (hσ.2.resolve_left (by simp only [hK, reduceCtorEq, not_false_eq_true])) _ _))
      (argV_isK (hσ.2.resolve_left (by simp only [hK, reduceCtorEq, not_false_eq_true])) _ _))
    have hl3 : l < 3 := by omega
    have e := hl l hlt
    rw [Poly2.ev_append, Poly2.ev_append, Poly2.ev_var, σ.ev_prodArg v hl3, σ.ev_limbArg v 2 hl3] at e
    rw [limb_add]
    apply FK.eq_of_add_eq_zero; linear_combination e
  · simp only [Shape.constraints, hk] at h
    simp only [Shape.TypeOk, hk] at hσ
    have hl := mem_constraints_map h
    simp only [Shape.Rel, hk]
    refine resV_eq σ v _ (fun l hlt => ?_) (fun hK => isK_add (isK_add (argV_isK
      (hσ.2.resolve_left (by simp only [hK, reduceCtorEq, not_false_eq_true])) _ _) (isK_mul (isK_ofK _)
      (argV_isK (hσ.2.resolve_left (by simp only [hK, reduceCtorEq, not_false_eq_true])) _ _))) (isK_ofK _))
    have hl3 : l < 3 := by omega
    have e := hl l hlt
    rw [Poly2.ev_append, Poly2.ev_append, Poly2.ev_append, Poly2.ev_var, σ.ev_limbArg v 0 hl3,
      σ.ev_fixArg .k v 1 hl3] at e
    rw [limb_add, limb_add, limb_ofK_mul, limb_ofK]
    apply FK.eq_of_add_eq_zero
    by_cases h0 : l = 0
    · simp only [h0, if_true, Poly2.ev_var] at e ⊢; linear_combination e
    · simp only [h0, if_false, Poly2.ev_nil] at e ⊢; linear_combination e
  · simp only [Shape.constraints, hk] at h
    simp only [Shape.TypeOk, hk] at hσ
    simp only [Shape.Rel, hk]
    rw [mul_comm]
    apply FE.ext_limb
    intro l hl3
    have hl := mem_constraints_map h
    by_cases hb : σ.argLimbs 0 = 1 ∧ σ.argLimbs 1 = 1
    · have hK : ∀ t : Ty, t.limbs = 1 → t = .K := fun t ht => by
        cases t
        · rfl
        · exact absurd ht (by decide)
      have hK0 : (σ.args.getD 0 .K) = .K := hK _ hb.1
      have hK1 : (σ.args.getD 1 .K) = .K := hK _ hb.2
      have hisK : IsK (σ.argV v 0 * σ.argV v 1) := isK_mul (by rw [argV_K hK0]; rfl)
        (by rw [argV_K hK1]; rfl)
      rcases l with _ | l
      · have e := hl 0 (by simp only [hb, and_self, ↓reduceIte, Order.lt_one_iff])
        rw [σ.ev_prodArg v (by omega)] at e
        exact e
      · rw [isK_limb_pos hisK (by omega)]; rcases l with _ | _ <;> rfl
    · have e := hl l (by simp only [hb, ↓reduceIte, hl3])
      rw [σ.ev_prodArg v hl3] at e
      exact e.trans (by interval_cases l <;> rfl)
  · simp only [Shape.constraints, hk] at h
    simp only [Shape.TypeOk, hk] at hσ
    have hl := mem_constraints_map h
    simp only [Shape.Rel, hk]
    refine resV_eq σ v _ (fun l hlt => ?_) (fun hK => by simp only [hσ.2, reduceCtorEq] at hK)
    rw [hσ.2] at hlt
    have hl3 : l < 3 := by simpa [Ty.limbs] using hlt
    have e := hl l hl3
    rw [Poly2.ev_append, Poly2.ev_var, Poly2.ev_var] at e
    rw [FK.eq_of_add_eq_zero e]
    have hg : ∀ o < 3, σ.args.getD o .K = .K := fun o ho => by
      rw [hσ.1]; interval_cases o <;> rfl
    rw [argV_K (hg 0 (by omega)), argV_K (hg 1 (by omega)), argV_K (hg 2 (by omega))]
    interval_cases l <;> simp only [limb, ofK, y, add_c₀, mul_c₀, zero_mul, mul_zero, add_zero,
        mul_one, mul_c₁, mul_c₂, zero_add, add_c₁, one_mul, add_c₂]
  · simp only [Shape.constraints, hk] at h
    simp only [Shape.TypeOk, hk] at hσ
    have hl := mem_constraints_map h
    simp only [Shape.Rel, hk]
    refine resV_eq σ v _ (fun l hlt => ?_) (fun hK => isK_add (isK_mul (isK_ofK _)
      (argV_isK (hσ.2.resolve_left (by simp only [hK, reduceCtorEq, not_false_eq_true])) _ _))
      (argV_isK (hσ.2.resolve_left (by simp only [hK, reduceCtorEq, not_false_eq_true])) _ _))
    have hl3 : l < 3 := by omega
    have e := hl l hlt
    rw [Poly2.ev_append, Poly2.ev_append, Poly2.ev_var, σ.ev_fixArg .F v 0 hl3,
      σ.ev_limbArg v 1 hl3] at e
    rw [limb_add, limb_ofK_mul]
    apply FK.eq_of_add_eq_zero; linear_combination e
  · simp only [Shape.Rel, hk]
  · simp only [Shape.TypeOk, hk] at hσ
    simp only [Shape.constraints, hk] at h
    simp only [Shape.Rel, hk, Shape.resV, hσ.2.2, valOf]
    congr 1
    cases hh
    · have e := h _ (List.mem_singleton_self _)
      simp only [Poly2.ev_append, Poly2.ev_var] at e
      simp only [Poly2.ev, prodK, List.map, List.foldr] at e
      simp only [E2Fn.val, E2Fn.opd, FE2.mul_def, FE2.add_def, FE2.coord_false]
      apply FK.eq_of_add_eq_zero; linear_combination e
    · have e := h _ (List.mem_singleton_self _)
      simp only [Poly2.ev_append, Poly2.ev_var] at e
      simp only [Poly2.ev, prodK, List.map, List.foldr] at e
      simp only [E2Fn.val, E2Fn.opd, FE2.mul_def, FE2.add_def, FE2.coord_true]
      apply FK.eq_of_add_eq_zero; linear_combination e
  · simp only [Shape.TypeOk, hk] at hσ
    simp only [Shape.constraints, hk] at h
    simp only [Shape.Rel, hk, Shape.resV, hσ.2.2, valOf]
    congr 1
    have e := h _ (List.mem_singleton_self _)
    simp only [Poly2.ev_append, Poly2.ev_var] at e
    simp only [Poly2.ev, prodK, List.map, List.foldr] at e
    cases hh <;>
    · simp only [E2Fn.val, E2Fn.opd, FE2.mul_def, FE2.add_def, FE2.ofK, FE2.coord_false, FE2.coord_true,
        if_true, if_false, Bool.false_eq_true] at e ⊢
      apply FK.eq_of_add_eq_zero; linear_combination e

end Lvm.Loop
end
-- ===== end of `LvmLoopRows` =====

/-!
# Pieces partition the instances

A block's template rows are cut by shape (`Block.shapes`, `Block.rowsOf`) and each shape's rows by
the binary decomposition of their count (`binParts`, `chunks`): every template row lies in exactly
one piece, at one position, and a piece has `2^a` rows. So the piece rows `(n, p, x)` of the program
(`Program.prows`) and its instances are in bijection by `Program.pinst`:

* `prow_inst`: a piece row is an instance of the program, of the piece's shape;
* `inst_prow`: every instance is a piece row (`pinst p x`);
* `prow_inj`: two piece rows with one instance are one piece row.

Proof-help for `LvmLoopSound` (one seed per cell, and every row relation from a table row).
-/

namespace Lvm.Loop

/-! ## Binary decomposition and chunks -/

theorem bitsUp_sum : ∀ (f k n : Nat), n < 2 ^ f → ((bitsUp f k n).map (2 ^ ·)).sum = 2 ^ k * n
  | 0, k, n, h => by simp only [pow_zero, Order.lt_one_iff] at h; subst h; simp only [bitsUp, List.map_nil, List.sum_nil, mul_zero]
  | f + 1, k, n, h => by
    have ih := bitsUp_sum f (k + 1) (n / 2) (by rw [Nat.pow_succ] at h; omega)
    simp only [bitsUp, List.map_append, List.sum_append, ih]
    split
    · have hn : n = 2 * (n / 2) + 1 := by (clear h ih; omega)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      conv_rhs => rw [hn]
      ring
    · have hn : n = 2 * (n / 2) := by (clear h ih; omega)
      simp only [List.map_nil, List.sum_nil, Nat.zero_add]
      conv_rhs => rw [hn]
      ring

theorem binParts_sum (n : Nat) : ((binParts n).map (2 ^ ·)).sum = n := by
  have h : n < 2 ^ (n + 1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [binParts, List.map_reverse, List.sum_reverse, bitsUp_sum _ _ _ h]; simp only [pow_zero,
      one_mul]

theorem chunks_spec : ∀ (as l : List Nat), (as.map (2 ^ ·)).sum = l.length →
    (chunks as l).flatMap (·.2) = l ∧ ∀ c ∈ chunks as l, c.2.length = 2 ^ c.1
  | [], l, h => by simp only [List.map_nil, List.sum_nil] at h; simp only [chunks, List.flatMap_nil, List.eq_nil_of_length_eq_zero h.symm, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_self]
  | a :: as, l, h => by
    simp only [List.map_cons, List.sum_cons] at h
    obtain ⟨ih1, ih2⟩ := chunks_spec as (l.drop (2 ^ a)) (by simp only [List.length_drop]; omega)
    refine ⟨by simp only [chunks, List.flatMap_cons, ih1, List.take_append_drop], fun c hc => ?_⟩
    simp only [chunks, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp only [List.length_take, inf_eq_left]; (clear * - h; omega)
    · exact ih2 c hc

/-! ## Distinct shapes -/

/-! ## The pieces of a block -/

namespace Block

variable (B : Block)

theorem mem_pieces {b : Nat} {p : Piece} (hp : p ∈ B.pieces b) :
    p.blk = b ∧ p.ts.length = 2 ^ p.a ∧
      ∀ t ∈ p.ts, t < B.tpl.length ∧ (B.tpl.getD t default).shape = p.shape := by
  simp only [pieces, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨σ, -, ⟨a, ts⟩, hc, rfl⟩ := hp
  refine ⟨rfl, (chunks_spec _ _ (binParts_sum _)).2 _ hc, fun t ht => ?_⟩
  have : t ∈ B.rowsOf σ := by
    rw [← (chunks_spec (binParts (B.rowsOf σ).length) (B.rowsOf σ) (binParts_sum _)).1,
      List.mem_flatMap]
    exact ⟨_, hc, ht⟩
  simp only [rowsOf, List.mem_filter, List.mem_range, decide_eq_true_eq] at this
  exact this

end Block

/-! ## The pieces of a program -/

namespace Program

variable (Q : Program)

theorem mem_pieces {p : Piece} (hp : p ∈ Q.pieces) :
    p.blk < Q.blocks.length ∧ p.ts.length = 2 ^ p.a ∧
      ∀ t ∈ p.ts, t < (Q.blk p.blk).tpl.length ∧ ((Q.blk p.blk).tpl.getD t default).shape = p.shape := by
  simp only [pieces, List.mem_flatMap, List.mem_range] at hp
  obtain ⟨b, hb, hp⟩ := hp
  obtain ⟨h1, h2, h3⟩ := (Q.blk b).mem_pieces hp
  subst h1
  exact ⟨hb, h2, h3⟩

theorem mem_ipieces {n : Nat} {p : Piece} : (n, p) ∈ Q.ipieces ↔ Q.pieces[n]? = some p := by
  simp only [ipieces, List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p', n'⟩, h, rfl, rfl⟩; exact h
  · intro h; exact ⟨(p, n), h, rfl, rfl⟩

theorem mem_prows {n x : Nat} {p : Piece} :
    (n, p, x) ∈ Q.prows ↔ Q.pieces[n]? = some p ∧ x < 2 ^ Q.height p := by
  simp only [prows, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨n', p'⟩, hm, x', hx, rfl, rfl, rfl⟩
    exact ⟨(Q.mem_ipieces).mp hm, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨(n, p), (Q.mem_ipieces).mpr h, x, hx, rfl, rfl, rfl⟩

theorem height_eq (p : Piece) : 2 ^ Q.height p = 2 ^ p.a * (Q.blk p.blk).size := by
  simp only [height, pow_add, Block.size]

/-- **A piece row is an instance of the program, of the piece's shape.** -/
theorem prow_inst {n x : Nat} {p : Piece} (h : (n, p, x) ∈ Q.prows) :
    Q.pinst p x ∈ Q.insts ∧ (Q.pinst p x).row.shape = p.shape := by
  obtain ⟨hn, hx⟩ := (Q.mem_prows).mp h
  have hp : p ∈ Q.pieces := List.mem_of_getElem? hn
  obtain ⟨hb, hlen, hts⟩ := Q.mem_pieces hp
  have hsz : 0 < (Q.blk p.blk).size := Nat.two_pow_pos _
  rw [Q.height_eq] at hx
  have hi : x / (Q.blk p.blk).size < p.ts.length := by
    rw [hlen, Nat.div_lt_iff_lt_mul hsz]; exact hx
  have hmem : p.ts.getD (x / (Q.blk p.blk).size) 0 ∈ p.ts := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  obtain ⟨ht, hsh⟩ := hts _ hmem
  refine ⟨(Q.mem_insts _).mpr ⟨p.blk, hb, _, Nat.mod_lt _ hsz, _, ht, rfl⟩, ?_⟩
  simpa [pinst, inst] using hsh

end Program

end Lvm.Loop

end ScopeLvmLoopPieces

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
@[simp] theorem Cell.val_E (M : Mem) (n : Nat) : (ec n).val M = M.e n := rfl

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

theorem segsW_cons (τ : Ty) (s : Seg) (δ : List Seg) : segsW τ (s :: δ) = s.w τ + segsW τ δ := by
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

/-- **The interpreter on a gadget's program**: with the program check, `inb` and `GInj`, its
memory holds every segment, and `ok` is "every assertion holds in it". -/
theorem interp_segs (Q : Program) (hwf : Q.wf = true) (inK : Array FK) (inE : Array FE)
    (hsz : inK.size = Q.nInK ∧ inE.size = Q.nInE) (hinj : GInj (max (Q.cells .K) (Q.cells .E)))
    (hinb : (Q.interp inK inE).inb = true) :
    BlocksHold (ctxOf Q) (Q.interpMem inK inE) ⟨Q.nInK, Q.nInE⟩ Q.blocks ∧
      ((Q.interp inK inE).ok = true ↔ BlocksAssert (Q.interpMem inK inE) ⟨Q.nInK, Q.nInE⟩ Q.blocks) ∧
      Q.Inputs (Q.interpMem inK inE) inK inE := by
  obtain ⟨hH, hI⟩ := Q.interp_holds hwf inK inE hsz hinb
  obtain ⟨-, hok⟩ := Q.interp_unique hwf inK inE hsz _ hI hH hinj hinb
  exact ⟨(holds_iff Q _).mp hH, by rw [hok, asserts_iff], hI⟩

theorem toProgram_interp {α : Type} (nK nE : Nat) (m : BM α)
    (hwf : (toProgram nK nE m).wf = true) (inK : Array FK) (inE : Array FE)
    (hsz : inK.size = nK ∧ inE.size = nE)
    (hinj : GInj (max ((toProgram nK nE m).cells .K) ((toProgram nK nE m).cells .E)))
    (hinb : ((toProgram nK nE m).interp inK inE).inb = true) :
    SegsHold (ctxOf (toProgram nK nE m)) ((toProgram nK nE m).interpMem inK inE) ⟨nK, nE⟩
        (m ⟨nK, nE⟩).2 ∧
      (((toProgram nK nE m).interp inK inE).ok = true ↔
        SegsAssert ((toProgram nK nE m).interpMem inK inE) ⟨nK, nE⟩ (m ⟨nK, nE⟩).2) ∧
      (toProgram nK nE m).Inputs ((toProgram nK nE m).interpMem inK inE) inK inE := by
  obtain ⟨h1, h2, h3⟩ := interp_segs _ hwf inK inE hsz hinj hinb
  exact ⟨group_hold _ _ _ _ |>.mp h1, by rw [h2]; exact group_assert _ _ _, h3⟩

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

/-- The sources of memory `τ`'s writers. -/
def src : Ty → List CSrc
  | .K => B.srcK
  | .E => B.srcE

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

/-- **`lay.word τ n m`**: the word of limb `m` of cell `n` of memory `τ` (`K` cells have one limb). -/
def word : Ty → ℕ → ℕ → ℕ
  | .K, n, _ => lay.wordK n
  | .E, n, m => lay.wordE n m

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

instance (Q : Program) : Decidable (lay.Ok Q) := inferInstanceAs (Decidable (lay.okB Q = true))

end Lay

end Lvm.Typed

end ScopeLvmTypedLayout

section ScopeLvmLoopSound


-- (GOLF2: 22 declarations that `certified` does not use moved verbatim to `LvmQAsmHar47Off`, outside its import closure.)

/-!
# `loopir_sound`: tables that hold are the interpreter's run

**`loopir_sound`** (generic over every program): if the program check passes, every constraint of
every piece vanishes on every row, every read's key `(sep, addr, value)` is a seed's key (the
conclusion of leanVM's lookup argument from a balanced bus), `g`-powers are injective below the cell
counts, and the interpreter's `readd`s found their cells, then every committed result and operand
value of every piece row is the interpreter's cell (`WitnessOf W (interpMem …)`) and every gated
assertion holds (`interp.ok = true`).

The proof: the seeds define a memory `seedMem` (the inputs, then each cell's unique writer row's
committed result); the bus makes every read the seed memory's cell at the read's address
(`read_ok`, `readd_ok`); the constraints then give every instance's relation on that memory
(`holds_seedMem`), and `interp_unique` identifies it with the interpreter's.
-/

namespace Lvm.Loop

open FE Program

namespace Program

variable (Q : Program)

/-! ## Writers -/

theorem writer_row {npx : Nat × Piece × Nat}
    (h : npx ∈ Q.prows) (hw : npx.2.1.shape.writes = true) :
    (Q.pinst npx.2.1 npx.2.2).row.writes = some npx.2.1.shape.ty ∧
      (Q.pinst npx.2.1 npx.2.2).row.ty = npx.2.1.shape.ty := by
  obtain ⟨-, hsh⟩ := Q.prow_inst (n := npx.1) (x := npx.2.2) (p := npx.2.1) h
  rw [← hsh] at hw ⊢
  simp only [Shape.writes, Row.shape, bne_iff_ne, ne_eq] at hw
  have hop : (Q.pinst npx.2.1 npx.2.2).row.op ≠ .assert0 := fun h' => hw (by rw [h']; rfl)
  simp only [Row.shape, hw, if_false, Row.writes]
  first | exact ⟨trivial, trivial⟩ | (split <;> simp_all)

/-! ## The bus makes every read the seed memory's cell -/

/-! ## Every row relation holds on the seed memory -/

/-! ## The theorem -/

end Program

end Lvm.Loop

end ScopeLvmLoopSound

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

theorem maxExcess_nil (s : List Nat) (w : Nat) : maxExcess s [] w = 0 := by cases s <;> rfl

/-- On a block without dimensions the row check does not read the writes per iteration. -/
theorem rowOkC_nil (cl : Ty → Nat) (tw tw' : Ty → Nat) (r : Row) :
    rowOkC cl [] tw r = rowOkC cl [] tw' r := by
  simp only [rowOkC, maxExcess_nil]

theorem glueOk_iff : ∀ (p : Ptr) (rs : List Row),
    blockOkAt p ⟨[], rs⟩ = true ↔ segsOk p (rs.map .row) = true
  | p, [] => by simp [blockOkAt, segsOk]
  | p, r :: rs => by
    have ih := glueOk_iff (p.adv [.row r]) rs
    simp only [List.map_cons, segsOk, Bool.and_eq_true, ← ih, blockOkAt, List.all_eq_true,
      List.mem_range, List.length_cons]
    have hcl : ∀ t, (fun τ => p.at τ + Block.rank ⟨[], r :: rs⟩ τ (t + 1)) =
        fun τ => (p.adv [.row r]).at τ + Block.rank ⟨[], rs⟩ τ t := by
      intro t; funext τ
      rw [rank_glue_succ]
      cases τ <;> simp [Ptr.at, Ptr.adv, segsW_eq_sum, Seg.w] <;> omega
    have hcl0 : (fun τ => p.at τ + Block.rank ⟨[], r :: rs⟩ τ 0) = p.at := by
      funext τ; simp [Block.rank]
    constructor
    · intro h
      refine ⟨?_, fun t ht => ?_⟩
      · have := h 0 (by omega)
        rwa [hcl0, rowOkC_nil _ _ (fun _ => 0)] at this
      · have := h (t + 1) (by omega)
        rw [hcl t, rowOkC_nil _ _ (Block.tw ⟨[], rs⟩)] at this
        exact this
    · rintro ⟨h0, h⟩ t ht
      rcases t with _ | t
      · rw [hcl0, rowOkC_nil _ _ (fun _ => 0)]; exact h0
      · rw [hcl t, rowOkC_nil _ _ (Block.tw ⟨[], rs⟩)]
        exact h t (by simpa using ht)

theorem blocksOk_glueB (p : Ptr) (rs : List Row) (bs : List Block) :
    BlocksOk p (glueB rs bs) ↔ segsOk p (rs.map .row) = true ∧ BlocksOk (p.adv (rs.map .row)) bs := by
  unfold glueB
  rcases rs with _ | ⟨r, rs⟩
  · simp [segsOk]
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, BlocksOk, glueOk_iff, advBs_glue]

theorem segsOk_append : ∀ (p : Ptr) (δ₁ δ₂ : List Seg),
    segsOk p (δ₁ ++ δ₂) = true ↔ segsOk p δ₁ = true ∧ segsOk (p.adv δ₁) δ₂ = true
  | p, [], δ₂ => by simp [segsOk]
  | p, .row r :: δ₁, δ₂ => by
    simp only [List.cons_append, segsOk, Bool.and_eq_true]
    rw [segsOk_append _ δ₁ δ₂, ← Ptr.adv_cons, and_assoc]
  | p, .blk B :: δ₁, δ₂ => by
    simp only [List.cons_append, segsOk, Bool.and_eq_true]
    rw [segsOk_append _ δ₁ δ₂, ← Ptr.adv_cons, and_assoc]

theorem groupAux_ok : ∀ (p : Ptr) (δ : List Seg),
    segsOk p δ = true ↔ segsOk p ((groupAux δ).1.map .row) = true ∧
      BlocksOk (p.adv ((groupAux δ).1.map .row)) (groupAux δ).2
  | p, [] => by simp [segsOk, BlocksOk, groupAux]
  | p, .row r :: δ => by
    rw [groupAux_row]
    split
    · simp only [segsOk, List.map_cons, List.map_nil, Bool.and_eq_true, Bool.and_true]
      rw [groupAux_ok _ δ, blocksOk_glueB]
    · simp only [segsOk, List.map_cons, Bool.and_eq_true]
      rw [groupAux_ok _ δ, Ptr.adv_cons p (.row r) ((groupAux δ).1.map .row), and_assoc]
  | p, .blk B :: δ => by
    rw [groupAux_blk]
    simp only [segsOk, List.map_nil, Ptr.adv_nil, BlocksOk, Bool.and_eq_true, true_and]
    rw [groupAux_ok _ δ, blocksOk_glueB, advBs_blk]

/-- **The one-pass check implies the program check** of the gadget's program. -/
theorem toProgram_wf {α : Type} (nK nE : Nat) (m : BM α)
    (h : segsOk ⟨nK, nE⟩ (m ⟨nK, nE⟩).2 = true) : (toProgram nK nE m).wf = true := by
  apply wf_of_blocksOk
  show BlocksOk ⟨nK, nE⟩ (group (m ⟨nK, nE⟩).2)
  rw [group_eq, blocksOk_glueB]
  exact (groupAux_ok _ _).mp h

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

/-- An entry's index on `Φ_Q`'s cube: `o` the low 2 bits, then `x`, then `y`. -/
def Ent.idx (e : Ent) : ℕ := e.o + 4 * (e.x + 2 ^ xVars * e.y)

/-! ## Operand classes (B1-P1P2 §2) -/

/-- An affine word map of the iteration: `y0 + Σ_i bit_i(jf)·coef_i`. -/
structure Aff where
  /-- The word at iteration `0`. -/
  y0 : ℕ
  /-- Per iteration bit, its coefficient. -/
  coef : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The word at iteration `jf`. -/
def Aff.at (a : Aff) (jf : ℕ) : ℕ :=
  a.y0 + ((List.range a.coef.length).map fun i ↦ if jf.testBit i then a.coef.getD i 0 else 0).sum

/-- **K1**: the coefficients are distinct powers of two (or `0`, a broadcast bit) and do not carry into `y0`:
a bit injection, whose extension is a product of one-bit factors. Otherwise **K3**, a record read
`b + R·j_out + o` (the carry automaton, B-DES §1.4). -/
def Aff.isK1 (a : Aff) : Bool :=
  (a.coef.foldl (fun (acc : Option ℕ) c ↦ acc.bind fun u ↦
    if c = 0 then some u else if c &&& (c - 1) = 0 ∧ u &&& c = 0 then some (u ||| c) else none) (some a.y0)).isSome

/-- **An operand's class**: its word at iteration `jf` (limb by limb: one term per word of the row's entries). -/
inductive OpClass where
  /-- K1 or K3 (`Aff.isK1`). -/
  | aff (a : Aff)
  /-- **K2**, the shift on the iteration field `[p, p + n)` (the flat `prev`, or the last loop dimension: a
  sumcheck's previous round): at field value `v ≥ 1` the map `sh` at the iteration with the field `v − 1`; at
  `v = 0` the map `ini` (the init cell, or the previous loop's last row). -/
  | shift (p n : ℕ) (sh ini : Aff)
  /-- **A sub-cube split** of a piecewise-affine target (QLT's static `readd`, a Keccak lane rotation): each part
  fixes some iteration bits `(bit, value)`; the first matching part's map. -/
  | split (parts : List (List (ℕ × Bool) × Aff))
  /-- **Points**: the words per iteration, enumerated (glue rows, loops of ≤ 16 iterations). -/
  | point (ys : List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- The word of a class at iteration `jf`. -/
def OpClass.at : OpClass → ℕ → ℕ
  | .aff a, jf => a.at jf
  | .shift p n sh ini, jf =>
    if (jf / 2 ^ p) % 2 ^ n = 0 then ini.at jf else sh.at (jf - 2 ^ p)
  | .split parts, jf =>
    match parts.find? (fun q ↦ q.1.all fun bv ↦ jf.testBit bv.1 == bv.2) with
    | some q => q.2.at jf
    | none => 0
  | .point ys, jf => ys.getD jf 0

/-- Where a term lives: template row `t` of block `b`, or row `r` of auxiliary block `k`. -/
inductive TSrc where
  /-- A template row. -/
  | row (b t : ℕ)
  /-- An auxiliary row. -/
  | aux (k r : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- **A term of the matrices**: entry `idx` of its row's entries at every iteration `jf < 2^l`: matrix `o`,
weight `w` (or `wv[jf]`), slot `x0 + jf`, word `cls.at jf`. -/
structure CTerm where
  /-- Its row. -/
  src : TSrc
  /-- Its position in the row's entries. -/
  idx : ℕ
  /-- `log₂` of the row's iterations. -/
  l : ℕ
  /-- The matrix. -/
  o : ℕ
  /-- The weight. -/
  w : FE
  /-- The slot at iteration `0`. -/
  x0 : ℕ
  /-- The word's class. -/
  cls : OpClass
  /-- Per-iteration weights, when they vary (a constant cell's value: QLT in `Φ_Q`); `[]`: the weight `w`. -/
  wv : List FE := []
  deriving DecidableEq, Inhabited

/-- A term's weight at iteration `jf`. -/
def CTerm.wAt (c : CTerm) (jf : ℕ) : FE := if c.wv.isEmpty then c.w else c.wv.getD jf 0

/-- A term's entry at iteration `jf`. -/
def CTerm.at (c : CTerm) (jf : ℕ) : Ent := ⟨c.o, c.x0 + jf, c.cls.at jf, c.wAt jf⟩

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

/-! ## Basic rules -/

theorem mle_lin : ∀ (r : List FE) (a b : FE) (u w : Nat → FE),
    mle r (fun x => a * u x + b * w x) = a * mle r u + b * mle r w
  | [], _, _, _, _ => rfl
  | r :: rs, a, b, u, w => by
    simp only [mle, mle_lin rs]; ring

theorem mle_smul (r : List FE) (a : FE) (u : Nat → FE) : mle r (fun x => a * u x) = a * mle r u := by
  have := mle_lin r a 0 u u
  simp only [zero_mul, add_zero] at this
  exact this

theorem mle_const : ∀ (r : List FE) (c : FE), mle r (fun _ => c) = c
  | [], _ => rfl
  | r :: rs, c => by simp only [mle, mle_const rs]; ring

theorem mle_congr : ∀ (r : List FE) {u w : Nat → FE}, (∀ x < 2 ^ r.length, u x = w x) →
    mle r u = mle r w
  | [], _, _, h => h 0 (by simp)
  | r :: rs, u, w, h => by
    simp only [mle]
    rw [mle_congr rs (u := fun x => u (2 * x)) (w := fun x => w (2 * x))
        (fun x hx => h _ (by simp [pow_succ] at hx ⊢; omega)),
      mle_congr rs (u := fun x => u (2 * x + 1)) (w := fun x => w (2 * x + 1))
        (fun x hx => h _ (by simp [pow_succ] at hx ⊢; omega))]

/-- **The tensor rule.** -/
theorem mle_split : ∀ (r₁ r₂ : List FE) (f : Nat → FE),
    mle (r₁ ++ r₂) f = mle r₂ (fun y => mle r₁ (fun x => f (x + 2 ^ r₁.length * y)))
  | [], r₂, f => by simp [mle]
  | r :: r₁, r₂, f => by
    simp only [List.cons_append, mle, mle_split r₁ r₂, List.length_cons]
    rw [← mle_lin]
    congr 1; funext y
    congr 2 <;> (congr 1; funext x; congr 1; ring)

/-! ## Power and box columns -/

theorem ofK_mul' (a b : FK) : FE.ofK (a * b) = FE.ofK a * FE.ofK b := map_mul Lvm.FE.ofKRingHom a b

theorem mle_pow : ∀ (r : List FE) (c : FK), mle r (fun x => FE.ofK (c ^ x)) = powEval r c
  | [], _ => by simp [mle, powEval]; rfl
  | r :: rs, c => by
    simp only [mle, powEval]
    have h1 : (fun x => FE.ofK (c ^ (2 * x))) = fun x => FE.ofK ((c * c) ^ x) := by
      funext x; rw [pow_mul, sq]
    have h2 : (fun x => FE.ofK (c ^ (2 * x + 1))) = fun x => FE.ofK c * FE.ofK ((c * c) ^ x) := by
      funext x; rw [← ofK_mul', pow_succ, pow_mul, sq, mul_comm]
    rw [h1, h2, mle_smul, mle_pow rs]
    ring

/-- **The box rule**: the column `j ↦ g^{dot s (unflat D j)}` has extension `boxEval D s`. -/
theorem mle_box : ∀ (D s : List Nat) (r : List FE), r.length = D.sum →
    mle r (fun jf => FE.ofK (FK.x ^ dot s (unflat D jf))) = boxEval D s r
  | [], s, r, h => by
    have : r = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    cases s <;> simp [mle, unflat, dot, boxEval] <;> rfl
  | d :: ds, [], r, _ => by
    simp only [dot, boxEval]
    rw [show (fun _ : Nat => FE.ofK (FK.x ^ 0)) = fun _ => (1 : FE) by funext; simp; rfl]
    exact mle_const r 1
  | d :: ds, s :: ss, r, h => by
    simp only [List.sum_cons] at h
    have ht : (r.take d).length = d := by simp; omega
    have hd : (r.drop d).length = ds.sum := by simp; omega
    conv_lhs => rw [← List.take_append_drop d r]
    rw [mle_split, ht]
    have inner : ∀ y, mle (r.take d) (fun x => FE.ofK (FK.x ^ dot (s :: ss) (unflat (d :: ds)
        (x + 2 ^ d * y)))) = FE.ofK (FK.x ^ dot ss (unflat ds y)) * powEval (r.take d) (FK.x ^ s) := by
      intro y
      rw [← mle_pow, ← mle_smul]
      apply mle_congr
      intro x hx
      rw [ht] at hx
      have h1 : (x + 2 ^ d * y) % 2 ^ d = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have h2 : (x + 2 ^ d * y) / 2 ^ d = y := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hx, Nat.zero_add]
      simp only [unflat, dot, h1, h2, pow_add, ofK_mul', pow_mul]
      ring
    simp only [inner]
    rw [show (fun y => FE.ofK (FK.x ^ dot ss (unflat ds y)) * powEval (r.take d) (FK.x ^ s)) =
      fun y => powEval (r.take d) (FK.x ^ s) * FE.ofK (FK.x ^ dot ss (unflat ds y)) by
        funext y; ring, mle_smul, mle_box ds ss _ hd, boxEval]

theorem dot_scaledStrides : ∀ (D j : List Nat) (w : Nat), j.length = D.length →
    dot (scaledStrides D w) j = w * flat D j
  | [], [], _, _ => by simp [scaledStrides, dot, flat]
  | d :: ds, j :: js, w, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [scaledStrides, dot, flat, dot_scaledStrides ds js _ h]; ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem length_unflat : ∀ (D : List Nat) (n : Nat), (unflat D n).length = D.length
  | [], _ => rfl
  | _ :: ds, n => by simp [unflat, length_unflat ds]

/-! ## The closed forms of a piece's fixed columns -/

namespace Program

variable (Q : Program)

/-- Row `jf + size·i` of a piece is loop index `jf`, template row `ts[i]`. -/
theorem pinst_split (p : Piece) {jf : Nat} (i : Nat) (hjf : jf < (Q.blk p.blk).size) :
    Q.pinst p (jf + 2 ^ (Q.blk p.blk).lsize * i) = Q.inst p.blk jf (p.ts.getD i 0) := by
  have hsz : 0 < (Q.blk p.blk).size := Nat.two_pow_pos _
  have h1 : (jf + (Q.blk p.blk).size * i) % (Q.blk p.blk).size = jf := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjf]
  have h2 : (jf + (Q.blk p.blk).size * i) / (Q.blk p.blk).size = i := by
    rw [Nat.add_mul_div_left _ _ hsz, Nat.div_eq_of_lt hjf, Nat.zero_add]
  simp only [pinst]
  rw [show 2 ^ (Q.blk p.blk).lsize = (Q.blk p.blk).size from rfl, h1, h2]

/-- **The closed forms are the extensions of the fixed columns.** For an address column (the result
or an operand) or a constant column of a piece, at a point of the piece's height. -/
theorem pieceEval_eq (p : Piece) (c : FCol) (hc : c ≠ .F) (r : List FE)
    (hr : r.length = Q.height p) :
    Q.pieceEval p c r = mle r (fun x => FE.ofK (Q.fval p c x)) := by
  set B := Q.blk p.blk
  have hr' : r.length = p.a + B.lsize := hr
  have hJ : (r.take B.lsize).length = B.lsize := by simp; omega
  have hsplit : mle r (fun x => FE.ofK (Q.fval p c x)) = mle (r.drop B.lsize) (fun i =>
      mle (r.take B.lsize) (fun jf => FE.ofK (Q.fval p c (jf + 2 ^ B.lsize * i)))) := by
    conv_lhs => rw [← List.take_append_drop B.lsize r]
    rw [mle_split, hJ]
  rw [hsplit]
  have hfv : ∀ x, Q.fval p c x = Q.fvalBasic p c x := by
    intro x; cases c <;> first | rfl | exact absurd rfl hc
  rcases c with _ | o | _ | _ | _
  · simp only [pieceEval]
    apply congrArg (tplSum _)
    funext i
    have hcol : ∀ jf < 2 ^ (r.take B.lsize).length, FE.ofK (Q.fval p .res (jf + 2 ^ B.lsize * i)) =
        FE.ofK (FK.x ^ (Q.colAffine p .res (p.ts.getD i 0)).1) *
          FE.ofK (FK.x ^ dot (Q.colAffine p .res (p.ts.getD i 0)).2 (unflat B.dims jf)) := by
      intro jf hjf
      rw [hJ] at hjf
      rw [hfv, fvalBasic, Q.pinst_split p i hjf, ← ofK_mul', ← pow_add]
      simp only [colAffine, inst, B]
      rw [dot_scaledStrides _ _ _ (length_unflat _ _), flat_unflat_of_lt _ hjf, Inst.clock_eq_pick]
      cases ((Q.blk p.blk).tpl.getD (p.ts.getD i 0) default).ty <;> simp only [Ty.pick] <;>
        congr 1 <;> ring
    rw [mle_congr _ hcol, mle_smul, mle_box _ _ _ hJ]
  · simp only [pieceEval]
    apply congrArg (tplSum _)
    funext i
    have hcol : ∀ jf < 2 ^ (r.take B.lsize).length, FE.ofK (Q.fval p (.arg o) (jf + 2 ^ B.lsize * i)) =
        FE.ofK (FK.x ^ (Q.colAffine p (.arg o) (p.ts.getD i 0)).1) *
          FE.ofK (FK.x ^ dot (Q.colAffine p (.arg o) (p.ts.getD i 0)).2 (unflat B.dims jf)) := by
      intro jf hjf
      rw [hJ] at hjf
      rw [hfv, fvalBasic, Q.pinst_split p i hjf, ← ofK_mul', ← pow_add]
      rfl
    rw [mle_congr _ hcol, mle_smul, mle_box _ _ _ hJ]
  · simp only [pieceEval]
    apply congrArg (tplSum _)
    funext i
    rw [show Q.fvalBasic p .k (B.size * i) = Q.fvalBasic p .k (0 + 2 ^ B.lsize * i) by
      rw [Nat.zero_add]; rfl]
    have hcol : ∀ jf < 2 ^ (r.take B.lsize).length, FE.ofK (Q.fval p .k (jf + 2 ^ B.lsize * i)) =
        FE.ofK (Q.fvalBasic p .k (0 + 2 ^ B.lsize * i)) := by
      intro jf hjf
      rw [hJ] at hjf
      rw [hfv, fvalBasic, fvalBasic, Q.pinst_split p i hjf, Q.pinst_split p i (Nat.two_pow_pos _)]
      rfl
    rw [mle_congr _ hcol, mle_const]
  · simp only [pieceEval]
    apply congrArg (tplSum _)
    funext i
    rw [show Q.fvalBasic p .k' (B.size * i) = Q.fvalBasic p .k' (0 + 2 ^ B.lsize * i) by
      rw [Nat.zero_add]; rfl]
    have hcol : ∀ jf < 2 ^ (r.take B.lsize).length, FE.ofK (Q.fval p .k' (jf + 2 ^ B.lsize * i)) =
        FE.ofK (Q.fvalBasic p .k' (0 + 2 ^ B.lsize * i)) := by
      intro jf hjf
      rw [hJ] at hjf
      rw [hfv, fvalBasic, fvalBasic, Q.pinst_split p i hjf, Q.pinst_split p i (Nat.two_pow_pos _)]
      rfl
    rw [mle_congr _ hcol, mle_const]
  · exact absurd rfl hc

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

/-! ## The sum form of the extension, and the order of two extensions -/

theorem sum_range_two_mul (g : Nat → FE) : ∀ N : Nat,
    ∑ x ∈ Finset.range (2 * N), g x = ∑ x ∈ Finset.range N, (g (2 * x) + g (2 * x + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul g N, Finset.sum_range_succ]
    ring

theorem eqW_even (r : FE) (rs : List FE) (x : Nat) : eqW (r :: rs) (2 * x) = (1 - r) * eqW rs x := by
  simp only [eqW]; rw [if_neg (by omega), show 2 * x / 2 = x by omega]

theorem eqW_odd (r : FE) (rs : List FE) (x : Nat) : eqW (r :: rs) (2 * x + 1) = r * eqW rs x := by
  simp only [eqW]; rw [if_pos (by omega), show (2 * x + 1) / 2 = x by omega]

/-- **The usual form of the extension**: `mle r f = Σ_{x < 2^|r|} eq(r, x)·f x`. -/
theorem mle_eq_sum : ∀ (r : List FE) (f : Nat → FE),
    mle r f = ∑ x ∈ Finset.range (2 ^ r.length), eqW r x * f x
  | [], f => by simp [mle, eqW]
  | r :: rs, f => by
    rw [mle, mle_eq_sum rs, mle_eq_sum rs, List.length_cons, pow_succ, mul_comm _ 2,
      sum_range_two_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eqW_even, eqW_odd]; ring

theorem mle_comm : ∀ (r₁ r₂ : List FE) (f : Nat → Nat → FE),
    mle r₁ (fun x => mle r₂ (fun y => f x y)) = mle r₂ (fun y => mle r₁ (fun x => f x y))
  | [], _, _ => rfl
  | r :: r₁, r₂, f => by
    simp only [mle]
    rw [mle_comm r₁ r₂ (fun x y => f (2 * x) y), mle_comm r₁ r₂ (fun x y => f (2 * x + 1) y),
      ← mle_lin]

/-! ## A program without computed-address reads finds every cell -/

/-! ## `eq` tables -/

theorem unflat_one {k x : Nat} (hx : x < 2 ^ k) : unflat [k] x = [x] := by
  simp [unflat, Nat.mod_eq_of_lt hx]

theorem unflat_two {dc dx c y : Nat} (hc : c < 2 ^ dc) (hy : y < 2 ^ dx) :
    unflat [dc, dx] (c + 2 ^ dc * y) = [c, y] := by
  have hm : (c + 2 ^ dc * y) % 2 ^ dc = c := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hdv : (c + 2 ^ dc * y) / 2 ^ dc = y := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hc, Nat.zero_add]
  simp [unflat, hm, hdv, Nat.mod_eq_of_lt hy]

/-! ## The `fixmul` block -/

end Lvm.Loop
end BroadLvmSelfEval
